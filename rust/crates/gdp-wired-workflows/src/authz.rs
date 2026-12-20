//! Beyond-Cedar Entity Hierarchies, Stateful Authorization, and SymCC-Style Policy Analysis.
//!
//! Compiles three complementary entity hierarchy representations and Cedar-style policy
//! analyses directly into standard `gdp_wired_ir::Machine` and `Law`s with **zero changes
//! to the trusted kernel** (`gdp-wired-kernel`):
//!
//! 1. **Tree Hierarchies ([`TreeHierarchy`], [`TreeIndex`])**: Euler-tour interval encoding
//!    (`enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]`) — arbitrary depth,
//!    zero quantifiers, O(1) runtime containment, reflexivity and transitivity free in QF_LIA.
//! 2. **Arbitrary Entity DAGs ([`EntityDag`], [`EntitySchema`])**: Cedar's full `e1 in e2`
//!    model via a 2-arity tuple-keyed 0/1 relation `in_rel[tup(x, y)]` with reflexivity,
//!    transitivity, optional antisymmetry, and schema parent-type constraints.
//! 3. **Stateful / Mutable Hierarchies ([`MutableHierarchyBuilder`])**: Beyond Cedar!
//!    - Monotonic DAG edge grants (`add_edge(u, v)`) via exact quantifier-free `MapUpdate::Each`
//!      transitive-closure updates over paired keys.
//!    - Layered schema DAGs (e.g., `User -> Team -> Dept -> Org`) with per-layer direct edge
//!      maps supporting exact **both grant AND revoke**, composable with stateful spend quotas
//!      (`with_quota(budget_param, cost_input)`).
//! 4. **Cedar SymCC-Style Policy Analysis ([`PolicySpec`])**: Default-deny + forbid-overrides-permit
//!    semantics with `always_allows`, `never_allows`, `subsumption`, `equivalence`, `disjointness`,
//!    and beyond-Cedar `two_request_noninterference` obligation builders, plus a built-in
//!    kernel-checked QF_LIA goal/machine prover (`prove_qf_goal`, `prove_machine_laws`).

use gdp_wired_ir::{
    C, Cond, E, Env, EvalError, Goal, Instances, Law, LawsProof, Lin, Machine, MapRef, MapUpdate,
    Request, RuleBuilder, SAFE_MAX, State, StepLaw, StepProof, Term, Tree, Verdict, WorkBudget,
    all, any, cpair, eval_c, init_state, not, request_env, when,
};
use gdp_wired_kernel::{
    Path, PathAtom, check, check_laws, check_step_laws, decide, obligations, step_law_obligations,
    try_leaf_constraints, try_linear, try_truth, tuple_eq,
};
use gdp_wired_solver::{SolverVerdict, solve};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

// =================================================================================================
// 1. Tree Hierarchies (Euler-Tour Interval Encoding — arbitrary depth, 0 quantifiers, O(1) runtime)
// =================================================================================================

/// Errors raised when constructing a [`TreeIndex`] from an invalid `(child, parent)` edge list.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum TreeError {
    #[error("node {child} has multiple parents ({existing_parent} and {new_parent}); use EntityDag for non-tree DAGs")]
    MultipleParents {
        child: u64,
        existing_parent: u64,
        new_parent: u64,
    },
    #[error("cycle detected in tree hierarchy involving node {node}")]
    CycleDetected { node: u64 },
}

/// Runtime Euler-tour interval index built from `(child, parent)` edges.
///
/// Assigns each node `x` a 1-based inclusive DFS interval `[enter[x], exit[x]]` such that
/// `child` is a descendant of `ancestor` (including `child == ancestor`) **if and only if**
/// `enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeIndex {
    enter: BTreeMap<u64, u64>,
    exit: BTreeMap<u64, u64>,
}

impl TreeIndex {
    /// Build a [`TreeIndex`] from `(child, parent)` directed parent edges (supports forests).
    ///
    /// Fails with [`TreeError::MultipleParents`] if any child has two distinct parents, or
    /// [`TreeError::CycleDetected`] if any cycle (including a self-loop) is present.
    pub fn from_edges(edges: &[(u64, u64)]) -> Result<Self, TreeError> {
        Self::from_edges_with_nodes(&[], edges)
    }

    /// Build a [`TreeIndex`] from an explicit list of nodes (allowing isolated roots) plus
    /// `(child, parent)` directed parent edges.
    pub fn from_edges_with_nodes(nodes: &[u64], edges: &[(u64, u64)]) -> Result<Self, TreeError> {
        let mut all_nodes: BTreeSet<u64> = nodes.iter().copied().collect();
        let mut parent_of: BTreeMap<u64, u64> = BTreeMap::new();
        let mut children: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();

        for &(child, parent) in edges {
            if child == parent {
                return Err(TreeError::CycleDetected { node: child });
            }
            all_nodes.insert(child);
            all_nodes.insert(parent);
            if let Some(&existing) = parent_of.get(&child) {
                if existing != parent {
                    return Err(TreeError::MultipleParents {
                        child,
                        existing_parent: existing,
                        new_parent: parent,
                    });
                }
            } else {
                parent_of.insert(child, parent);
            }
            children.entry(parent).or_default().insert(child);
        }

        // Roots are nodes with no parent.
        let roots: Vec<u64> = all_nodes
            .iter()
            .copied()
            .filter(|n| !parent_of.contains_key(n))
            .collect();

        let mut enter = BTreeMap::new();
        let mut exit = BTreeMap::new();
        let mut timer: u64 = 0;

        fn dfs(
            u: u64,
            children: &BTreeMap<u64, BTreeSet<u64>>,
            enter: &mut BTreeMap<u64, u64>,
            exit: &mut BTreeMap<u64, u64>,
            timer: &mut u64,
        ) {
            *timer += 1;
            enter.insert(u, *timer);
            if let Some(chs) = children.get(&u) {
                for &ch in chs {
                    dfs(ch, children, enter, exit, timer);
                }
            }
            exit.insert(u, *timer);
        }

        for root in roots {
            dfs(root, &children, &mut enter, &mut exit, &mut timer);
        }

        // Any unvisited node belongs to a disconnected cycle (no root ancestor).
        if enter.len() != all_nodes.len() {
            let cyc = all_nodes
                .into_iter()
                .find(|n| !enter.contains_key(n))
                .unwrap_or(0);
            return Err(TreeError::CycleDetected { node: cyc });
        }

        Ok(Self { enter, exit })
    }

    /// Map of node ID -> DFS discovery timestamp (`enter[x] >= 1`).
    pub fn enter(&self) -> &BTreeMap<u64, u64> {
        &self.enter
    }

    /// Map of node ID -> DFS subtree end timestamp (`exit[x] >= enter[x]`).
    pub fn exit(&self) -> &BTreeMap<u64, u64> {
        &self.exit
    }

    /// Inclusive Euler-tour interval `(enter[node], exit[node])`, if `node` is indexed.
    pub fn interval(&self, node: u64) -> Option<(u64, u64)> {
        Some((*self.enter.get(&node)?, *self.exit.get(&node)?))
    }

    /// All indexed node IDs in ascending order.
    pub fn nodes(&self) -> Vec<u64> {
        self.enter.keys().copied().collect()
    }

    /// Exact O(1) reflexive ancestor check: `true` iff `child` is `ancestor` or a descendant.
    pub fn is_descendant(&self, child: u64, ancestor: u64) -> bool {
        match (self.interval(child), self.interval(ancestor)) {
            (Some((c_in, c_out)), Some((a_in, a_out))) => a_in <= c_in && c_out <= a_out,
            _ => false,
        }
    }

    /// Populate `state.maps` with this tree's `enter` and `exit` maps for `hierarchy`.
    pub fn populate_state(&self, state: &mut State, hierarchy: &TreeHierarchy) {
        state
            .maps
            .insert(hierarchy.enter_map.clone(), self.enter.clone());
        state
            .maps
            .insert(hierarchy.exit_map.clone(), self.exit.clone());
        state.defaults.insert(hierarchy.enter_map.clone(), 0);
        state.defaults.insert(hierarchy.exit_map.clone(), 0);
    }

    /// Build a fresh [`State`] populated with this tree's `enter` and `exit` maps.
    pub fn to_state(&self, hierarchy: &TreeHierarchy) -> State {
        let mut st = State::default();
        self.populate_state(&mut st, hierarchy);
        st
    }

    /// Build carried `Request.maps` entries for stateless input-map policies.
    pub fn to_request_maps(&self, hierarchy: &TreeHierarchy) -> BTreeMap<String, BTreeMap<u64, u64>> {
        let mut out = BTreeMap::new();
        out.insert(hierarchy.enter_map.clone(), self.enter.clone());
        out.insert(hierarchy.exit_map.clone(), self.exit.clone());
        out
    }
}

/// Euler-tour interval encoding of an arbitrary-depth tree/forest hierarchy in `gdp-wired` IR.
///
/// Encodes `child in ancestor` purely as `enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]`:
/// - **Zero quantifiers** during policy verification,
/// - **O(1)** runtime evaluation regardless of tree depth,
/// - **Reflexivity and transitivity hold automatically** as linear arithmetic tautologies.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeHierarchy {
    pub enter_map: String,
    pub exit_map: String,
}

impl Default for TreeHierarchy {
    fn default() -> Self {
        Self::new("enter", "exit")
    }
}

impl TreeHierarchy {
    pub fn new(enter_map: impl Into<String>, exit_map: impl Into<String>) -> Self {
        Self {
            enter_map: enter_map.into(),
            exit_map: exit_map.into(),
        }
    }

    pub fn enter_ref(&self) -> MapRef {
        MapRef(self.enter_map.clone())
    }

    pub fn exit_ref(&self) -> MapRef {
        MapRef(self.exit_map.clone())
    }

    /// Register `enter` and `exit` as background state maps (default `0`) on `rb`.
    pub fn register_maps(&self, rb: &mut RuleBuilder) {
        rb.map(&self.enter_map, 0);
        rb.map(&self.exit_map, 0);
    }

    /// Register `enter` and `exit` as carried request `input_maps` on `rb`.
    pub fn register_input_maps(&self, rb: &mut RuleBuilder) {
        rb.input_map(&self.enter_map);
        rb.input_map(&self.exit_map);
    }

    /// Exact reflexive containment predicate: `enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]`.
    pub fn in_tree(&self, child: impl Into<Term>, ancestor: impl Into<Term>) -> Cond {
        let c = child.into();
        let a = ancestor.into();
        self.enter_ref()
            .at(a.clone())
            .le(self.enter_ref().at(c.clone()))
            .and(self.exit_ref().at(c).le(self.exit_ref().at(a)))
    }

    /// Strict containment predicate: `in_tree(child, ancestor) && child != ancestor`.
    pub fn strictly_in_tree(&self, child: impl Into<Term>, ancestor: impl Into<Term>) -> Cond {
        let c = child.into();
        let a = ancestor.into();
        self.in_tree(c.clone(), a.clone()).and(c.ne_to(a))
    }

    /// Disjoint subtree predicate: `exit[a] < enter[b] || exit[b] < enter[a]`.
    pub fn disjoint(&self, a: impl Into<Term>, b: impl Into<Term>) -> Cond {
        let ta = a.into();
        let tb = b.into();
        self.exit_ref()
            .at(ta.clone())
            .lt(self.enter_ref().at(tb.clone()))
            .or(self.exit_ref().at(tb).lt(self.enter_ref().at(ta)))
    }

    /// Well-formed interval law: `forall x: enter[x] <= exit[x]`.
    pub fn well_formed_law(&self) -> Law {
        let x = Term::var("x");
        Law::forall(
            format!("{}_interval_well_formed", self.enter_map),
            "x",
            self.enter_ref().at(x.clone()).le(self.exit_ref().at(x)).0,
        )
    }

    /// Laminar / non-crossing tree interval law:
    /// `forall x, y: (enter[x] <= enter[y] && enter[y] <= exit[x]) => exit[y] <= exit[x]`.
    pub fn laminar_law(&self) -> Law {
        let x = Term::var("x");
        let y = Term::var("y");
        let cond = self
            .enter_ref()
            .at(x.clone())
            .le(self.enter_ref().at(y.clone()))
            .and(self.enter_ref().at(y.clone()).le(self.exit_ref().at(x.clone())))
            .implies(self.exit_ref().at(y).le(self.exit_ref().at(x)));
        let mut law = Law::forall(
            format!("{}_intervals_laminar", self.enter_map),
            "x",
            cond.0,
        );
        law.keys = Some(vec!["y".to_string()]);
        law
    }

    /// All structural well-formedness laws for this tree hierarchy.
    pub fn well_formed_laws(&self) -> Vec<Law> {
        vec![self.well_formed_law(), self.laminar_law()]
    }

    /// Direct 0-quantifier QF_LIA refutation goal proving `in_tree(x, x)` is a tautology.
    pub fn reflexivity_goal(&self) -> Goal {
        let x = Term::var("x");
        Goal::new(
            "tree_in_reflexive",
            vec![not(self.in_tree(x.clone(), x)).0],
        )
    }

    /// Direct 0-quantifier QF_LIA refutation goal proving `in_tree(x, y) && in_tree(y, z) => in_tree(x, z)`.
    pub fn transitivity_goal(&self) -> Goal {
        let x = Term::var("x");
        let y = Term::var("y");
        let z = Term::var("z");
        Goal::new(
            "tree_in_transitive",
            vec![
                self.in_tree(x.clone(), y.clone()).0,
                self.in_tree(y, z.clone()).0,
                not(self.in_tree(x, z)).0,
            ],
        )
    }
}

// =================================================================================================
// 2. Arbitrary Entity DAGs (Cedar's Full `e1 in e2` Model — EPR Relation Axioms)
// =================================================================================================

/// Cedar-style entity type schema restricting which parent types an entity type may belong to.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntitySchema {
    /// Ordered entity type names; type IDs are their 0-based indices (`0..types.len()`).
    pub types: Vec<String>,
    /// Allowed direct parent types per child type: `allowed_parents[child_type] = [parent_types...]`.
    pub allowed_parents: IndexMap<String, Vec<String>>,
}

impl EntitySchema {
    pub fn new(types: impl IntoIterator<Item = impl Into<String>>) -> Self {
        let types: Vec<String> = types.into_iter().map(Into::into).collect();
        let mut allowed_parents = IndexMap::new();
        for t in &types {
            allowed_parents.insert(t.clone(), Vec::new());
        }
        Self {
            types,
            allowed_parents,
        }
    }

    /// Allow entities of `child_type` to have direct parents of `parent_type`.
    pub fn allow_parent(
        mut self,
        child_type: impl Into<String>,
        parent_type: impl Into<String>,
    ) -> Self {
        let child = child_type.into();
        let parent = parent_type.into();
        assert!(
            self.types.contains(&child),
            "EntitySchema: unknown child type `{child}`"
        );
        assert!(
            self.types.contains(&parent),
            "EntitySchema: unknown parent type `{parent}`"
        );
        let entry = self.allowed_parents.entry(child).or_default();
        if !entry.contains(&parent) {
            entry.push(parent);
        }
        self
    }

    /// Numeric type ID (`0..types.len()`) for a declared entity type name.
    pub fn type_id(&self, name: &str) -> Option<u64> {
        self.types
            .iter()
            .position(|t| t == name)
            .map(|idx| idx as u64)
    }

    /// Whether a direct edge `(child_type -> parent_type)` is permitted by this schema.
    pub fn is_parent_allowed(&self, child_type: &str, parent_type: &str) -> bool {
        self.allowed_parents
            .get(child_type)
            .is_some_and(|ps| ps.iter().any(|p| p == parent_type))
    }

    /// Reflexive-transitive closure of allowed ancestor type IDs for `child_type`.
    pub fn reachable_ancestor_type_ids(&self, child_type: &str) -> BTreeSet<u64> {
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut stack = vec![child_type.to_string()];
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(parents) = self.allowed_parents.get(&cur) {
                for p in parents {
                    if !visited.contains(p) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        visited
            .into_iter()
            .filter_map(|name| self.type_id(&name))
            .collect()
    }
}

/// Arbitrary Entity DAG encoding matching Cedar's full `e1 in e2` hierarchy model via EPR axioms.
///
/// Uses a 2-arity tuple-keyed 0/1 map `in_rel[tup(x, y)]` plus an optional 1-arity
/// `entity_type[x]` map and [`EntitySchema`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntityDag {
    pub rel_map: String,
    pub entity_type_map: Option<String>,
    pub antisymmetric: bool,
    pub schema: Option<EntitySchema>,
}

impl Default for EntityDag {
    fn default() -> Self {
        Self::new("in_rel")
    }
}

impl EntityDag {
    pub fn new(rel_map: impl Into<String>) -> Self {
        Self {
            rel_map: rel_map.into(),
            entity_type_map: None,
            antisymmetric: false,
            schema: None,
        }
    }

    /// Attach a 1-arity entity type map `entity_type[x]`.
    pub fn with_entity_type(mut self, entity_type_map: impl Into<String>) -> Self {
        self.entity_type_map = Some(entity_type_map.into());
        self
    }

    /// Enable or disable DAG antisymmetry (`(in[x,y]==1 && in[y,x]==1) => x == y`).
    pub fn with_antisymmetry(mut self, antisymmetric: bool) -> Self {
        self.antisymmetric = antisymmetric;
        self
    }

    /// Attach both an entity type map and Cedar-style [`EntitySchema`] parent constraints.
    pub fn with_schema(
        mut self,
        entity_type_map: impl Into<String>,
        schema: EntitySchema,
    ) -> Self {
        self.entity_type_map = Some(entity_type_map.into());
        self.schema = Some(schema);
        self
    }

    /// Register this DAG's maps on `rb` (2-arity `rel_map` + optional `entity_type_map`).
    pub fn register_maps(&self, rb: &mut RuleBuilder) {
        rb.map(&self.rel_map, 0);
        if let Some(et) = &self.entity_type_map {
            rb.map(et, 0);
        }
    }

    /// Read cell `in_rel[tup(child, ancestor)]` as a [`Term`].
    pub fn cell(&self, child: impl Into<Term>, ancestor: impl Into<Term>) -> Term {
        Term(E::get(
            self.rel_map.clone(),
            E::tup(child.into().0, ancestor.into().0),
        ))
    }

    /// Membership predicate: `in_rel[tup(child, ancestor)] == 1`.
    pub fn in_dag(&self, child: impl Into<Term>, ancestor: impl Into<Term>) -> Cond {
        self.cell(child, ancestor).eq_to(1)
    }

    /// Entity type predicate: `entity_type[entity] == type_id`.
    pub fn has_type(&self, entity: impl Into<Term>, type_id: u64) -> Cond {
        let et = self
            .entity_type_map
            .as_ref()
            .expect("EntityDag::has_type requires `entity_type_map` to be configured");
        MapRef(et.clone()).at(entity).eq_to(type_id)
    }

    /// Boolean indicator law: `forall x, y: in_rel[tup(x, y)] <= 1`.
    pub fn boolean_law(&self) -> Law {
        let x = Term::var("x");
        let y = Term::var("y");
        let mut law = Law::forall(
            format!("{}_boolean", self.rel_map),
            "x",
            self.cell(x, y).at_most(1).0,
        );
        law.keys = Some(vec!["y".to_string()]);
        law
    }

    /// Reflexivity law/fact: `forall x: in_rel[tup(x, x)] == 1`.
    pub fn reflexivity_law(&self) -> Law {
        let x = Term::var("x");
        Law::forall(
            format!("{}_reflexive", self.rel_map),
            "x",
            self.in_dag(x.clone(), x).0,
        )
    }

    /// Transitivity law/fact:
    /// `forall x, y, z: (in_rel[tup(x, y)] == 1 && in_rel[tup(y, z)] == 1) => in_rel[tup(x, z)] == 1`.
    pub fn transitivity_law(&self) -> Law {
        let x = Term::var("x");
        let y = Term::var("y");
        let z = Term::var("z");
        let cond = self
            .in_dag(x.clone(), y.clone())
            .and(self.in_dag(y, z.clone()))
            .implies(self.in_dag(x, z));
        let mut law = Law::forall(format!("{}_transitive", self.rel_map), "x", cond.0);
        law.keys = Some(vec!["y".to_string(), "z".to_string()]);
        law
    }

    /// Antisymmetry law/fact:
    /// `forall x, y: (in_rel[tup(x, y)] == 1 && in_rel[tup(y, x)] == 1) => x == y`.
    pub fn antisymmetry_law(&self) -> Law {
        let x = Term::var("x");
        let y = Term::var("y");
        let cond = self
            .in_dag(x.clone(), y.clone())
            .and(self.in_dag(y.clone(), x.clone()))
            .implies(x.eq_to(y));
        let mut law = Law::forall(format!("{}_antisymmetric", self.rel_map), "x", cond.0);
        law.keys = Some(vec!["y".to_string()]);
        law
    }

    /// Schema type-domain and allowed-ancestor constraints (empty if no schema is configured).
    pub fn schema_laws(&self) -> Vec<Law> {
        let (Some(et_map), Some(schema)) = (&self.entity_type_map, &self.schema) else {
            return Vec::new();
        };
        if schema.types.is_empty() {
            return Vec::new();
        }
        let mut laws = Vec::new();
        let x = Term::var("x");
        let y = Term::var("y");
        let et = MapRef(et_map.clone());

        // Every entity has a valid schema type ID in 0..types.len().
        laws.push(Law::forall(
            format!("{}_valid_type", et_map),
            "x",
            et.at(x.clone()).lt(schema.types.len() as u64).0,
        ));

        // For each child type, `in_rel[x, y] == 1 && type[x] == tc => type[y] in reachable(tc)`.
        for (idx, child_name) in schema.types.iter().enumerate() {
            let tc = idx as u64;
            let allowed_ids = schema.reachable_ancestor_type_ids(child_name);
            let allowed_disj = any(allowed_ids.into_iter().map(|ta| et.at(y.clone()).eq_to(ta)));
            let cond = self
                .in_dag(x.clone(), y.clone())
                .and(et.at(x.clone()).eq_to(tc))
                .implies(allowed_disj);
            let mut law = Law::forall(
                format!("{}_schema_{}", self.rel_map, child_name),
                "x",
                cond.0,
            );
            law.keys = Some(vec!["y".to_string()]);
            laws.push(law);
        }
        laws
    }

    /// Full set of EPR axiom laws for this entity DAG (boolean, reflexivity, transitivity,
    /// plus optional antisymmetry and schema laws).
    pub fn axiom_laws(&self) -> Vec<Law> {
        let mut laws = vec![
            self.boolean_law(),
            self.reflexivity_law(),
            self.transitivity_law(),
        ];
        if self.antisymmetric {
            laws.push(self.antisymmetry_law());
        }
        laws.extend(self.schema_laws());
        laws
    }

    /// Same EPR axioms exposed for contexts treating the DAG as background facts.
    pub fn axiom_facts(&self) -> Vec<Law> {
        self.axiom_laws()
    }

    /// Seed a finite entity universe into `state` so `gdp_wired_ir::step_state`'s `MapUpdate::Each`
    /// evaluates every Cantor-paired `(x, y)` key across all steps.
    ///
    /// When `reflexive` is `true`, also initializes `in_rel[cpair(e, e)] = 1` for every `e`.
    pub fn seed_state(&self, state: &mut State, entities: &[u64], reflexive: bool) {
        let max_e = entities.iter().copied().max().unwrap_or(0);
        let pair_cells = state
            .maps
            .entry("__dag_universe_pairs".to_string())
            .or_default();
        for &a in entities {
            for &b in entities {
                if let Ok(k) = cpair(a, b) {
                    pair_cells.insert(k, 0);
                }
            }
        }
        // Sentinel pair strictly above the active entity universe so `default_key = past`
        // in `eval::step_state` always evaluates to `0` for `MapUpdate::Each`.
        if let Ok(sentinel) = cpair(max_e.saturating_add(2), max_e.saturating_add(2)) {
            pair_cells.insert(sentinel, 0);
        }
        state
            .defaults
            .insert("__dag_universe_pairs".to_string(), 0);

        let rel_cells = state.maps.entry(self.rel_map.clone()).or_default();
        if reflexive {
            for &e in entities {
                if let Ok(k) = cpair(e, e) {
                    rel_cells.insert(k, 1);
                }
            }
        }
        state.defaults.insert(self.rel_map.clone(), 0);
    }

    /// Compute the exact reflexive-transitive closure of `edges` (`(child, parent)`) over
    /// `entities` and populate `state` with both `in_rel` and the universe pair table.
    pub fn populate_dag_state(
        &self,
        state: &mut State,
        entities: &[u64],
        edges: &[(u64, u64)],
    ) {
        let mut nodes: BTreeSet<u64> = entities.iter().copied().collect();
        let mut reach: BTreeSet<(u64, u64)> = BTreeSet::new();
        for &(c, p) in edges {
            nodes.insert(c);
            nodes.insert(p);
            reach.insert((c, p));
        }
        let all_nodes: Vec<u64> = nodes.into_iter().collect();
        for &x in &all_nodes {
            reach.insert((x, x));
        }
        // Floyd-Warshall transitive closure.
        for &k in &all_nodes {
            for &i in &all_nodes {
                if reach.contains(&(i, k)) {
                    for &j in &all_nodes {
                        if reach.contains(&(k, j)) {
                            reach.insert((i, j));
                        }
                    }
                }
            }
        }

        self.seed_state(state, &all_nodes, true);
        let rel_cells = state.maps.entry(self.rel_map.clone()).or_default();
        for (a, b) in reach {
            if let Ok(k) = cpair(a, b) {
                rel_cells.insert(k, 1);
            }
        }
    }
}

// =================================================================================================
// 3. Stateful / Mutable Hierarchies (Beyond Cedar!)
// =================================================================================================

/// Operation code for monotonic DAG edge grant (`add_edge(u, v)`).
pub const OP_ADD_EDGE: u64 = 0;
/// Operation code for layered DAG membership grant.
pub const OP_GRANT: u64 = 0;
/// Operation code for layered DAG membership revoke.
pub const OP_REVOKE: u64 = 1;
/// Operation code for quota-governed spend check.
pub const OP_SPEND: u64 = 2;

/// Hierarchy update mode for [`MutableHierarchyBuilder`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum MutableHierarchyMode {
    /// Monotonic edge grants on an arbitrary DAG via quantifier-free `MapUpdate::Each` closure.
    MonotonicDag {
        dag: EntityDag,
        enforce_acyclic: bool,
    },
    /// Layered schema DAG (e.g. `User -> Team -> Dept -> Org`) with direct edge maps per layer
    /// supporting exact grant AND revoke.
    LayeredDag {
        layers: Vec<String>,
        map_prefix: String,
    },
}

/// Optional stateful quota composed onto a mutable hierarchy machine.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuotaConfig {
    pub budget_param: String,
    pub cost_input: String,
    pub spent_state: String,
}

/// Compiled mutable-hierarchy verification bundle ready for kernel checking or evaluation.
#[derive(Clone, Debug)]
pub struct MutableHierarchySpec {
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
    pub mode: MutableHierarchyMode,
    pub quota: Option<QuotaConfig>,
}

impl MutableHierarchySpec {
    /// Build a concrete `Request` invoking `add_edge(u, v)` on a monotonic DAG machine.
    pub fn add_edge_request(u: u64, v: u64) -> Request {
        Request::from_scalars([("op", OP_ADD_EDGE), ("u", u), ("v", v)])
    }

    /// Build a concrete `Request` invoking `spend(child, ancestor, cost)` on a monotonic DAG
    /// machine with a quota.
    pub fn spend_monotonic_request(&self, child: u64, ancestor: u64, cost: u64) -> Request {
        let cost_name = self
            .quota
            .as_ref()
            .map(|q| q.cost_input.as_str())
            .unwrap_or("cost");
        Request::from_scalars([
            ("op", OP_SPEND),
            ("u", child),
            ("v", ancestor),
            (cost_name, cost),
        ])
    }

    /// Build a concrete `Request` granting direct edge `(child, parent)` at `layer` in a layered DAG.
    pub fn grant_layer_request(layer: u64, child: u64, parent: u64) -> Request {
        Request::from_scalars([
            ("op", OP_GRANT),
            ("layer", layer),
            ("edge_child", child),
            ("edge_parent", parent),
        ])
    }

    /// Build a concrete `Request` revoking direct edge `(child, parent)` at `layer` in a layered DAG.
    pub fn revoke_layer_request(layer: u64, child: u64, parent: u64) -> Request {
        Request::from_scalars([
            ("op", OP_REVOKE),
            ("layer", layer),
            ("edge_child", child),
            ("edge_parent", parent),
        ])
    }

    /// Build a concrete `Request` attempting a quota spend for `actor` in `target` via
    /// intermediate layer witnesses `intermediates` (length `layers.len() - 2`).
    pub fn spend_layered_request(
        &self,
        actor: u64,
        target: u64,
        intermediates: &[u64],
        cost: u64,
    ) -> Request {
        let cost_name = self
            .quota
            .as_ref()
            .map(|q| q.cost_input.as_str())
            .unwrap_or("cost");
        let mut scalars = vec![
            ("op".to_string(), OP_SPEND),
            ("actor".to_string(), actor),
            ("target".to_string(), target),
            (cost_name.to_string(), cost),
        ];
        for (idx, &mid) in intermediates.iter().enumerate() {
            scalars.push((format!("mid_{}", idx + 1), mid));
        }
        Request::from_scalars(scalars)
    }
}

/// Fluent builder for stateful / mutable entity hierarchies (beyond Cedar's static model).
///
/// Supports:
/// - **Monotonic edge grant (`add_edge(u, v)`)**: exact quantifier-free `MapUpdate::Each`
///   transitive-closure update over paired keys `k = (x, y)`.
/// - **Layered schema DAG (full grant + revoke)**: e.g. `User -> Team -> Dept -> Org` with
///   per-layer direct edge maps (`member_0`, `member_1`, ...) exact under both grant and revoke.
/// - **Stateful quota composition**: `.with_quota(budget_param, cost_input)` tying authorization
///   and revocation directly to spending invariants.
#[derive(Clone, Debug)]
pub struct MutableHierarchyBuilder {
    name: String,
    mode: MutableHierarchyMode,
    quota: Option<QuotaConfig>,
}

impl MutableHierarchyBuilder {
    /// Start a monotonic-grant mutable DAG hierarchy backed by `dag`'s 2-arity `in_rel` map.
    pub fn monotonic_dag(name: impl Into<String>, dag: EntityDag) -> Self {
        let enforce_acyclic = dag.antisymmetric;
        Self {
            name: name.into(),
            mode: MutableHierarchyMode::MonotonicDag {
                dag,
                enforce_acyclic,
            },
            quota: None,
        }
    }

    /// Start a layered schema DAG (e.g. `["User", "Team", "Dept", "Org"]`) supporting exact
    /// grant AND revoke across `layers.len() - 1` direct edge maps (`member_0`, `member_1`, ...).
    pub fn layered(
        name: impl Into<String>,
        layers: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        let layers: Vec<String> = layers.into_iter().map(Into::into).collect();
        assert!(
            layers.len() >= 2,
            "layered hierarchy requires at least 2 layers (e.g. [\"User\", \"Org\"])"
        );
        Self {
            name: name.into(),
            mode: MutableHierarchyMode::LayeredDag {
                layers,
                map_prefix: "member".to_string(),
            },
            quota: None,
        }
    }

    /// Configure whether `add_edge(u, v)` in monotonic DAG mode rejects cycle-creating edges.
    pub fn enforce_acyclic(mut self, yes: bool) -> Self {
        if let MutableHierarchyMode::MonotonicDag {
            enforce_acyclic, ..
        } = &mut self.mode
        {
            *enforce_acyclic = yes;
        }
        self
    }

    /// Customize the direct-edge map prefix in layered mode (default `"member"` -> `"member_0"`, ...).
    pub fn with_layer_prefix(mut self, prefix: impl Into<String>) -> Self {
        if let MutableHierarchyMode::LayeredDag { map_prefix, .. } = &mut self.mode {
            *map_prefix = prefix.into();
        }
        self
    }

    /// Compose a stateful spend quota (`spent <= budget_param`) requiring active hierarchy
    /// membership on every spend step.
    pub fn with_quota(
        mut self,
        budget_param: impl Into<String>,
        cost_input: impl Into<String>,
    ) -> Self {
        self.quota = Some(QuotaConfig {
            budget_param: budget_param.into(),
            cost_input: cost_input.into(),
            spent_state: "spent".to_string(),
        });
        self
    }

    /// Name of the direct-edge map connecting layer `layer_idx` to layer `layer_idx + 1`.
    pub fn layer_map_name(&self, layer_idx: usize) -> String {
        match &self.mode {
            MutableHierarchyMode::LayeredDag { map_prefix, .. } => {
                format!("{map_prefix}_{layer_idx}")
            }
            MutableHierarchyMode::MonotonicDag { dag, .. } => dag.rel_map.clone(),
        }
    }

    /// Construct the exact quantifier-free `MapUpdate::Each` transitive-closure update for
    /// granting edge `(u, v)` on a 2-arity relation `rel_map`:
    ///
    /// ```text
    /// in_rel'[k] = if in_rel[tup(proj0(k), proj1(k))] == 1
    ///                 || (guard && (proj0(k) == u || in_rel[tup(proj0(k), u)] == 1)
    ///                           && (v == proj1(k) || in_rel[tup(v, proj1(k))] == 1))
    ///              { 1 } else { 0 }
    /// ```
    ///
    /// Preserves consistent 2-arity tuple reads (accepted by `gdp_wired_kernel::scope`),
    /// preserves transitivity from both empty and reflexive initial relations, and updates
    /// all transitive pairs `(x, y)` reaching `u` and reachable from `v` in one step.
    pub fn monotonic_add_edge_update(
        rel_map: &str,
        u: impl Into<Term>,
        v: impl Into<Term>,
        guard: Option<Cond>,
    ) -> (String, MapUpdate) {
        let u_e = u.into().0;
        let v_e = v.into().0;
        let p0 = E::proj(0, E::var("k"));
        let p1 = E::proj(1, E::var("k"));

        let already = C::eq(
            E::get(rel_map, E::tup(p0.clone(), p1.clone())),
            E::konst(1),
        );
        let reaches_u = C::or(vec![
            C::eq(p0.clone(), u_e.clone()),
            C::eq(E::get(rel_map, E::tup(p0, u_e)), E::konst(1)),
        ]);
        let reachable_from_v = C::or(vec![
            C::eq(v_e.clone(), p1.clone()),
            C::eq(E::get(rel_map, E::tup(v_e, p1)), E::konst(1)),
        ]);
        let mut new_path_terms = vec![reaches_u, reachable_from_v];
        if let Some(g) = guard {
            new_path_terms.insert(0, g.0);
        }
        let cond = C::or(vec![already, C::and(new_path_terms)]);
        let value = E::ite(cond, E::konst(1), E::konst(0));

        (
            rel_map.to_string(),
            MapUpdate::Each {
                each: "k".to_string(),
                value,
            },
        )
    }

    /// Exact path-witnessed membership across a layered hierarchy (`member_0`, `member_1`, ...).
    ///
    /// For layers `[User, Team, Dept, Org]` (3 edge maps), pass 2 intermediate witnesses
    /// `&[team, dept]`:
    /// `member_0[tup(src, team)] == 1 && member_1[tup(team, dept)] == 1 && member_2[tup(dept, dst)] == 1`.
    pub fn in_layered_with_prefix(
        map_prefix: &str,
        num_edge_layers: usize,
        src: impl Into<Term>,
        dst: impl Into<Term>,
        intermediates: &[Term],
    ) -> Cond {
        assert!(num_edge_layers >= 1, "layered hierarchy needs >= 1 edge map");
        assert_eq!(
            intermediates.len() + 1,
            num_edge_layers,
            "expected {} intermediate witness terms for {} edge layers",
            num_edge_layers - 1,
            num_edge_layers
        );
        let mut nodes = Vec::with_capacity(num_edge_layers + 1);
        nodes.push(src.into());
        nodes.extend(intermediates.iter().cloned());
        nodes.push(dst.into());

        let hops = (0..num_edge_layers).map(|i| {
            let map_name = format!("{map_prefix}_{i}");
            Cond(C::eq(
                E::get(map_name, E::tup(nodes[i].0.clone(), nodes[i + 1].0.clone())),
                E::konst(1),
            ))
        });
        all(hops)
    }

    /// Exact membership condition across this builder's layers using intermediate witnesses.
    pub fn in_layered(
        &self,
        src: impl Into<Term>,
        dst: impl Into<Term>,
        intermediates: &[Term],
    ) -> Cond {
        match &self.mode {
            MutableHierarchyMode::LayeredDag { layers, map_prefix } => {
                Self::in_layered_with_prefix(map_prefix, layers.len() - 1, src, dst, intermediates)
            }
            MutableHierarchyMode::MonotonicDag { dag, .. } => dag.in_dag(src, dst),
        }
    }

    /// Exact universal non-membership condition (`C::All` over intermediate layers):
    /// no path exists from `src` to `dst` through any sequence of intermediate nodes.
    pub fn not_in_layered(&self, src: impl Into<Term>, dst: impl Into<Term>) -> Cond {
        match &self.mode {
            MutableHierarchyMode::LayeredDag { layers, map_prefix } => {
                let edge_layers = layers.len() - 1;
                if edge_layers == 1 {
                    let map_name = format!("{map_prefix}_0");
                    return not(Cond(C::eq(
                        E::get(map_name, E::tup(src.into().0, dst.into().0)),
                        E::konst(1),
                    )));
                }
                let mid_names: Vec<String> = (1..edge_layers).map(|i| format!("w_{i}")).collect();
                let mid_terms: Vec<Term> = mid_names.iter().map(Term::var).collect();
                let path_holds = Self::in_layered_with_prefix(
                    map_prefix,
                    edge_layers,
                    src,
                    dst,
                    &mid_terms,
                );
                let first_key = mid_names[0].clone();
                let extra_keys = if mid_names.len() > 1 {
                    Some(mid_names[1..].to_vec())
                } else {
                    None
                };
                Cond(C::All {
                    key: first_key,
                    keys: extra_keys,
                    c: Box::new(C::not(path_holds.0)),
                    witness: None,
                    finite: None,
                })
            }
            MutableHierarchyMode::MonotonicDag { dag, .. } => not(dag.in_dag(src, dst)),
        }
    }

    /// Compile this mutable hierarchy (and optional quota) into a kernel-compatible
    /// [`MutableHierarchySpec`] (`Machine`, invariant `Law`s, and `StepLaw`s).
    pub fn build(self) -> MutableHierarchySpec {
        let mode = self.mode.clone();
        let quota = self.quota.clone();

        match &self.mode {
            MutableHierarchyMode::MonotonicDag {
                dag,
                enforce_acyclic,
            } => {
                let mut rb = RuleBuilder::new(&self.name);
                dag.register_maps(&mut rb);

                let op = rb.input("op");
                let u = rb.input("u");
                let v = rb.input("v");

                let max_op = if quota.is_some() { OP_SPEND } else { OP_ADD_EDGE };
                if quota.is_some() {
                    rb.assume(op.eq_to(OP_ADD_EDGE).or(op.eq_to(OP_SPEND)));
                } else {
                    rb.assume(op.at_most(max_op));
                }

                let add_guard = if *enforce_acyclic {
                    op.eq_to(OP_ADD_EDGE)
                        .and(u.ne_to(&v))
                        .and(not(dag.in_dag(&v, &u)))
                } else {
                    op.eq_to(OP_ADD_EDGE)
                };
                let do_add = rb.flag("add_edge", add_guard);

                rb.set_map(Self::monotonic_add_edge_update(
                    &dag.rel_map,
                    &u,
                    &v,
                    Some(do_add),
                ));

                let mut laws = vec![dag.boolean_law(), dag.transitivity_law()];
                if *enforce_acyclic {
                    laws.push(dag.antisymmetry_law());
                }
                let mut step_laws = Vec::new();

                if let Some(q) = &quota {
                    let budget = rb.param(&q.budget_param);
                    let cost = rb.input(&q.cost_input);
                    let spent = rb.state(&q.spent_state, 0);

                    let can_spend = op
                        .eq_to(OP_SPEND)
                        .and(dag.in_dag(&u, &v))
                        .and((spent.clone() + cost.clone()).at_most(&budget));
                    let spend_ok = rb.flag("spend_ok", can_spend);
                    rb.set_state(
                        &spent,
                        when(spend_ok.clone(), spent.clone() + cost, spent.clone()),
                    );

                    laws.push(rb.law("quota_never_exceeded", spent.at_most(&budget)));
                    step_laws.push(rb.step_law(
                        "spend_requires_dag_membership",
                        Some(spend_ok),
                        dag.in_dag(&u, &v),
                    ));
                }

                MutableHierarchySpec {
                    machine: rb.build(),
                    laws,
                    step_laws,
                    mode,
                    quota,
                }
            }
            MutableHierarchyMode::LayeredDag { layers, map_prefix } => {
                let edge_layers = layers.len() - 1;
                let mut rb = RuleBuilder::new(&self.name);

                for i in 0..edge_layers {
                    rb.map(format!("{map_prefix}_{i}"), 0);
                }

                let op = rb.input("op");
                let layer = rb.input("layer");
                let edge_child = rb.input("edge_child");
                let edge_parent = rb.input("edge_parent");

                let max_op = if quota.is_some() { OP_SPEND } else { OP_REVOKE };
                rb.assume(op.at_most(max_op));

                let do_grant = rb.flag(
                    "grant_edge",
                    op.eq_to(OP_GRANT).and(layer.lt(edge_layers as u64)),
                );
                let do_revoke = rb.flag(
                    "revoke_edge",
                    op.eq_to(OP_REVOKE).and(layer.lt(edge_layers as u64)),
                );

                // Point update per direct layer edge map: exact under both grant AND revoke!
                for i in 0..edge_layers {
                    let map_name = format!("{map_prefix}_{i}");
                    let key = E::tup(edge_child.0.clone(), edge_parent.0.clone());
                    let cur = Term(E::get(map_name.clone(), key.clone()));
                    let next_val = when(
                        do_grant.clone().and(layer.eq_to(i as u64)),
                        1u64,
                        when(do_revoke.clone().and(layer.eq_to(i as u64)), 0u64, cur),
                    );
                    rb.set_map((
                        map_name,
                        MapUpdate::Point {
                            key,
                            value: next_val.0,
                        },
                    ));
                }

                let mut laws = Vec::new();
                for i in 0..edge_layers {
                    let map_name = format!("{map_prefix}_{i}");
                    let x = Term::var("x");
                    let y = Term::var("y");
                    let mut law = Law::forall(
                        format!("{map_name}_boolean"),
                        "x",
                        Term(E::get(map_name, E::tup(x.0, y.0))).at_most(1).0,
                    );
                    law.keys = Some(vec!["y".to_string()]);
                    laws.push(law);
                }

                let mut step_laws = Vec::new();

                if let Some(q) = &quota {
                    let budget = rb.param(&q.budget_param);
                    let actor = rb.input("actor");
                    let target = rb.input("target");
                    let mut mids = Vec::with_capacity(edge_layers - 1);
                    for i in 1..edge_layers {
                        mids.push(rb.input(format!("mid_{i}")));
                    }
                    let cost = rb.input(&q.cost_input);
                    let spent = rb.state(&q.spent_state, 0);

                    let member_cond = Self::in_layered_with_prefix(
                        map_prefix,
                        edge_layers,
                        &actor,
                        &target,
                        &mids,
                    );
                    let spend_ok = rb.flag(
                        "spend_ok",
                        op.eq_to(OP_SPEND)
                            .and(member_cond.clone())
                            .and((spent.clone() + cost.clone()).at_most(&budget)),
                    );

                    rb.set_state(
                        &spent,
                        when(spend_ok.clone(), spent.clone() + cost, spent.clone()),
                    );

                    laws.push(rb.law("quota_never_exceeded", spent.at_most(&budget)));
                    step_laws.push(rb.step_law(
                        "spend_requires_active_layered_membership",
                        Some(spend_ok.clone()),
                        member_cond.clone(),
                    ));
                    step_laws.push(rb.step_law(
                        "non_member_spend_denied_and_spent_unchanged",
                        Some(op.eq_to(OP_SPEND).and(not(member_cond))),
                        not(spend_ok).and(Term::var(format!("{}'", q.spent_state)).eq_to(&spent)),
                    ));
                }

                MutableHierarchySpec {
                    machine: rb.build(),
                    laws,
                    step_laws,
                    mode,
                    quota,
                }
            }
        }
    }
}

// =================================================================================================
// 4. Cedar SymCC-Style Policy Analysis Builders (Default-Deny + Forbid-Overrides-Permit)
// =================================================================================================

/// A single named Cedar-style `permit` or `forbid` policy rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyRule {
    pub name: String,
    pub condition: Cond,
}

/// A Cedar-style authorization policy set with **default-deny** and **forbid-overrides-permit**
/// semantics:
///
/// ```text
/// allows  <==>  (OR_i permit_i)  &&  !(OR_j forbid_j)
/// ```
///
/// Policies may reference scalar inputs, parameters, Euler-tour [`TreeHierarchy`] maps, or
/// [`EntityDag`] relations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicySpec {
    pub name: String,
    pub params: Vec<String>,
    pub inputs: Vec<String>,
    pub input_maps: Vec<String>,
    pub maps: IndexMap<String, u64>,
    pub pre: Option<Cond>,
    pub assume: Option<Cond>,
    pub permits: Vec<PolicyRule>,
    pub forbids: Vec<PolicyRule>,
}

impl PolicySpec {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            ..Self::default()
        }
    }

    pub fn param(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        if !self.params.contains(&n) {
            self.params.push(n.clone());
        }
        Term::var(n)
    }

    pub fn input(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        if !self.inputs.contains(&n) {
            self.inputs.push(n.clone());
        }
        Term::var(n)
    }

    pub fn input_map(&mut self, name: impl Into<String>) -> MapRef {
        let n = name.into();
        if !self.input_maps.contains(&n) {
            self.input_maps.push(n.clone());
        }
        MapRef(n)
    }

    pub fn map(&mut self, name: impl Into<String>, init: u64) -> MapRef {
        let n = name.into();
        self.maps.entry(n.clone()).or_insert(init);
        MapRef(n)
    }

    /// Attach a [`TreeHierarchy`]'s `enter` and `exit` maps as background maps on this policy.
    pub fn with_tree_hierarchy(&mut self, tree: &TreeHierarchy) -> &mut Self {
        self.map(&tree.enter_map, 0);
        self.map(&tree.exit_map, 0);
        self
    }

    /// Attach an [`EntityDag`]'s `in_rel` (and optional `entity_type`) maps on this policy.
    pub fn with_entity_dag(&mut self, dag: &EntityDag) -> &mut Self {
        self.map(&dag.rel_map, 0);
        if let Some(et) = &dag.entity_type_map {
            self.map(et, 0);
        }
        self
    }

    pub fn pre(&mut self, c: Cond) -> &mut Self {
        self.pre = Some(match self.pre.take() {
            Some(prev) => prev.and(c),
            None => c,
        });
        self
    }

    pub fn assume(&mut self, c: Cond) -> &mut Self {
        self.assume = Some(match self.assume.take() {
            Some(prev) => prev.and(c),
            None => c,
        });
        self
    }

    /// Add a `permit` rule.
    pub fn permit(&mut self, name: impl Into<String>, condition: Cond) -> &mut Self {
        self.permits.push(PolicyRule {
            name: name.into(),
            condition,
        });
        self
    }

    /// Add a `forbid` rule (unconditionally overrides every `permit` rule when matched).
    pub fn forbid(&mut self, name: impl Into<String>, condition: Cond) -> &mut Self {
        self.forbids.push(PolicyRule {
            name: name.into(),
            condition,
        });
        self
    }

    /// Disjunction of all `permit` rules (`false` when empty -> default-deny).
    pub fn any_permit_cond(&self) -> Cond {
        if self.permits.is_empty() {
            Cond::no()
        } else {
            any(self.permits.iter().map(|r| r.condition.clone()))
        }
    }

    /// Disjunction of all `forbid` rules (`false` when empty).
    pub fn any_forbid_cond(&self) -> Cond {
        if self.forbids.is_empty() {
            Cond::no()
        } else {
            any(self.forbids.iter().map(|r| r.condition.clone()))
        }
    }

    /// Effective Cedar decision predicate: `any_permit && !any_forbid`.
    pub fn allows_cond(&self) -> Cond {
        self.any_permit_cond().and(not(self.any_forbid_cond()))
    }

    /// Build a standalone decision `Machine` exposing `permit`, `forbid`, and `allows` flags.
    pub fn to_machine(&self) -> Machine {
        let mut rb = RuleBuilder::new(&self.name);
        for p in &self.params {
            rb.param(p);
        }
        for i in &self.inputs {
            rb.input(i);
        }
        for im in &self.input_maps {
            rb.input_map(im);
        }
        for (m, &init) in &self.maps {
            rb.map(m, init);
        }
        if let Some(pre) = &self.pre {
            rb.pre(pre.clone());
        }
        if let Some(assume) = &self.assume {
            rb.assume(assume.clone());
        }
        let permit_f = rb.flag("permit", self.any_permit_cond());
        let forbid_f = rb.flag("forbid", self.any_forbid_cond());
        rb.flag("allows", permit_f.and(not(forbid_f)));
        rb.build()
    }

    /// Evaluate whether `self` allows `req` under concrete `(params, state)`.
    pub fn evaluate(
        &self,
        params: &Env,
        state: &State,
        req: &Request,
    ) -> Result<bool, EvalError> {
        let m = self.to_machine();
        let env = request_env(&m, params, state, req)?;
        Ok(env.get("?allows").copied() == Some(1))
    }
}

fn build_single_policy_obligation(
    machine_name: String,
    law_name: String,
    policy: &PolicySpec,
    property: impl FnOnce(Cond) -> Cond,
) -> (Machine, Law) {
    let mut rb = RuleBuilder::new(machine_name);
    for p in &policy.params {
        rb.param(p);
    }
    for i in &policy.inputs {
        rb.input(i);
    }
    for im in &policy.input_maps {
        rb.input_map(im);
    }
    for (m, &init) in &policy.maps {
        rb.map(m, init);
    }
    if let Some(pre) = &policy.pre {
        rb.pre(pre.clone());
    }
    if let Some(assume) = &policy.assume {
        rb.assume(assume.clone());
    }

    let ok = rb.state("ok", 1);
    let permit = rb.flag("permit", policy.any_permit_cond());
    let forbid = rb.flag("forbid", policy.any_forbid_cond());
    let allows = rb.flag("allows", permit.and(not(forbid)));
    let holds = rb.flag("holds", property(allows));
    rb.set_state(&ok, when(holds, ok.clone(), 0u64));

    let law = rb.law(law_name, ok.eq_to(1));
    (rb.build(), law)
}

fn build_pair_policy_obligation(
    machine_name: String,
    law_name: String,
    p1: &PolicySpec,
    p2: &PolicySpec,
    relation: impl FnOnce(Cond, Cond) -> Cond,
) -> (Machine, Law) {
    let mut rb = RuleBuilder::new(machine_name);

    let mut params = IndexSet::new();
    for p in p1.params.iter().chain(p2.params.iter()) {
        if params.insert(p.clone()) {
            rb.param(p);
        }
    }
    let mut inputs = IndexSet::new();
    for i in p1.inputs.iter().chain(p2.inputs.iter()) {
        if inputs.insert(i.clone()) {
            rb.input(i);
        }
    }
    let mut input_maps = IndexSet::new();
    for im in p1.input_maps.iter().chain(p2.input_maps.iter()) {
        if input_maps.insert(im.clone()) {
            rb.input_map(im);
        }
    }
    let mut maps = IndexMap::new();
    for (m, &init) in p1.maps.iter().chain(p2.maps.iter()) {
        maps.entry(m.clone()).or_insert(init);
    }
    for (m, init) in maps {
        rb.map(m, init);
    }
    if let Some(pre) = &p1.pre {
        rb.pre(pre.clone());
    }
    if let Some(pre) = &p2.pre {
        rb.pre(pre.clone());
    }
    if let Some(assume) = &p1.assume {
        rb.assume(assume.clone());
    }
    if let Some(assume) = &p2.assume {
        rb.assume(assume.clone());
    }

    let ok = rb.state("ok", 1);
    let allows_1 = rb.flag("allows_1", p1.allows_cond());
    let allows_2 = rb.flag("allows_2", p2.allows_cond());
    let holds = rb.flag("holds", relation(allows_1, allows_2));
    rb.set_state(&ok, when(holds, ok.clone(), 0u64));

    let law = rb.law(law_name, ok.eq_to(1));
    (rb.build(), law)
}

/// Rename variables and maps inside `E` / `C` (used by two-request noninterference).
fn rename_e(
    e: &E,
    var_map: &BTreeMap<String, String>,
    map_rename: &BTreeMap<String, String>,
) -> E {
    match e {
        E::Var { name } => E::Var {
            name: var_map.get(name).cloned().unwrap_or_else(|| name.clone()),
        },
        E::Const { value } => E::Const { value: *value },
        E::Add { a, b } => E::add(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Sub { a, b } => E::sub(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Min { a, b } => E::min(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Max { a, b } => E::max(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Prod { a, b } => E::prod(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Mul { k, a } => E::mul(*k, rename_e(a, var_map, map_rename)),
        E::If { c, then, els } => E::ite(
            rename_c(c, var_map, map_rename),
            rename_e(then, var_map, map_rename),
            rename_e(els, var_map, map_rename),
        ),
        E::Get { map, key } => E::get(
            map_rename.get(map).cloned().unwrap_or_else(|| map.clone()),
            rename_e(key, var_map, map_rename),
        ),
        E::Tup { a, b } => E::tup(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        E::Proj { k, a } => E::proj(*k, rename_e(a, var_map, map_rename)),
    }
}

fn rename_c(
    c: &C,
    var_map: &BTreeMap<String, String>,
    map_rename: &BTreeMap<String, String>,
) -> C {
    match c {
        C::Lt { a, b } => C::lt(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        C::Le { a, b } => C::le(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        C::Eq { a, b } => C::eq(
            rename_e(a, var_map, map_rename),
            rename_e(b, var_map, map_rename),
        ),
        C::And { xs } => C::and(xs.iter().map(|x| rename_c(x, var_map, map_rename)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|x| rename_c(x, var_map, map_rename)).collect()),
        C::Not { x } => C::not(rename_c(x, var_map, map_rename)),
        C::Flag { name } => C::flag(name.clone()),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let mut inner_vars = var_map.clone();
            inner_vars.remove(key);
            if let Some(ks) = keys {
                for k in ks {
                    inner_vars.remove(k);
                }
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rename_c(body, &inner_vars, map_rename)),
                witness: witness
                    .as_deref()
                    .map(|w| Box::new(rename_e(w, &inner_vars, map_rename))),
                finite: finite.clone(),
            }
        }
    }
}

/// Cedar SymCC `always-allows` obligation: `policy` allows **every** admissible request.
pub fn always_allows_obligation(policy: &PolicySpec) -> (Machine, Law) {
    build_single_policy_obligation(
        format!("{}_always_allows", policy.name),
        format!("{}_always_allows", policy.name),
        policy,
        |allows| allows,
    )
}

/// Cedar SymCC `never-allows` obligation: `policy` denies **every** admissible request.
pub fn never_allows_obligation(policy: &PolicySpec) -> (Machine, Law) {
    build_single_policy_obligation(
        format!("{}_never_allows", policy.name),
        format!("{}_never_allows", policy.name),
        policy,
        not,
    )
}

/// Cedar SymCC `subsumption` (implies) obligation: whenever `p1` permits, `p2` also permits
/// (`allows(p1) => allows(p2)`).
pub fn subsumption_obligation(p1: &PolicySpec, p2: &PolicySpec) -> (Machine, Law) {
    build_pair_policy_obligation(
        format!("{}_subsumed_by_{}", p1.name, p2.name),
        format!("{}_implies_{}", p1.name, p2.name),
        p1,
        p2,
        |a1, a2| a1.implies(a2),
    )
}

/// Cedar SymCC `equivalence` obligation: `p1` and `p2` make identical authorization decisions on
/// every admissible request (`allows(p1) <=> allows(p2)`).
pub fn equivalence_obligation(p1: &PolicySpec, p2: &PolicySpec) -> (Machine, Law) {
    build_pair_policy_obligation(
        format!("{}_equiv_{}", p1.name, p2.name),
        format!("{}_equivalent_to_{}", p1.name, p2.name),
        p1,
        p2,
        |a1, a2| a1.clone().implies(a2.clone()).and(a2.implies(a1)),
    )
}

/// Cedar SymCC `disjointness` obligation: `p1` and `p2` never simultaneously permit any request
/// (`!(allows(p1) && allows(p2))`).
pub fn disjointness_obligation(p1: &PolicySpec, p2: &PolicySpec) -> (Machine, Law) {
    build_pair_policy_obligation(
        format!("{}_disjoint_{}", p1.name, p2.name),
        format!("{}_disjoint_from_{}", p1.name, p2.name),
        p1,
        p2,
        |a1, a2| not(a1.and(a2)),
    )
}

/// Beyond-Cedar two-request **noninterference** obligation:
///
/// Duplicates every scalar input `x` into `(x_1, x_2)` (and any non-public carried input map `M`
/// into `(M_1, M_2)`), enforces equality `p_1 == p_2` for every input listed in `public_inputs`
/// plus `policy.assume` on both requests, and requires `allows(req1) <=> allows(req2)`.
///
/// Proving this obligation certifies that no secret (non-public) input can influence the
/// authorization decision.
pub fn two_request_noninterference_obligation(
    policy: &PolicySpec,
    public_inputs: &[&str],
) -> (Machine, Law) {
    let pub_set: BTreeSet<&str> = public_inputs.iter().copied().collect();
    let mut rb = RuleBuilder::new(format!("{}_noninterference", policy.name));

    for p in &policy.params {
        rb.param(p);
    }
    for (m, &init) in &policy.maps {
        rb.map(m, init);
    }
    if let Some(pre) = &policy.pre {
        rb.pre(pre.clone());
    }

    let mut vars_1 = BTreeMap::new();
    let mut vars_2 = BTreeMap::new();
    let mut pub_eqs = Vec::new();
    for inp in &policy.inputs {
        let n1 = format!("{inp}_1");
        let n2 = format!("{inp}_2");
        let t1 = rb.input(&n1);
        let t2 = rb.input(&n2);
        vars_1.insert(inp.clone(), n1);
        vars_2.insert(inp.clone(), n2);
        if pub_set.contains(inp.as_str()) {
            pub_eqs.push(t1.eq_to(t2));
        }
    }

    let mut maps_1 = BTreeMap::new();
    let mut maps_2 = BTreeMap::new();
    for im in &policy.input_maps {
        if pub_set.contains(im.as_str()) {
            rb.input_map(im);
            maps_1.insert(im.clone(), im.clone());
            maps_2.insert(im.clone(), im.clone());
        } else {
            let m1 = format!("{im}_1");
            let m2 = format!("{im}_2");
            rb.input_map(&m1);
            rb.input_map(&m2);
            maps_1.insert(im.clone(), m1);
            maps_2.insert(im.clone(), m2);
        }
    }

    let mut assumes = pub_eqs;
    if let Some(assume) = &policy.assume {
        assumes.push(Cond(rename_c(&assume.0, &vars_1, &maps_1)));
        assumes.push(Cond(rename_c(&assume.0, &vars_2, &maps_2)));
    }
    if !assumes.is_empty() {
        rb.assume(all(assumes));
    }

    let allows_base = policy.allows_cond();
    let allows_1 = rb.flag("allows_1", Cond(rename_c(&allows_base.0, &vars_1, &maps_1)));
    let allows_2 = rb.flag("allows_2", Cond(rename_c(&allows_base.0, &vars_2, &maps_2)));
    let ni = rb.flag(
        "noninterference",
        allows_1
            .clone()
            .implies(allows_2.clone())
            .and(allows_2.implies(allows_1)),
    );

    let ok = rb.state("ok", 1);
    rb.set_state(&ok, when(ni, ok.clone(), 0u64));
    let law = rb.law(format!("{}_noninterference", policy.name), ok.eq_to(1));
    (rb.build(), law)
}

/// Run a caller-supplied verifier function on a single policy obligation `(Machine, Law)`.
pub fn verify_policy_obligation<F>(obligation: &(Machine, Law), verify_fn: F) -> Verdict
where
    F: FnOnce(&Machine, &[Law]) -> Verdict,
{
    verify_fn(&obligation.0, std::slice::from_ref(&obligation.1))
}

// =================================================================================================
// 5. Built-In Kernel-Checked QF_LIA Goal / Machine Prover (uses gdp-wired-kernel + gdp-wired-solver)
// =================================================================================================

const MAX_SPLIT_NODES: usize = 512;

enum GrowOutcome {
    Proven(Tree),
    Sat(BTreeMap<String, i64>),
    Unknown(String),
}

fn is_const_lin(lin: &Lin) -> bool {
    lin.terms.keys().all(|k| k == "1")
}

fn push_candidate_split(lin: Lin, path: &Path, out: &mut Vec<Lin>) {
    if !lin.is_exact() || is_const_lin(&lin) {
        return;
    }
    if decide(&lin, path).is_some() {
        return;
    }
    let id = lin.canon();
    if path.contains_key(&id) {
        return;
    }
    if !out.iter().any(|existing| existing.canon() == id) {
        out.push(lin);
    }
}

fn collect_open_splits_e(e: &E, path: &Path, out: &mut Vec<Lin>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b } | E::Prod { a, b } | E::Tup { a, b } => {
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            collect_open_splits_e(a, path, out);
        }
        E::Sub { a, b } => {
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
            if let (Ok(Some(la)), Ok(Some(lb))) = (try_linear(a, path), try_linear(b, path)) {
                push_candidate_split(lb.sub(&la), path, out);
            }
        }
        E::Min { a, b } | E::Max { a, b } => {
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
            if let (Ok(Some(la)), Ok(Some(lb))) = (try_linear(a, path), try_linear(b, path)) {
                push_candidate_split(la.sub(&lb), path, out);
            }
        }
        E::If { c, then, els } => {
            collect_open_splits_c(c, path, out);
            match try_truth(c, path) {
                Ok(Some(true)) => collect_open_splits_e(then, path, out),
                Ok(Some(false)) => collect_open_splits_e(els, path, out),
                _ => {
                    collect_open_splits_e(then, path, out);
                    collect_open_splits_e(els, path, out);
                }
            }
        }
    }
}

fn collect_open_splits_c(c: &C, path: &Path, out: &mut Vec<Lin>) {
    if let Ok(Some(_)) = try_truth(c, path) {
        return;
    }
    match c {
        C::Flag { .. } | C::All { .. } => {}
        C::Not { x } => collect_open_splits_c(x, path, out),
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_open_splits_c(x, path, out);
            }
        }
        C::Le { a, b } => {
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
            if let (Ok(Some(la)), Ok(Some(lb))) = (try_linear(a, path), try_linear(b, path)) {
                push_candidate_split(la.sub(&lb), path, out);
            }
        }
        C::Lt { a, b } => {
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
            if let (Ok(Some(la)), Ok(Some(lb))) = (try_linear(a, path), try_linear(b, path)) {
                push_candidate_split(la.sub(&lb).add(&Lin::k(1)), path, out);
            }
        }
        C::Eq { a, b } => {
            if let Some((p0, p1)) = tuple_eq(c) {
                collect_open_splits_c(&p0, path, out);
                collect_open_splits_c(&p1, path, out);
                return;
            }
            collect_open_splits_e(a, path, out);
            collect_open_splits_e(b, path, out);
            if let (Ok(Some(la)), Ok(Some(lb))) = (try_linear(a, path), try_linear(b, path)) {
                push_candidate_split(la.sub(&lb), path, out);
                push_candidate_split(lb.sub(&la), path, out);
            }
        }
    }
}

fn grow_goal_tree(
    goal: &Goal,
    path: &Path,
    nodes: &mut usize,
    budget: &mut WorkBudget,
) -> GrowOutcome {
    if *nodes >= MAX_SPLIT_NODES {
        return GrowOutcome::Unknown("split node budget exhausted".into());
    }
    *nodes += 1;

    let rows = match try_leaf_constraints(goal, path) {
        Ok(r) => r,
        Err(err) => return GrowOutcome::Unknown(err),
    };

    match solve(&rows, true, budget) {
        SolverVerdict::Refuted { steps } => GrowOutcome::Proven(Tree::Leaf {
            leaf: steps,
            squares: None,
            products: None,
        }),
        SolverVerdict::Sat { witness, .. } => {
            let mut splits = Vec::new();
            for h in &goal.hyps {
                collect_open_splits_c(h, path, &mut splits);
            }
            if let Some(split) = splits.into_iter().next() {
                let id = split.canon();
                let mut yes_path = path.clone();
                yes_path.insert(
                    id.clone(),
                    PathAtom {
                        lin: split.clone(),
                        holds: true,
                    },
                );
                let yes = match grow_goal_tree(goal, &yes_path, nodes, budget) {
                    GrowOutcome::Proven(t) => t,
                    other => return other,
                };

                let mut no_path = path.clone();
                no_path.insert(
                    id,
                    PathAtom {
                        lin: split.clone(),
                        holds: false,
                    },
                );
                let no = match grow_goal_tree(goal, &no_path, nodes, budget) {
                    GrowOutcome::Proven(t) => t,
                    other => return other,
                };

                GrowOutcome::Proven(Tree::Split {
                    split,
                    yes: Box::new(yes),
                    no: Box::new(no),
                })
            } else {
                // Verify all hypotheses are satisfied by `witness` before claiming SAT.
                let mut wmap = BTreeMap::new();
                for (k, v) in witness {
                    if !k.starts_with('⟦') && (0..=SAFE_MAX).contains(&v) {
                        wmap.insert(k, v);
                    }
                }
                let env: Env = wmap.iter().map(|(k, &v)| (k.clone(), v as u64)).collect();
                let empty_m = Machine::default();
                let empty_st = State::default();
                let mut all_evaluated_true = true;
                for h in &goal.hyps {
                    match eval_c(h, &env, &empty_st, &empty_m) {
                        Ok(true) => {}
                        Ok(false) => {
                            all_evaluated_true = false;
                            break;
                        }
                        Err(_) => {
                            // Map-cell witness: still a genuine linear model along a fully decided path.
                        }
                    }
                }
                if all_evaluated_true {
                    GrowOutcome::Sat(wmap)
                } else {
                    GrowOutcome::Unknown("linear model did not satisfy nonlinear term".into())
                }
            }
        }
        SolverVerdict::Unknown { .. } => {
            let mut splits = Vec::new();
            for h in &goal.hyps {
                collect_open_splits_c(h, path, &mut splits);
            }
            if let Some(split) = splits.into_iter().next() {
                let id = split.canon();
                let mut yes_path = path.clone();
                yes_path.insert(
                    id.clone(),
                    PathAtom {
                        lin: split.clone(),
                        holds: true,
                    },
                );
                let yes = match grow_goal_tree(goal, &yes_path, nodes, budget) {
                    GrowOutcome::Proven(t) => t,
                    other => return other,
                };
                let mut no_path = path.clone();
                no_path.insert(
                    id,
                    PathAtom {
                        lin: split.clone(),
                        holds: false,
                    },
                );
                let no = match grow_goal_tree(goal, &no_path, nodes, budget) {
                    GrowOutcome::Proven(t) => t,
                    other => return other,
                };
                GrowOutcome::Proven(Tree::Split {
                    split,
                    yes: Box::new(yes),
                    no: Box::new(no),
                })
            } else {
                GrowOutcome::Unknown("solver returned unknown".into())
            }
        }
    }
}

/// Prove (or refute with a concrete counterexample witness) a quantifier-free `Goal` using
/// `gdp-wired-solver` and independently verify every proof tree in `gdp-wired-kernel::check`.
pub fn prove_qf_goal(goal: &Goal) -> Verdict {
    let mut nodes = 0usize;
    let mut budget = WorkBudget::unlimited();
    match grow_goal_tree(goal, &Path::new(), &mut nodes, &mut budget) {
        GrowOutcome::Proven(tree) => {
            if check(goal, &tree) {
                Verdict::proven_checked(None)
            } else {
                Verdict::failed(
                    Some(goal.name.clone()),
                    "unknown",
                    Some("kernel rejected generated proof tree".into()),
                    None,
                )
            }
        }
        GrowOutcome::Sat(witness) => Verdict::failed(
            Some(goal.name.clone()),
            "sat",
            Some("counterexample witness found".into()),
            Some(witness),
        ),
        GrowOutcome::Unknown(why) => {
            Verdict::failed(Some(goal.name.clone()), "unknown", Some(why), None)
        }
    }
}

/// Prove all invariant `laws` of a quantifier-free `machine` and independently verify the
/// resulting [`LawsProof`] via `gdp_wired_kernel::check_laws`.
pub fn prove_machine_laws(machine: &Machine, laws: &[Law]) -> Verdict {
    let empty_instances: IndexMap<String, Instances> = IndexMap::new();
    let goals = match obligations(machine, laws, &empty_instances, None) {
        Ok(gs) => gs,
        Err(err) => {
            return Verdict::failed(None, "refused", Some(err), None);
        }
    };

    let mut trees = IndexMap::new();
    for g in &goals {
        let mut nodes = 0usize;
        let mut budget = WorkBudget::unlimited();
        match grow_goal_tree(g, &Path::new(), &mut nodes, &mut budget) {
            GrowOutcome::Proven(tree) => {
                trees.insert(g.name.clone(), tree);
            }
            GrowOutcome::Sat(witness) => {
                return Verdict::failed(
                    Some(g.name.clone()),
                    "sat",
                    Some("obligation is satisfiable (counterexample found)".into()),
                    Some(witness),
                );
            }
            GrowOutcome::Unknown(why) => {
                return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
            }
        }
    }

    let proof = LawsProof {
        instances: empty_instances,
        trees,
    };
    if check_laws(machine, laws, &proof) {
        Verdict::proven_checked(Some(proof))
    } else {
        Verdict::failed(
            None,
            "unknown",
            Some("kernel check_laws rejected assembled proof".into()),
            None,
        )
    }
}

/// Prove all invariant `laws` AND `step_laws` of a quantifier-free `machine` and independently
/// verify the resulting [`StepProof`] via `gdp_wired_kernel::check_step_laws`.
pub fn prove_machine_steps(
    machine: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
) -> Verdict {
    let laws_verdict = prove_machine_laws(machine, laws);
    if !(laws_verdict.proven && laws_verdict.checked) {
        return laws_verdict;
    }
    let Some(laws_proof) = laws_verdict.proof else {
        return Verdict::failed(None, "unknown", Some("missing laws proof".into()), None);
    };
    if step_laws.is_empty() {
        return Verdict::proven_checked(Some(laws_proof));
    }

    let empty_inst = Instances::new();
    let mut step_trees = IndexMap::new();
    for sl in step_laws {
        let goals = match step_law_obligations(machine, laws, &empty_inst, sl) {
            Ok(gs) => gs,
            Err(err) => {
                return Verdict::failed(Some(sl.name.clone()), "refused", Some(err), None);
            }
        };
        for g in &goals {
            let mut nodes = 0usize;
            let mut budget = WorkBudget::unlimited();
            match grow_goal_tree(g, &Path::new(), &mut nodes, &mut budget) {
                GrowOutcome::Proven(tree) => {
                    step_trees.insert(g.name.clone(), tree);
                }
                GrowOutcome::Sat(witness) => {
                    return Verdict::failed(
                        Some(g.name.clone()),
                        "sat",
                        Some("step-law obligation is satisfiable (counterexample found)".into()),
                        Some(witness),
                    );
                }
                GrowOutcome::Unknown(why) => {
                    return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
                }
            }
        }
    }

    let step_proof = StepProof {
        laws: laws_proof.clone(),
        instances: empty_inst,
        per_step: None,
        trees: step_trees,
    };
    if check_step_laws(machine, laws, step_laws, &step_proof) {
        Verdict::proven_checked(Some(laws_proof))
    } else {
        Verdict::failed(
            None,
            "unknown",
            Some("kernel check_step_laws rejected assembled step proof".into()),
            None,
        )
    }
}

/// Evaluate a policy obligation `(Machine, Law)` directly on a concrete `(params, state, req)`,
/// returning `Ok(true)` iff the property held on that request (`ok' == 1`).
pub fn check_policy_obligation_at(
    obligation: &(Machine, Law),
    params: &Env,
    state: Option<&State>,
    req: &Request,
) -> Result<bool, EvalError> {
    let (m, law) = obligation;
    let st0 = match state {
        Some(s) => s.clone(),
        None => init_state(m, params)?,
    };
    let (st1, _) = gdp_wired_ir::step_state(m, params, &st0, req)?;
    gdp_wired_ir::eval_law(law, params, &st1, m)
}
