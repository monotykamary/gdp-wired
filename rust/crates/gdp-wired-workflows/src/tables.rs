//! Relational tables, foreign keys, `sum_by`, `count_by`, and `RelationalRuleBuilder`
//! compiling directly to a standard `gdp_wired_ir::Machine` (with `maps`, `sums`, and
//! referential integrity `Law`s), matching `core/tables.ts`.

use gdp_wired_ir::{
    C, Cond, E, Law, Machine, MapRef, MapUpdate, RuleBuilder, Sum, Term, all, when,
};
use indexmap::{IndexMap, IndexSet};

/// Canonical map name for a table's row existence bit (`0` = absent, `1` = present).
pub fn has_map_name(table: &str) -> String {
    format!("{table}$has")
}

/// Canonical map name for a table column.
pub fn col_map_name(table: &str, col: &str) -> String {
    format!("{table}$col${col}")
}

/// Foreign-key constraint `table.column -> target_table`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignKey {
    pub column: String,
    pub target: String,
}

/// Declarative schema for a relational table.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TableDef {
    pub name: String,
    pub columns: Vec<String>,
    pub foreign_keys: Vec<ForeignKey>,
}

impl TableDef {
    pub fn new(name: impl Into<String>, columns: impl IntoIterator<Item = impl Into<String>>) -> Self {
        let cols: Vec<String> = columns.into_iter().map(Into::into).collect();
        assert!(!cols.is_empty(), "table must declare at least one column");
        Self {
            name: name.into(),
            columns: cols,
            foreign_keys: Vec::new(),
        }
    }

    pub fn foreign_key(
        mut self,
        column: impl Into<String>,
        target_table: impl Into<String>,
    ) -> Self {
        let col = column.into();
        assert!(
            self.columns.contains(&col),
            "foreign_key: column `{col}` is not declared in table `{}`",
            self.name
        );
        self.foreign_keys.push(ForeignKey {
            column: col,
            target: target_table.into(),
        });
        self
    }
}

/// Create a standalone `TableDef` (functional helper matching `core/tables.ts::table`).
pub fn table(
    name: impl Into<String>,
    columns: impl IntoIterator<Item = impl Into<String>>,
) -> TableDef {
    TableDef::new(name, columns)
}

/// Specification for a `Machine.sums`-backed table column sum (`sum_by`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SumSpec {
    pub name: String,
    pub table: String,
    pub column: String,
    pub reset: Option<Cond>,
}

/// Construct a `SumSpec` summing `col` over all existing rows of `table`.
pub fn sum_by(
    sum_name: impl Into<String>,
    table: impl Into<String>,
    col: impl Into<String>,
) -> SumSpec {
    SumSpec {
        name: sum_name.into(),
        table: table.into(),
        column: col.into(),
        reset: None,
    }
}

/// Specification for a `Machine.sums`-backed row count (`count_by`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CountSpec {
    pub name: String,
    pub table: String,
    /// Optional row predicate expressed over bound row key `"k"` (see `RowView`).
    pub pred: Option<Cond>,
    pub reset: Option<Cond>,
}

/// Construct a `CountSpec` counting existing rows of `table` (optionally matching `pred` over key `"k"`).
pub fn count_by(
    count_name: impl Into<String>,
    table: impl Into<String>,
    pred: Option<Cond>,
) -> CountSpec {
    CountSpec {
        name: count_name.into(),
        table: table.into(),
        pred,
        reset: None,
    }
}

/// Handle to a declared table for reading row existence and column terms in guards/laws/updates.
#[derive(Clone, Debug)]
pub struct TableHandle {
    pub name: String,
    columns: IndexSet<String>,
}

impl TableHandle {
    /// Condition: row `id` currently exists in this table (`<tbl>$has[id] == 1`).
    pub fn has(&self, id: impl Into<Term>) -> Cond {
        MapRef(has_map_name(&self.name)).at(id).eq_to(1)
    }

    /// Term: read column `col` of row `id` (`<tbl>$col$<col>[id]`).
    pub fn col(&self, col: &str, id: impl Into<Term>) -> Term {
        assert!(
            self.columns.contains(col),
            "table `{}` has no column `{col}`",
            self.name
        );
        MapRef(col_map_name(&self.name, col)).at(id)
    }

    /// Underlying existence map reference.
    pub fn has_map(&self) -> MapRef {
        MapRef(has_map_name(&self.name))
    }

    /// Underlying column map reference.
    pub fn col_map(&self, col: &str) -> MapRef {
        assert!(
            self.columns.contains(col),
            "table `{}` has no column `{col}`",
            self.name
        );
        MapRef(col_map_name(&self.name, col))
    }
}

/// Row view bound to key variable `"k"` for writing predicates in `count_by_row`.
#[derive(Clone, Debug)]
pub struct RowView {
    table: String,
    columns: IndexSet<String>,
    key_var: String,
}

impl RowView {
    /// Bound row primary key term (`var("k")`).
    pub fn key(&self) -> Term {
        Term::var(&self.key_var)
    }

    /// Read column `col` at the bound row key.
    pub fn col(&self, col: &str) -> Term {
        assert!(
            self.columns.contains(col),
            "table `{}` has no column `{col}`",
            self.table
        );
        Term(E::get(col_map_name(&self.table, col), E::var(&self.key_var)))
    }
}

#[derive(Clone, Debug)]
enum Mutation {
    Insert {
        id: Term,
        values: IndexMap<String, Term>,
        guard: Cond,
    },
    Update {
        id: Term,
        patch: IndexMap<String, Term>,
        guard: Cond,
    },
    Delete {
        id: Term,
        guard: Cond,
    },
}

/// Builder compiling relational tables, guarded CRUD mutations, foreign keys, and
/// `Machine.sums`-backed `sum_by` / `count_by` aggregates into a standard `Machine`.
#[derive(Clone, Debug)]
pub struct RelationalRuleBuilder {
    rb: RuleBuilder,
    tables: IndexMap<String, TableDef>,
    mutations: IndexMap<String, Vec<Mutation>>,
    sums: IndexMap<String, Sum>,
}

impl RelationalRuleBuilder {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            rb: RuleBuilder::new(name),
            tables: IndexMap::new(),
            mutations: IndexMap::new(),
            sums: IndexMap::new(),
        }
    }

    pub fn param(&mut self, name: impl Into<String>) -> Term {
        self.rb.param(name)
    }

    pub fn input(&mut self, name: impl Into<String>) -> Term {
        self.rb.input(name)
    }

    pub fn state(&mut self, name: impl Into<String>, init: impl Into<Term>) -> Term {
        self.rb.state(name, init)
    }

    pub fn pre(&mut self, c: Cond) -> &mut Self {
        self.rb.pre(c);
        self
    }

    pub fn assume(&mut self, c: Cond) -> &mut Self {
        self.rb.assume(c);
        self
    }

    pub fn flag(&mut self, name: impl Into<String>, c: Cond) -> Cond {
        self.rb.flag(name, c)
    }

    pub fn set_state(&mut self, var: &Term, next: impl Into<Term>) -> &mut Self {
        self.rb.set_state(var, next);
        self
    }

    /// Declare a relational table whose existence bit and columns are backed by `Machine.maps`.
    pub fn table(&mut self, name: impl Into<String>, columns: &[&str]) -> TableHandle {
        let def = TableDef::new(name, columns.iter().copied());
        self.add_table(def)
    }

    /// Register a pre-constructed `TableDef` (including any declared foreign keys).
    pub fn add_table(&mut self, def: TableDef) -> TableHandle {
        let tname = def.name.clone();
        assert!(
            !self.tables.contains_key(&tname),
            "table `{tname}` already declared"
        );
        self.rb.map(has_map_name(&tname), 0);
        let mut col_set = IndexSet::new();
        for col in &def.columns {
            self.rb.map(col_map_name(&tname, col), 0);
            col_set.insert(col.clone());
        }
        self.tables.insert(tname.clone(), def);
        TableHandle {
            name: tname,
            columns: col_set,
        }
    }

    /// Declare a foreign-key constraint `table.column -> target_table`.
    pub fn foreign_key(&mut self, table: &str, column: &str, target: &str) -> &mut Self {
        assert!(
            self.tables.contains_key(target),
            "foreign_key: target table `{target}` not declared"
        );
        let def = self
            .tables
            .get_mut(table)
            .unwrap_or_else(|| panic!("foreign_key: unknown table `{table}`"));
        assert!(
            def.columns.iter().any(|c| c == column),
            "foreign_key: column `{column}` not in table `{table}`"
        );
        def.foreign_keys.push(ForeignKey {
            column: column.to_string(),
            target: target.to_string(),
        });
        self
    }

    /// Add a `Machine.sums`-backed aggregate summing `col` over all existing rows of `table`.
    pub fn sum_by(&mut self, sum_name: impl Into<String>, table: &str, col: &str) -> Term {
        let spec = sum_by(sum_name, table, col);
        self.add_sum(spec)
    }

    /// Add a pre-constructed `SumSpec` backed by `Machine.sums`.
    pub fn add_sum(&mut self, spec: SumSpec) -> Term {
        let def = self
            .tables
            .get(&spec.table)
            .unwrap_or_else(|| panic!("sum_by: unknown table `{}`", spec.table));
        assert!(
            def.columns.contains(&spec.column),
            "sum_by: column `{}` not in table `{}`",
            spec.column,
            spec.table
        );
        let term = E::ite(
            C::eq(E::get(has_map_name(&spec.table), E::var("k")), E::konst(1)),
            E::get(col_map_name(&spec.table, &spec.column), E::var("k")),
            E::konst(0),
        );
        self.sums.insert(
            spec.name.clone(),
            Sum {
                key: "k".to_string(),
                term,
                reset: spec.reset.map(|c| c.0),
            },
        );
        Term::var(spec.name)
    }

    /// Add a `Machine.sums`-backed row count over existing rows of `table` matching optional `pred`
    /// (where `pred` may reference bound row key `E::var("k")`).
    pub fn count_by(
        &mut self,
        count_name: impl Into<String>,
        table: &str,
        pred: Option<Cond>,
    ) -> Term {
        let spec = count_by(count_name, table, pred);
        self.add_count(spec)
    }

    /// Ergonomic `count_by` taking a closure over a `RowView` bound to key `"k"`.
    pub fn count_by_row(
        &mut self,
        count_name: impl Into<String>,
        table: &str,
        pred: impl FnOnce(&RowView) -> Cond,
    ) -> Term {
        let def = self
            .tables
            .get(table)
            .unwrap_or_else(|| panic!("count_by_row: unknown table `{table}`"));
        let view = RowView {
            table: table.to_string(),
            columns: def.columns.iter().cloned().collect(),
            key_var: "k".to_string(),
        };
        let c = pred(&view);
        self.count_by(count_name, table, Some(c))
    }

    /// Add a pre-constructed `CountSpec` backed by `Machine.sums`.
    pub fn add_count(&mut self, spec: CountSpec) -> Term {
        assert!(
            self.tables.contains_key(&spec.table),
            "count_by: unknown table `{}`",
            spec.table
        );
        let exists = C::eq(E::get(has_map_name(&spec.table), E::var("k")), E::konst(1));
        let cond = match spec.pred {
            Some(p) => C::and(vec![exists, p.0]),
            None => exists,
        };
        let term = E::ite(cond, E::konst(1), E::konst(0));
        self.sums.insert(
            spec.name.clone(),
            Sum {
                key: "k".to_string(),
                term,
                reset: spec.reset.map(|c| c.0),
            },
        );
        Term::var(spec.name)
    }

    /// Register a guarded row `INSERT` into `table` at primary key `id` (fires only when `guard && !has[id]`).
    pub fn insert(
        &mut self,
        table: &str,
        id: impl Into<Term>,
        values: Vec<(&str, Term)>,
        guard: Cond,
    ) -> &mut Self {
        let def = self
            .tables
            .get(table)
            .unwrap_or_else(|| panic!("insert: unknown table `{table}`"));
        let mut map = IndexMap::new();
        for (col, val) in values {
            assert!(
                def.columns.iter().any(|c| c == col),
                "insert: unknown column `{col}` in table `{table}`"
            );
            map.insert(col.to_string(), val);
        }
        self.mutations
            .entry(table.to_string())
            .or_default()
            .push(Mutation::Insert {
                id: id.into(),
                values: map,
                guard,
            });
        self
    }

    /// Register a guarded row `UPDATE` on `table` at primary key `id` (fires only when `guard && has[id]`).
    pub fn update(
        &mut self,
        table: &str,
        id: impl Into<Term>,
        patch: Vec<(&str, Term)>,
        guard: Cond,
    ) -> &mut Self {
        let def = self
            .tables
            .get(table)
            .unwrap_or_else(|| panic!("update: unknown table `{table}`"));
        let mut map = IndexMap::new();
        for (col, val) in patch {
            assert!(
                def.columns.iter().any(|c| c == col),
                "update: unknown column `{col}` in table `{table}`"
            );
            map.insert(col.to_string(), val);
        }
        self.mutations
            .entry(table.to_string())
            .or_default()
            .push(Mutation::Update {
                id: id.into(),
                patch: map,
                guard,
            });
        self
    }

    /// Register a guarded row `DELETE` on `table` at primary key `id` (fires only when `guard && has[id]`).
    pub fn delete(&mut self, table: &str, id: impl Into<Term>, guard: Cond) -> &mut Self {
        assert!(
            self.tables.contains_key(table),
            "delete: unknown table `{table}`"
        );
        self.mutations
            .entry(table.to_string())
            .or_default()
            .push(Mutation::Delete {
                id: id.into(),
                guard,
            });
        self
    }

    /// Auto-generate existence bit (`0/1`) and foreign-key referential integrity `Law`s.
    pub fn integrity_laws(&self) -> Vec<Law> {
        let mut laws = Vec::new();
        for (tname, def) in &self.tables {
            laws.push(Law::forall(
                format!("{tname}_existence_bit"),
                "k",
                C::le(E::get(has_map_name(tname), E::var("k")), E::konst(1)),
            ));
            for fk in &def.foreign_keys {
                let child_has = has_map_name(tname);
                let child_fk = col_map_name(tname, &fk.column);
                let parent_has = has_map_name(&fk.target);
                laws.push(Law::forall(
                    format!("fk_{tname}_{}_to_{}", fk.column, fk.target),
                    "id",
                    C::implies(
                        C::eq(E::get(child_has, E::var("id")), E::konst(1)),
                        C::eq(
                            E::get(parent_has, E::get(child_fk, E::var("id"))),
                            E::konst(1),
                        ),
                    ),
                ));
            }
        }
        laws
    }

    /// Compile the relational schema, mutations, and `sums` into a `Machine`.
    pub fn build(mut self) -> Machine {
        // Validate all foreign keys reference declared tables.
        for (tname, def) in &self.tables {
            for fk in &def.foreign_keys {
                assert!(
                    self.tables.contains_key(&fk.target),
                    "table `{tname}`: foreign key `{}` targets unknown table `{}`",
                    fk.column,
                    fk.target
                );
            }
        }

        // Lower per-table mutations into `Machine.step.maps` Point updates.
        let table_names: Vec<String> = self.tables.keys().cloned().collect();
        for tname in table_names {
            let Some(muts) = self.mutations.get(&tname) else {
                continue;
            };
            if muts.is_empty() {
                continue;
            }
            let def = self.tables[&tname].clone();
            let has_name = has_map_name(&tname);
            let has_ref = MapRef(has_name.clone());

            // Effective fire condition and key per mutation.
            let mut fires: Vec<(Cond, Term)> = Vec::with_capacity(muts.len());
            for m in muts {
                match m {
                    Mutation::Insert { id, guard, .. } => {
                        let fire = all([guard.clone(), has_ref.at(id.clone()).eq_to(0)]);
                        fires.push((fire, id.clone()));
                    }
                    Mutation::Update { id, guard, .. } | Mutation::Delete { id, guard } => {
                        let fire = all([guard.clone(), has_ref.at(id.clone()).eq_to(1)]);
                        fires.push((fire, id.clone()));
                    }
                }
            }

            // Determine unified target key expression.
            let same_key = fires.iter().all(|(_, id)| id == &fires[0].1);
            let target_key: Term = if same_key {
                fires[0].1.clone()
            } else {
                let last_id = fires.last().unwrap().1.clone();
                fires[..fires.len() - 1]
                    .iter()
                    .rev()
                    .fold(last_id, |acc, (fire, id)| when(fire.clone(), id.clone(), acc))
            };

            // Existence map update.
            let has_fallback = has_ref.at(target_key.clone());
            let has_next = muts
                .iter()
                .zip(fires.iter())
                .rev()
                .fold(has_fallback, |acc, (m, (fire, _))| match m {
                    Mutation::Insert { .. } => when(fire.clone(), Term::konst(1), acc),
                    Mutation::Delete { .. } => when(fire.clone(), Term::konst(0), acc),
                    Mutation::Update { .. } => acc,
                });
            self.rb.set_map((
                has_name,
                MapUpdate::Point {
                    key: target_key.0.clone(),
                    value: has_next.0,
                },
            ));

            // Column map updates.
            for col in &def.columns {
                let cname = col_map_name(&tname, col);
                let cref = MapRef(cname.clone());
                let fallback = cref.at(target_key.clone());
                let col_next = muts
                    .iter()
                    .zip(fires.iter())
                    .rev()
                    .fold(fallback, |acc, (m, (fire, _))| match m {
                        Mutation::Insert { values, .. } => {
                            let val = values.get(col).cloned().unwrap_or_else(|| Term::konst(0));
                            when(fire.clone(), val, acc)
                        }
                        Mutation::Update { patch, .. } => {
                            if let Some(val) = patch.get(col) {
                                when(fire.clone(), val.clone(), acc)
                            } else {
                                acc
                            }
                        }
                        Mutation::Delete { .. } => when(fire.clone(), Term::konst(0), acc),
                    });
                self.rb.set_map((
                    cname,
                    MapUpdate::Point {
                        key: target_key.0.clone(),
                        value: col_next.0,
                    },
                ));
            }
        }

        let mut machine = self.rb.build();
        if !self.sums.is_empty() {
            machine.sums = Some(self.sums);
        }
        machine
    }

    /// Compile into `(Machine, Vec<Law>)`, including auto-generated integrity laws.
    pub fn build_with_laws(self) -> (Machine, Vec<Law>) {
        let laws = self.integrity_laws();
        let m = self.build();
        (m, laws)
    }
}

/// Functional constructor matching `core/tables.ts::relationalRule`.
pub fn relational_rule(name: impl Into<String>) -> RelationalRuleBuilder {
    RelationalRuleBuilder::new(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{Env, Request, eval_law, init_state, step_state};

    #[test]
    fn relational_ledger_sum_by_and_count_by_track_insert_update_delete() {
        let mut r = relational_rule("ledger");
        let op = r.input("op"); // 0 = insert, 1 = update amount, 2 = delete
        let id = r.input("id");
        let amount = r.input("amount");
        let active = r.input("active");

        let entries = r.table("entries", &["amount", "active"]);
        let _total = r.sum_by("total_amount", "entries", "amount");
        let _row_count = r.count_by("entry_count", "entries", None);
        let _active_count = r.count_by_row("active_count", "entries", |row| row.col("active").eq_to(1));

        r.insert(
            "entries",
            id.clone(),
            vec![("amount", amount.clone()), ("active", active.clone())],
            op.eq_to(0),
        );
        r.update(
            "entries",
            id.clone(),
            vec![("amount", amount.clone())],
            op.eq_to(1),
        );
        r.delete("entries", id.clone(), op.eq_to(2));

        let (m, laws) = r.build_with_laws();
        let params = Env::new();
        let mut st = init_state(&m, &params).unwrap();
        assert_eq!(st.scalars["total_amount"], 0);
        assert_eq!(st.scalars["entry_count"], 0);
        assert_eq!(st.scalars["active_count"], 0);

        // Insert row 1: amount=100, active=1
        let req1 = Request::from_scalars([("op", 0), ("id", 1), ("amount", 100), ("active", 1)]);
        st = step_state(&m, &params, &st, &req1).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 100);
        assert_eq!(st.scalars["entry_count"], 1);
        assert_eq!(st.scalars["active_count"], 1);

        // Insert row 2: amount=250, active=0
        let req2 = Request::from_scalars([("op", 0), ("id", 2), ("amount", 250), ("active", 0)]);
        st = step_state(&m, &params, &st, &req2).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 350);
        assert_eq!(st.scalars["entry_count"], 2);
        assert_eq!(st.scalars["active_count"], 1);

        // Duplicate insert on row 1 is ignored (row already exists!)
        let req_dup = Request::from_scalars([("op", 0), ("id", 1), ("amount", 999), ("active", 0)]);
        st = step_state(&m, &params, &st, &req_dup).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 350);
        assert_eq!(st.scalars["entry_count"], 2);
        assert_eq!(st.scalars["active_count"], 1);

        // Update row 1 amount: 100 -> 175 (active stays 1)
        let req_upd = Request::from_scalars([("op", 1), ("id", 1), ("amount", 175), ("active", 0)]);
        st = step_state(&m, &params, &st, &req_upd).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 425);
        assert_eq!(st.scalars["entry_count"], 2);
        assert_eq!(st.scalars["active_count"], 1);

        // Delete row 2 (amount 250, active 0)
        let req_del2 = Request::from_scalars([("op", 2), ("id", 2), ("amount", 0), ("active", 0)]);
        st = step_state(&m, &params, &st, &req_del2).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 175);
        assert_eq!(st.scalars["entry_count"], 1);
        assert_eq!(st.scalars["active_count"], 1);

        // Delete row 1 (amount 175, active 1)
        let req_del1 = Request::from_scalars([("op", 2), ("id", 1), ("amount", 0), ("active", 0)]);
        st = step_state(&m, &params, &st, &req_del1).unwrap().0;
        assert_eq!(st.scalars["total_amount"], 0);
        assert_eq!(st.scalars["entry_count"], 0);
        assert_eq!(st.scalars["active_count"], 0);

        // Verify existence-bit integrity laws hold
        for law in &laws {
            assert!(eval_law(law, &params, &st, &m).unwrap(), "law {} failed", law.name);
        }
        let _ = entries.has(1);
    }

    #[test]
    fn relational_foreign_key_laws_verify_parent_child_integrity() {
        let mut r = relational_rule("orders_payments");
        let op = r.input("op"); // 0 = insert order, 1 = insert payment (guarded by order existence)
        let oid = r.input("oid");
        let pid = r.input("pid");
        let amt = r.input("amt");

        let orders = r.add_table(table("orders", ["total"]));
        r.add_table(table("payments", ["order_id", "amt"]).foreign_key("order_id", "orders"));

        r.insert("orders", oid.clone(), vec![("total", amt.clone())], op.eq_to(0));
        r.insert(
            "payments",
            pid.clone(),
            vec![("order_id", oid.clone()), ("amt", amt.clone())],
            op.eq_to(1).and(orders.has(oid.clone())),
        );
        let _paid_sum = r.sum_by("paid_total", "payments", "amt");

        let (m, laws) = r.build_with_laws();
        assert!(laws.iter().any(|l| l.name == "fk_payments_order_id_to_orders"));

        let params = Env::new();
        let mut st = init_state(&m, &params).unwrap();

        // Attempting to pay nonexistent order 7 is blocked by guard -> FK holds!
        st = step_state(
            &m,
            &params,
            &st,
            &Request::from_scalars([("op", 1), ("oid", 7), ("pid", 1), ("amt", 50)]),
        )
        .unwrap()
        .0;
        assert_eq!(st.scalars["paid_total"], 0);
        for law in &laws {
            assert!(eval_law(law, &params, &st, &m).unwrap());
        }

        // Create order 7, then pay it -> paid_total = 50 and FK holds!
        st = step_state(
            &m,
            &params,
            &st,
            &Request::from_scalars([("op", 0), ("oid", 7), ("pid", 0), ("amt", 100)]),
        )
        .unwrap()
        .0;
        st = step_state(
            &m,
            &params,
            &st,
            &Request::from_scalars([("op", 1), ("oid", 7), ("pid", 1), ("amt", 50)]),
        )
        .unwrap()
        .0;
        assert_eq!(st.scalars["paid_total"], 50);
        for law in &laws {
            assert!(eval_law(law, &params, &st, &m).unwrap());
        }
    }
}
