# Can a marked reader represent a sequence transformation?

Adapted from agy[tom]'s independent review of [98ce848](https://github.com/VictorTaelin/polyregular-lean/tree/98ce848503b3b3ff7bdedc6eb031255165e49cb6).
We found no obstruction for the example. The general translation remains an open proof obligation here.

A translator has to construct a [view](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/Presentation.lean#L17-L39)
and a [reader](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/Automata.lean#L176-L181)
that agree for every splitting of the word and every slot query.

* Number the live tuples in strict output order, starting at one. Give rank zero to a distinct origin. A finite tag bound must include it. Nullary tags can also emit constants on the empty input.
* Map each valid block and offset to an absolute position by adding the lengths of preceding blocks. Empty blocks contribute no positions. An out-of-range coordinate emits no mark. The reader knows the expected arity and can detect missing marks.
* Keep every numbered mark at each letter. Two coordinates of one tuple can coincide, and two queries can share coordinates.
* For a pair (s,t), test whether t comes before s. Immediate predecessor can be expressed by excluding an intervening live tuple. With bounded tuple arities and finitely many tags this uses a finite family of MSO tests. The step from those tests to finite automata is external to this Lean development.

An inactive slot has no rank. Its position defaults to zero, and natural subtraction saturates at zero. This gives a surprising case for a query against the origin.

| Status of `s` | `v.pos s` | `v.prev s origin` | `v.less s origin` |
|---|---:|---|---|
| Dead (malformed / OOB / ¬domain) | `0` | **`True`** | `False` |
| `origin` (`rank = some 0`) | `0` | **`True`** | `False` |
| First output (`rank = some 1`) | `1` | **`True`** | **`True`** |
| Later output (`rank = some k`, `k ≥ 2`) | `k` | `False` | **`True`** |

## Additional test suggested by agy[tom]

The reader in `square.mjs` uses tags 0 and 1 and emits nothing on empty input.
The following stronger fixture reserves tag 1 for a constant on empty input and
moves the square to tag 2. These are proposed acceptance cases for a future
Lean construction, separate from the executed JavaScript tests.

Construct `T : Interpretation Bool Bool 2` (with `t = 3`) for the polyregular function `sq1 : List Bool → List Bool`:
- `sq1 [] = [true]`
- `sq1 w = w^{|w|}` for `w ≠ []` (e.g., `sq1 [true, false] = [true, false, true, false]`).

**Slot encoding (`d = 2`, `t = 3`):**
- Tag `0`, arity `0`: `origin = ⟨0, [], _⟩`, always `rank = some 0`, `label = none`.
- Tag `1`, arity `0`: `emp = ⟨1, [], _⟩`, live iff `w.flatten = []`, `rank = some 1`, `label = some true`.
- Tag `2`, arity `2`: `pair p q = ⟨2, [p, q], _⟩`, live iff `p, q` are in-bounds in `w` (forcing `w.flatten ≠ []`), ordered lexicographically by `(flat p, flat q)`, `rank = some (1 + flat p * |w.flatten| + flat q)`, `label = some (w.flatten[flat q])`.

| # | Test input `w : List (List Bool)` | Query `q : Test 2` | Required `T.reader.read w q` | What it falsifies |
|---|---|---|---|---|
| 1 | `[]`, `[[]]`, `[[], []]` | `.one ⟨1, [], _⟩` | `(True, some true, False)` | Empty-word 0-ary output & empty-block invariance |
| 2 | `[[true]]` | `.one ⟨2, [(0,0),(0,0)], _⟩` | `(True, some true, False)` | Intra-slot coincident marks (`marks = [0, 1]`) |
| 3 | `[[], [true], [], [false]]` | `.two ⟨2, [(1,0),(3,0)], _⟩ ⟨2, [(1,0),(1,0)], _⟩` | `(True, none, True)` | 3-way coincident marks `[0, 2, 3]` at `(1,0)`, empty blocks, `prev`/`less` polarity (`t < s`) |
| 4 | `[[true], [false]]` | `.two ⟨2, [(1,0),(0,0)], _⟩ ⟨2, [(0,0),(1,0)], _⟩` | `(True, none, True)` | Row-wrap predecessor `(0,1) → (1,0)` across block boundary |
| 5 | `[[true]]` | `.two ⟨2, [(0,0),(0,0)], _⟩ ⟨0, [], _⟩` | `(True, none, True)` | First output slot vs `origin` (both `prev` and `less` true) |
| 6 | `[[]]` | `.two ⟨0, [], _⟩ ⟨0, [], _⟩` | `(True, none, False)` | `origin` is its own predecessor (`prev = True, less = False`) |
| 7 | `[[true]]` | `.two ⟨99, [], _⟩ ⟨0, [], _⟩` | `(True, none, False)` | Out-of-range tag (`≥ t`) dead slot has `prev s origin = True` |
| 8 | `[[true]]` | `.two ⟨2, [(0,0)], _⟩ ⟨0, [], _⟩` | `(True, none, False)` | Wrong-arity dead slot has `prev s origin = True` |
| 9 | `[[], [true]]` | `.two ⟨2, [(0,0),(1,0)], _⟩ ⟨0, [], _⟩` | `(True, none, False)` | Empty-block OOB coordinate has `prev s origin = True` |
| 10 | `[[true]]` | `.two ⟨1, [], _⟩ ⟨0, [], _⟩` | `(True, none, False)` | Domain-false slot (`emp` on non-empty word) has `prev s origin = True` |
| 11 | `[[true]]` | `.two ⟨0, [], _⟩ ⟨99, [], _⟩` | `(False, none, False)` | Malformed `t` always gives `prev = False, less = False` |
| 12 | `[[true, false]]` | `T.Tagged 2` vs `T.Tagged 3` | `¬ T.Tagged 2 ∧ T.Tagged 3` | Tag bound must include `origin` (`t ≥ K + 1`) |
