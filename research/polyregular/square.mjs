// Finite observation test for w ↦ w repeated |w| times.
// The reference assigns ranks from absolute positions. The reader only
// sees tag/arity and an input letter with a subset of numbered marks.
import assert from 'node:assert/strict'

function observe(blocks, slots, dropCoincidences = false) {
  const coords = slots.flatMap(s => s.coords)
  const seen = [], before = new Set(), adjacent = new Set()
  let last = [], first = [], empty = true
  for (const [b, block] of blocks.entries()) {
    for (const [j, letter] of block.entries()) {
      const marks = coords.flatMap(([x, y], i) => x === b && y === j ? [i] : [])
      if (dropCoincidences) marks.splice(1)
      if (empty) first = marks
      for (const i of marks) {
        seen.forEach((_, k) => before.add(4*k+i))
        for (const k of last) adjacent.add(4*k+i)
      }
      for (const i of marks) seen[i] = letter
      last = marks
      empty = false
    }
  }
  const origin = s => s.tag === 0 && s.coords.length === 0
  const active = (s, i) => s.tag === 1 && s.coords.length === 2 &&
    seen[i] !== undefined && seen[i+1] !== undefined
  const [s,t] = slots
  const live = active(s, 0)
  if (!t) return [origin(s) || live, live ? seen[1] : null, false]
  if (origin(t)) return [!live || (first.includes(0) && first.includes(1)), null, live]
  if (!live || !active(t, 2)) return [false, null, false]
  const sameRow = !before.has(8) && !before.has(2)
  const prev = sameRow ? adjacent.has(13) :
    adjacent.has(8) && last.includes(3) && first.includes(1)
  return [prev, null, before.has(8) || (sameRow && before.has(13))]
}

let cases = 0, queries = 0, detected = 0
for (let n = 0; n <= 4; n++) {
  for (let bits = 0; bits < 2**n; bits++) {
    const word = Array.from({length:n}, (_,i) => (bits >> i) & 1)
    const output = word.flatMap(() => word)
    assert.deepEqual(word.flatMap(() => word.toReversed()).toReversed(), output)
    for (let a = 0; a <= n; a++) for (let b = a; b <= n; b++) {
      const blocks = [word.slice(0,a), word.slice(a,b), word.slice(b)]
      const positions = blocks.flatMap((xs,i) => xs.map((_,j) => [i,j]))
      const slots = [{tag:0, coords:[], rank:0}]
      for (const x of positions) for (const y of positions)
        slots.push({tag:1, coords:[x,y], rank:slots.length})
      for (const [tag, coords] of [[1,[]],[0,[[0,0]]],[2,[[0,0],[0,0]]],
        [1,[[3,0],[0,0]]],[1,[[0,blocks[0].length],[0,0]]]])
        slots.push({tag, coords, rank:null})
      for (const s of slots) {
        const p = s.rank ?? 0
        assert.deepEqual(observe(blocks,[s]), [s.rank !== null,output[p-1] ?? null,false])
        if (s.rank && !observe(blocks,[s],true)[0]) detected++
        queries++
        for (const t of slots) {
          assert.deepEqual(observe(blocks,[s,t]),
            [t.rank === Math.max(0,p-1),null,t.rank !== null && t.rank < p])
          queries++
        }
      }
      cases++
    }
  }
}
assert.ok(detected > 0)
console.log({cases, queries, droppedMarkFailures: detected})
