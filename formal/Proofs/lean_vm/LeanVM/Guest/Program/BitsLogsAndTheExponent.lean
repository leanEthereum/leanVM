/-
  LeanVM.Guest.Program.BitsLogsAndTheExponent

  The guest's section "bits, logs, and the exponent".
-/

module

public import LeanVM.Guest.Program.FieldPacking

/-!
# Bits, logs, and the exponent
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- A read-only lookup table over the exponent domain, read at runtime g-powers through the pointer it returns: a run of this function's frame, so an entry is one `SET`. gSquares[g^j] = g^(2^j) turns integer sums of powers of two into field products. It spans SIZE_BITS because `log2_ceil_in_the_exponent` bounds its result there and indexes it at g^L. Past them, the opening selector's nibble shares: g^(u 2^(4j)) at SIZE_BITS + 16j + u. Takes nothing; returns the table's pointer. -/
guest_fn exponentTables : Word := do
  let gSquares ← B.stackBuf (WIN_TAB_AT + SPLIT_TAB + 2 * SPLIT_TAB_LEN)
  for j in [0:SIZE_BITS] do
    gSquares[j] := GEN ^ (2 ^ j)
  for j in [0:SEL_TAB_NIBBLES] do
    for u in [0:16] do
      gSquares[SIZE_BITS + 16 * j + u] := GEN ^ (u * 2 ^ (4 * j))
  -- Then the rank keys g^(kappa RANK_STRIDE) of the placement orders.
  for k in [0:SIZE_BITS] do
    gSquares[RANK_KEYS_AT + k] := GEN ^ (k * RANK_STRIDE)
  -- Then each bus block group's side.
  for s in [0:N_GKR_SIDES] do
    for gi in [arrInt SIDE_GROUP_START s:arrInt SIDE_GROUP_START (s + 1)] do
      gSquares[SIDE_TAB_AT + gi] := s
  -- Then a bit window's pattern by its g-power, for `query_window`.
  for n in [0:WIN_TAB_LEN] do
    gSquares[WIN_TAB_AT + n] := n
  -- Last, a path window's shift past a bit, for `walk_link`: a table for the windows whose bit is 0, then one for those whose bit is 1.
  for half in [0:2] do
    for b in [0:QW] do
      for n in [0:2 ^ QW] do
        let at_ := WIN_TAB_AT + SPLIT_TAB + SPLIT_TAB_LEN * half + 2 ^ QW * b + n
        if (n / 2 ^ b) % 2 = half then
          gSquares[at_] := GEN ^ (n / 2 ^ (b + 1))
        else if half = 0 then
          gSquares[at_] := 0
        else
          gSquares[at_] := GEN ^ (2 ^ QW)
  let table ← B.shifted (← B.addr gSquares) 0
  -- The run's ends are read through its pointer, so the whole run is memory.
  assert_gpow table
  let last ← val (table * GEN ^ (WIN_TAB_AT + SPLIT_TAB + 2 * SPLIT_TAB_LEN - 1))
  assert_gpow last
  return table

/-- g^value for a concrete integer `value` < 2^LOG_WORD_BITS: advice-decompose its bits, tie them back to the word, and assemble Π g^(bit_j·2^j). Returns g^value. -/
guest_fn gPowerOfWord (value : Word) : Ex := do
  let bits ← B.stackBuf LOG_WORD_BITS
  hint_bits bits value 0 LOG_WORD_BITS  -- advice, pinned below: each a bit, and together the word
  let mut word : FW := 0
  let mut gValue : FW := 1
  for j in [0:LOG_WORD_BITS] do
    let bit := bits[j]
    bits[j] := bit * bit  -- written again: bit = bit^2, so it is 0 or 1
    word ← fold (word + bit * 2 ^ j)
    gValue ← fold (gValue * (1 + bit * (1 + GEN ^ (2 ^ j))))
  assert word == value
  return gValue

/-- x = g^e with e < 2^(4 SEL_TAB_NIBBLES): hinted g-power digits, each range-checked below 16, whose weighted product is x. A g-power past that, a "negative" difference of two small exponents above all, has no such digits. `gSquares` is `exponent_tables`' table; returns nothing. -/
guest_fn assertSmallGPower (x gSquares : Word) : Unit := do
  let digits ← B.stackBuf SEL_TAB_NIBBLES
  B.hintDigitsExp digits x (4 * SEL_TAB_NIBBLES) SEL_TAB_NIBBLES 4 0  -- advice, pinned by the range checks and the product
  let shares : Shifted := ⟨gSquares, SIZE_BITS⟩
  assert log digits[0] < 16
  let mut rebuilt ← val shares[digits[0]]
  for j in [1:SEL_TAB_NIBBLES] do
    let d := digits[j]
    assert log d < 16
    rebuilt ← val (rebuilt * shares[GEN ^ (16 * j) * d])
  assert rebuilt == x

/-- g^L, L = max(log2_ceil(N), floor), given g_N = g^N. L is advice, pinned by 2^L - N >= 0 and, above the floor, N - 2^(L-1) - 1 >= 0, each a g-power with a small exponent (a negative one wraps around the order of g). The first bounds N below 2^nbits, as L < SIZE_BITS = nbits. N must be known nonnegative: at the floor only 2^floor - N is checked, which a small negative N passes too. Both callers build g_N as a product of certified powers g^(2^kappa). `gSquares` is `exponent_tables`' table; returns g^L. -/
guest_fn log2CeilInTheExponent (floor nbits : Nat) (gN gSquares : Word) : Word := do
  let bits ← B.stackBuf SIZE_BITS  -- nbits = SIZE_BITS at both callers
  hint_bits_exp bits gN nbits
  let gLog ← hint_log2_ceil bits nbits floor
  assert log gLog < SIZE_BITS
  assert log (gLog / GEN ^ floor) < SIZE_BITS
  assertSmallGPower.call (gSquares[gLog] / gN) gSquares  -- 2^L - N >= 0
  vm_if gLog != GEN ^ floor then
    assertSmallGPower.call (gN * INV_GEN / gSquares[(gLog * INV_GEN : Ex)]) gSquares  -- N - 2^(L-1) - 1 >= 0
  return gLog

/-- log(w) < 2^width, a range check at the compile-time bound 2^width. Windows are 1 to WIN_TAB_BITS bits wide. -/
inline_fn assertWindow (w : Word) (width : Nat) : Unit := do
  if 1 ≤ width ∧ width ≤ WIN_TAB_BITS then
    assert log w < 2 ^ width
  else
    assert 0 == 1  -- no window is wider than the window table covers

/-- Bits start..start+width of `word` into wins[slot] as g^n, n the integer they spell, range checked below 2^width. Returns n's bit pattern, `tabs[g^n]` (`query_tables`). -/
inline_fn queryWindow (word : Word) (wins : List V) (tabs : Word) (slot start width : Nat) : Word := do
  B.hintWindowsExp wins[0:slot + 1] word start width 1 slot  -- advice, pinned by the range check and the caller's rebuilt word
  let w := wins[slot]
  assertWindow w width
  val tabs[w]

/-- A window whose bits cross a limb boundary `cut` bits in: its two runs hinted and range checked apart, each read as its bit pattern into parts[0], parts[1], and joined in the exponent into wins[slot]. -/
inline_fn queryWindowSplit (word : Word) (wins : List V) (tabs : Word) (parts : List V) (slot start width cut : Nat) : Unit := do
  B.hintWindowsExp parts[0:2 + 1] word start cut 1 2
  B.hintWindowsExp parts[0:3 + 1] word (start + cut) (width - cut) 1 3
  let lo := parts[2]
  let hi := parts[3]
  assertWindow lo cut
  assertWindow hi (width - cut)
  let mut hp := hi  -- hi^(2^cut) = g^(n_hi 2^cut)
  for _ in [0:cut] do
    hp ← val (hp * hp)
  wins[slot] := lo * hp
  parts[0] := tabs[lo]
  parts[1] := tabs[hi]

set_option maxHeartbeats 4000000 in
/-- The squeezed word's bits are advice HERE, in windows: a window of w bits is hinted as g^n, n the integer they spell, range checked below 2^w and read back as n's bit pattern. Each depth-bit group is a query position (little-endian), whose windows are its path bits QW at a time from the bottom, then the cap leaf's index: `walk_path` dispatches on the path's. Query j's run of windows is at queries[g^(Q_WINS + j)]. The bits above the last position are windows too, and the windows' patterns, shifted to their places, must rebuild the word. A position whose bits cross a 64-bit limb splits there, the polynomial basis shifting a run as a whole only inside one limb.

Takes the squeezed word, the queries' record it writes (`queries[g^j]` query j's position, `queries[g^(Q_WINS + j)]` its windows' pointer) and `tabs`, the window table (`exponent_tables` at WIN_TAB_AT); returns nothing. -/
guest_fn decodeQueryWindows (depth capDepth : Nat) (squeezedWord queries tabs : Word) : Unit := do
  let perWord := FIELD_BITS / depth
  let path := depth - capDepth
  let nWin := path / QW + 1
  let wins ← B.stackBuf QUERY_WINDOWS_CAP
  let winsPtr ← B.addr wins
  let mut reconstructed : FW := 0
  for j in [0:perWord] do
    let base := j * depth
    let at0 := j * nWin
    -- bits of this position below the next limb; at least `depth` when it does not cross one
    let cut := 64 - base % 64
    let mut pLo : FW := 0
    let mut pHi : FW := 0
    for i in [0:nWin] do
      -- window i: QW path bits, then the cap leaf's index
      let (off, width) := if i + 1 = nWin then (path, capDepth) else (QW * i, QW)
      if off + width ≤ cut then
        pLo ← fold (pLo + queryWindow squeezedWord wins tabs (at0 + i) (base + off) width * arrWord COORD_BASIS off)
      else if off < cut then
        let parts ← B.stackBuf 4
        queryWindowSplit squeezedWord wins tabs parts (at0 + i) (base + off) width (cut - off)
        pLo ← fold (pLo + parts[0] * arrWord COORD_BASIS off)
        pHi ← fold (pHi + parts[1])
      else
        pHi ← fold (pHi + queryWindow squeezedWord wins tabs (at0 + i) (base + off) width * arrWord COORD_BASIS (off - cut))
    if cut < depth then
      queries[GEN ^ j] := pLo + arrWord COORD_BASIS cut * pHi
      reconstructed ← fold (reconstructed + (arrWord COORD_BASIS base * pLo + arrWord COORD_BASIS (base + cut) * pHi))
    else
      queries[GEN ^ j] := pLo
      reconstructed ← fold (reconstructed + arrWord COORD_BASIS base * pLo)
    -- the run of windows from at0 on, its `addr` made a value (at0 = 0 too)
    queries[GEN ^ (Q_WINS + j)] := (← B.shifted winsPtr at0)
  -- The bits above the last position, seven at a time: `FIELD_BITS % depth` bits, at most four windows at every depth in use
  -- (`placeholders.rs` asserts it).
  let rest ← B.stackBuf 4
  for i in [0:(FIELD_BITS - perWord * depth + 6) / 7] do
    let start := perWord * depth + 7 * i
    let width := if start + 7 ≤ FIELD_BITS then 7 else FIELD_BITS - start
    reconstructed ← fold (reconstructed + queryWindow squeezedWord rest tabs i start width * arrWord COORD_BASIS start)
  assert reconstructed == squeezedWord

/-- The permutation that absorbs a grinding nonce must leave its fourth lane, `lane`, which `challengeLanes` proves in K, with the low nbits zero (transcript::grind_check, 0 < nbits < 64). That lane is rebuilt from windows of its bits at and above nbits only, which IS the claim. The windows are WIN_TAB_BITS wide but the top one, each range checked and read as its bit pattern, then joined by Horner in x, which is GEN: no shift leaves the limb. The honest prover searches the smallest nonces while verification permits the full field: each candidate still costs one permutation and passes with probability 2^-nbits. `tabs` is the window table; returns nothing. -/
inline_fn grindCheck (lane : Word) (tabs : Shifted) (nbits : Nat) : Unit := do
  let nWin := (BASE_FIELD_BITS - nbits + WIN_TAB_BITS - 1) / WIN_TAB_BITS
  let top := BASE_FIELD_BITS - nbits - WIN_TAB_BITS * (nWin - 1)
  let wins ← B.stackBuf (BASE_FIELD_BITS / WIN_TAB_BITS + 1)
  -- Advice: the windows, pinned by their range checks and the lane they rebuild.
  B.hintWindowsExp wins[0:nWin - 1] lane nbits WIN_TAB_BITS (nWin - 1) 0
  B.hintWindowsExp wins[0:nWin] lane (nbits + WIN_TAB_BITS * (nWin - 1)) top 1 (nWin - 1)
  let w := wins[nWin - 1]
  assertWindow w top
  let mut rebuilt ← val tabs[w]
  for i in [1:nWin] do
    let w := wins[nWin - 1 - i]
    assertWindow w WIN_TAB_BITS
    rebuilt ← val (rebuilt * GEN ^ WIN_TAB_BITS + tabs[w])
  assert rebuilt * GEN ^ nbits == lane

end
end LeanVM.Guest.Program
