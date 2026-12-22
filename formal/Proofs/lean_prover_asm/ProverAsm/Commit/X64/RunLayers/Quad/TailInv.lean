module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailKit
public import ProverAsm.Commit.X64.RunLayers.Memcpy
public import ProverAsm.Commit.X64.RunLayers.Lanes

/-!
# The radix-4 closure: a group's last lanes, their facts

Group `i`, lane `c` next, `r = n - c < 8` lanes left (`TailG`): the loop's facts, the group's rows,
and the tail's ghosts read for `r` (`Reads (tA s r)`). The half-rows the tail loads, as the input's
words (`LanesG` from ghost `120`, lanes below `n`); the frame's buffer at region offset `40` holding
half-row `k`'s lanes below `n` after its `memcpy` (`BufK`).

- `P269`: `r ≥ 4`, the rows' first halves at lane `c` (`ChunkG`, with a source `SrcG`);
- `PL s k`: after the `memcpy` of half-row `k`: `r < 4` (`k` even) or `r > 4` (`k` odd), half-rows
  `0 … k - 1` loaded (`halfL k`).

The measure: the tail's cuts at positions `4n + p` (`μT p`), above the inner loop's.

`in_word`, `buf_word`, `ld_call`: a leaf's call of `memcpy` into the buffer, from the input's words.
`tail_193`, `tail_1431`: a group's end, its lanes done: the next group's head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- **The tail's facts**: group `i`, lane `c` next with `n - c < 8` lanes left, its ghosts read. -/
def TailG (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) (i c : Nat) : Prop :=
  QL S a m0 g d ∧ i < a.q ∧ c ≤ a.n ∧ a.n < c + 8 ∧ LaneG a g s i c ∧ Reads (tA s (a.n - c)) c g

/-- The tail's ghosts read for its count. -/
theorem TailG.reads {S : Nat} {a : QuadArgs} {m0 : MachineData} {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : Reads (tA s (a.n - c)) c g := ht.2.2.2.2.2

/-- **Before the first whole load** (`c269`, `c476`): `r ≥ 4`, the rows' first halves at lane `c`. -/
def P269 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c + 4 ≤ a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c) ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- Half-rows `0 … k - 1` as loaded. -/
def halfL (k : Nat) : List (Nat × Nat × Nat) := (List.range k).map fun m => (0, m / 2, m % 2)

/-- **The buffer holds half-row `k`**: its lanes below `n`, the input's. -/
def BufK (a : QuadArgs) (m0 d : MachineData) (i c k : Nat) : Prop :=
  ∀ t < 4, c + 4 * (k % 2) + t < a.n →
    kAt d.dmem (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
      a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2)

/-- **After the `memcpy` of half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows' first
halves at lane `c`), half-rows `0 … k - 1` loaded, half-row `k` in the buffer. -/
def PL (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ LanesG a.shape m0.dmem i c a.n 120 g (halfL k) ∧
    BufK a m0 d i c k

end

/-- **The measure at a cut of the tail**, position `4n + p`. -/
def μT (p : Nat) (a : QuadArgs) (g : Nat → BitVec 64) : Nat := grpM a g (4 * a.n + p)

/-- **From the tail's head** (`μLane 5`) on to a cut of the tail. -/
theorem μT_lt {a : QuadArgs} {g g' : Nat → BitVec 64} {c p : Nat} (h41 : g' 41 = g 41)
    (h58 : g 58 = BitVec.ofNat 64 c) (hn : a.n < 2 ^ 64) (hc : c ≤ a.n) (hp : 6 ≤ p)
    (hp' : p < 120) : μT p a g' < μLane 5 a g := by
  unfold μT μLane
  rw [h58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact grpM_same h41 (by omega) (by unfold Wq; omega)

/-- **On in the tail.** -/
theorem μT_same {a : QuadArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h41 : g' 41 = g 41)
    (hp : p < p') (hp' : p' < 120) : μT p' a g' < μT p a g := by
  unfold μT
  exact grpM_same h41 (by omega) (by unfold Wq; omega)

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **A lane's room**: `c + 2 ^ 32` fits, `c` a lane of a row. -/
theorem tail_c32 (h : QuadPre S a m0) {i c : Nat} (hi : i < a.q) (hc : c ≤ a.n) :
    c + 2 ^ 32 ≤ 2 ^ 64 := by
  have hnw := blk_nw h
  have hbe := (nums h).1
  have : a.n ≤ a.q * a.n := Nat.le_mul_of_pos_left _ (by omega)
  simp only [QuadArgs.blk, QuadArgs.be] at hnw hbe ⊢
  omega

/-! ## The input's words -/

/-- Row `j` of group `i` where the closure reads it: the source's, else the block's. -/
def inRow (a : QuadArgs) (j i : Nat) : BitVec 64 :=
  match a.src with
  | none => a.shape.row j i
  | some (p, _) => a.shape.srow p j i

omit [Host] in
/-- **A word of the input, not yet done**, lane `l ≥ c` of row `j` of group `i`, in memory whose
block is at `(i, c)` and whose source's block is as at the entry. -/
theorem in_word_of {d : DataMem} {i c : Nat}
    (hrows : a.shape.Rows m0.dmem d i c)
    (hsrc : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      d.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) = m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x))
    (hi : i < a.q) {j l : Nat} (hj : j < 4) (hcl : c ≤ l) (hln : l < a.n) :
    kAt d (inRow a j i + BitVec.ofNat 64 (8 * l)) = a.shape.val m0.dmem i l 0 j := by
  rw [Shape.val_zero (by simpa using hj)]
  unfold inRow
  cases hs : a.src with
  | none =>
    have he := (hrows i hi l (by simpa using hln) j (by simpa using hj)).2 (by unfold Done; omega)
    unfold Shape.blkAt at he
    simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk] at he
    rw [Shape.row_chunk]
    simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk]
    rw [he]
    simp only [Shape.inAt, QuadArgs.shape_inPtr, QuadArgs.shape_start, QuadArgs.shape_n,
      QuadArgs.inPtr, hs, Option.map_none, Option.getD_none, QuadArgs.blk, addr_add, Nat.mul_add,
      Nat.add_assoc]
  | some q =>
    obtain ⟨p, len⟩ := q
    dsimp only
    rw [Shape.srow_chunk]
    have hw' := Shape.word_in (s := a.shape) (r := j * a.q + i) (l := l) (Shape.slab_row_lt hj hi)
      (by simpa using hln)
    simp only [QuadArgs.shape_n, QuadArgs.shape_be, QuadArgs.shape_q] at hw' ⊢
    simp only [Shape.inAt, QuadArgs.shape_inPtr, QuadArgs.shape_start, QuadArgs.shape_n,
      QuadArgs.inPtr, hs, Option.map_some, Option.getD_some]
    unfold kAt
    rw [wordOf_congr (d := m0.dmem) fun u hu => by rw [addr_add]; exact hsrc p len hs _ (by omega),
      Shape.srcBlk, QuadArgs.shape_start, addr_add]
    simp only [Nat.mul_add, Nat.add_assoc]

/-- **A word of the input, not yet done**, at a loop cut. -/
theorem in_word0 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {i c : Nat} (hrows : a.shape.Rows m0.dmem st.data.dmem i c) (hi : i < a.q) {j l : Nat}
    (hj : j < 4) (hcl : c ≤ l) (hln : l < a.n) :
    kAt st.data.dmem (inRow a j i + BitVec.ofNat 64 (8 * l)) = a.shape.val m0.dmem i l 0 j :=
  in_word_of hrows (fun _ _ hs => src_same h hS hA hd hs) hi hj hcl hln

/-- **A word of the input, not yet done**, after a leaf that writes only scratch, from a loop cut. -/
theorem in_word (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x)
    {i c : Nat} (hrows : a.shape.Rows m0.dmem st.data.dmem i c) (hi : i < a.q) {j l : Nat}
    (hj : j < 4) (hcl : c ≤ l) (hln : l < a.n) :
    kAt st'.data.dmem (inRow a j i + BitVec.ofNat 64 (8 * l)) = a.shape.val m0.dmem i l 0 j := by
  obtain ⟨hS0, -⟩ := stack_facts h
  refine in_word_of (rows_of_scr h hA.wf hm hw hl hrows) (fun p len hs x hx => ?_) hi hj hcl hln
  obtain ⟨hsnw, hso, -, -⟩ := src_facts h hs
  rw [← src_same h hS hA hd hs x hx]
  refine hm.sameOutside_within hA.wf hw _ fun hc => ?_
  have := hl _ hc
  rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at this
  omega

omit [Host] in
/-- `wordOf` of two pointers whose bytes agree. -/
theorem wordOf_congr2 {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    wordOf d' p' n = wordOf d p n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

omit [Host] in
/-- **A word of the buffer** at offset `40`, after a `memcpy` of `L` bytes at `x` into it. -/
theorem buf_word {d1 d2 : DataMem} {x : BitVec 64} {L t : Nat}
    (hbuf : ∀ i < 32, d2.get? (fBase 680 m0 + BitVec.ofNat 64 (40 + i)) =
      if i < L then d1.get? (x + BitVec.ofNat 64 i) else some 0)
    (ht : 8 * t + 8 ≤ L) (ht4 : t < 4) :
    kAt d2 (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) = kAt d1 (x + BitVec.ofNat 64 (8 * t)) := by
  unfold kAt
  rw [wordOf_congr2 (d := d1) (p := x + BitVec.ofNat 64 (8 * t)) fun u hu => by
    rw [addr_add, addr_add, show 40 + 8 * t + u = 40 + (8 * t + u) by omega, hbuf _ (by omega)]
    simp only [show 8 * t + u < L from by omega, ↓reduceIte]]

/-! ## A call of `memcpy` into the buffer -/

/-- **A load's leaf calls `memcpy`** to copy the input's lanes `l … l + r - 1` of row `j`, `0 < r ≤ 4`
and not yet done, into the frame's buffer (region offset `40`), to a cut `B`; the leaf writes only
scratch. `B`'s new regions, aliases and bounds given; its facts given the block as before and the
buffer's first `r` words. -/
theorem ld_call {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S) (h : QuadPre S a m0)
    (hS : 800 ≤ S) {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hb : QuadBase S a m0 st.data) (h4 : (A.regions g)[4]? = some (fBase 680 m0, 680))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 i))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p Sy lim [(4, 40, 72)] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x,
      InLim (A.envAt k g st.data) (A.dirty ++ lim ++ [(4, 40, 72)]) x →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hB : ∀ d2 : MachineData, QuadBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2))
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 40))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (.lit 0, u))
    {i c j l r : Nat} (hi : i < a.q) (hj : j < 4) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hcl : c ≤ l) (hr0 : 0 < r) (hr4 : r ≤ 4) (hlr : l + r ≤ a.n)
    (hsrc : src.eval (A.envAt k g st.data) = inRow a j i + BitVec.ofNat 64 (8 * l))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * r))
    (hQ : ∀ d2 : MachineData, QuadBase S a m0 d2 → a.shape.Rows m0.dmem d2.dmem i c →
      (∀ t < r, kAt d2.dmem (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
        a.shape.val m0.dmem i (l + t) 0 j) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' s) st1 := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnwb := blk_nw h
  rw [offStack_iff hS0] at hbo
  have hw : writesWithin Sy lim = true := writes_of_callOk2 hok
  have hin := a.shape.chunk_in (w := r) hi (by simpa using hj) (c := l) (by simpa using hlr) hr0
  simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
  -- the input's lanes: `8 r` bytes at `x`, mapped and off the stack
  obtain ⟨hxw, hxm, hxo⟩ : (inRow a j i + BitVec.ofNat 64 (8 * l)).toNat + 8 * r ≤ 2 ^ 64 ∧
      Mapped m0.dmem (inRow a j i + BitVec.ofNat 64 (8 * l)) (8 * r) ∧
      ((inRow a j i + BitVec.ofNat 64 (8 * l)).toNat + 8 * r ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (inRow a j i + BitVec.ofNat 64 (8 * l)).toNat) := by
    unfold inRow
    cases hs : a.src with
    | none =>
      dsimp only
      rw [Shape.row_chunk]
      simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk]
      have he : (a.blk + BitVec.ofNat 64 (8 * ((j * a.q + i) * a.n + l))).toNat =
          a.blk.toNat + 8 * ((j * a.q + i) * a.n + l) := toNat_add_ofNat _ _ (by omega)
      refine ⟨by rw [he]; omega, fun u hu => by rw [addr_add]; exact hbm _ (by omega), by rw [he]; omega⟩
    | some q =>
      obtain ⟨p, len⟩ := q
      dsimp only
      obtain ⟨hsnw, hso, -, hsm⟩ := src_facts h hs
      rw [Shape.srow_chunk]
      simp only [QuadArgs.shape_q, QuadArgs.shape_n]
      have he : (a.shape.srcBlk p + BitVec.ofNat 64 (8 * ((j * a.q + i) * a.n + l))).toNat =
          (a.shape.srcBlk p).toNat + 8 * ((j * a.q + i) * a.n + l) := toNat_add_ofNat _ _ (by omega)
      refine ⟨by rw [he]; omega, fun u hu => by rw [addr_add]; exact hsm _ (by omega),
        by rw [he]; omega⟩
  refine memcpy_to_buf hmc (by omega) h hS (bo := 40) (by decide) hA hb h4 hnout hm hpc hBi hok
    (fun x hx => .inr (hlim x hx)) hcov hB hrsp hrdi hrsi hrdx hzw (by omega) (by omega) hxw hxm hxo
    hsrc hlen fun d2 hb2 hblk2 hbuf => hQ d2 hb2 ?_ fun t ht => ?_
  · refine (rows_of_scr h hA.wf hm hw hlim hrows).frame fun x hx => ?_
    simp only [QuadArgs.shape_be, QuadArgs.shape_blk] at hx ⊢
    exact hblk2 x hx
  · rw [buf_word hbuf (by omega) (by omega), addr_add, ← Nat.mul_add]
    exact in_word h hS hA hd hm hw hlim hrows hi hj (by omega) (by omega)

/-- **A cut with `R13`'s regions after a call**: its new regions, aliases and bounds. -/
theorem b13_facts (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl)
    (hBbd : B.bounds = bnds) (hlow : ∀ j < 29, g2 j = g j) (hG : G11 a m0 g)
    (hb2 : QuadBase S a m0 d2) :
    Fresh2 m0 d2 (OutB S a m0) B g2 13 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hG2 := G11_of hG hlow
  have hR2 : B.regions g2 = R13 a m0 := rs13_R (B := B.toCut) hBrs
    ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
  exact ⟨fresh2_none (by rw [hBrs]; decide),
    by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR2, List.append_nil]) hb2.2,
    by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩

/-! ## A walk's leaves: refuted, or handled -/

/-- A leaf's call returns at the cut's `ret`. -/
def retB (A : Cut2) : Stop → Bool
  | .call _ i => i == A.ret
  | .callAt _ i => i == A.ret
  | _ => true

/-- **A walk whose every leaf is refuted (`dead`) or handled (`live`)**, its calls returning at the
cut's `ret`. -/
theorem At2.walkT {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) {dead live : Leaf → Bool}
    (hchk : lv.all (fun lf => retB A lf.stop && (dead lf || live lf)) = true)
    (hdead : ∀ lf ∈ lv, dead lf = true → ¬CondsOk (A.envAt k g st.data) lf.conds)
    {R : MachineState → Prop}
    (hlive : ∀ lf ∈ lv, live lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf st' hh => ?_)
  · have h1 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk lf hlf)).1
    rcases lf with ⟨cs, S', stop⟩
    cases stop <;> simp only [retB, beq_iff_eq] at h1 <;> first | trivial | (subst h1; rfl)
  · have h2 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk lf hlf)).2
    cases hd : dead lf
    · rw [hd, Bool.false_or] at h2
      exact hlive lf hlf h2 st' hh
    · exact absurd hh.2.1 (hdead lf hlf hd)

/-! ## The loads -/

/-- **The tail's facts under an edge that sets only the lanes' ghosts** (from `120`). -/
theorem TailG.keep {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 120 ≤ q.1) (hb : QuadBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j < 120, gOf σ E j = g j := fun j hj => (gOf_below hj hk).trans (congrFun hE j)
  obtain ⟨hq, hi, hc, hnc, hL, hv⟩ := ht
  refine ⟨hq.of_low hb (fun j hj => hkeep j (by omega)) (hkeep 55 (by omega)) (hkeep 56 (by omega)),
    hi, hc, hnc, hL.of_eq fun j hj => hkeep j (by omega), fun j x hx => ?_⟩
  have hj := tA_dom hx
  simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
  rw [hkeep j (by omega)]
  exact hv j x hx

/-- The chunks' ghosts under an edge that sets only ghosts from `120`. -/
theorem ChunkG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 120 ≤ q.1) :
    ChunkG a (gOf σ E) i c := fun r hr =>
  ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hch r hr)

theorem SrcG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hs : SrcG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 120 ≤ q.1) :
    SrcG a (gOf σ E) i c := by
  obtain ⟨p, len, hs, hr⟩ := hs
  exact ⟨p, len, hs, fun r hr' => ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hr r hr')⟩

omit [Host] in
theorem halfL_succ (k : Nat) : halfL (k + 1) = halfL k ++ [(0, k / 2, k % 2)] := by
  simp [halfL, List.range_succ]

/-- **The half-rows loaded, kept** by an edge that sets only ghosts past theirs. -/
theorem lanes_keepK {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {d0 : DataMem} {i c lim k : Nat}
    (hL : LanesG a.shape d0 i c lim 120 g (halfL k)) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 120 + 4 * k ≤ q.1) : LanesG a.shape d0 i c lim 120 (gOf σ E) (halfL k) := by
  intro e he t ht hl
  have he' := he
  simp only [halfL, List.mem_map, List.mem_range] at he'
  obtain ⟨m, hm, rfl⟩ := he'
  show K.ofLane (UInt64.ofBitVec (gOf σ E _)) = _
  rw [gOf_below (by simp only [gh]; omega) hk, hE]
  exact hL _ he t ht hl

omit [Host] in
/-- **One more half-row.** -/
theorem lanes_snoc {sh : Shape} {d0 : DataMem} {i c lim : Nat} {g : Nat → BitVec 64}
    {L : List (Nat × Nat × Nat)} {e : Nat × Nat × Nat} (hL : LanesG sh d0 i c lim 120 g L)
    (he : ∀ t < 4, c + 4 * e.2.2 + t < lim →
      kg g (gh 120 e.1 e.2.1 e.2.2 t) = sh.val d0 i (c + 4 * e.2.2 + t) e.1 e.2.1) :
    LanesG sh d0 i c lim 120 g (L ++ [e]) := fun e' he' =>
  (List.mem_append.mp he').elim (hL e') fun h => by rw [List.mem_singleton.mp h]; exact he

omit [Host] in
/-- **A half-row past `n`**: nothing to load. -/
theorem lanes_pad {sh : Shape} {d0 : DataMem} {i c lim : Nat} {g : Nat → BitVec 64}
    {e : Nat × Nat × Nat} (hpad : lim ≤ c + 4 * e.2.2) :
    ∀ t < 4, c + 4 * e.2.2 + t < lim →
      kg g (gh 120 e.1 e.2.1 e.2.2 t) = sh.val d0 i (c + 4 * e.2.2 + t) e.1 e.2.1 :=
  fun _ _ hl => absurd hl (by omega)

/-- **A half-row from the buffer**: its ghosts the buffer's words, half-row `k`. -/
theorem lanes_buf {E : Env} {g' : Nat → BitVec 64} {i c k : Nat}
    (hR4 : E.regions[4]? = some (fBase 680 m0, 680)) (hbuf : ∀ t < 4, c + 4 * (k % 2) + t < a.n →
      kAt E.mem0 (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
        a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2))
    (hv : ∀ t < 4, g' (gh 120 0 (k / 2) (k % 2) t) = (Sym.load 4 (40 + 8 * t) 8).eval E) :
    ∀ t < 4, c + 4 * (k % 2) + t < a.n →
      kg g' (gh 120 0 (k / 2) (k % 2) t) = a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2) :=
  fun t ht hl => by
    show K.ofLane (UInt64.ofBitVec (g' _)) = _
    rw [hv t ht]
    show K.ofLane (UInt64.ofBitVec (E.load 4 (40 + 8 * t) 8)) = _
    rw [Lone.kAt_load hR4]
    exact hbuf t ht hl

/-- **A half-row loaded whole**, row `j`'s first: its ghosts the words of a region at the row's
input at lane `c`. -/
theorem lanes_whole {E : Env} {g' : Nat → BitVec 64} {i c j r : Nat}
    (hi : i < a.q) (hj : j < 4) (hrows : a.shape.Rows m0.dmem E.mem0 i c)
    (hsrc : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) = m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x))
    (hreg : E.regions[r]? = some (inRow a j i + BitVec.ofNat 64 (8 * c), 32))
    (hv : ∀ t < 4, g' (gh 120 0 j 0 t) = (Sym.load r (8 * t) 8).eval E) :
    ∀ t < 4, c + 4 * 0 + t < a.n →
      kg g' (gh 120 0 j 0 t) = a.shape.val m0.dmem i (c + 4 * 0 + t) 0 j := fun t ht _ => by
  show K.ofLane (UInt64.ofBitVec (g' _)) = _
  rw [hv t ht]
  show K.ofLane (UInt64.ofBitVec (E.load r (8 * t) 8)) = _
  rw [Lone.kAt_load hreg, addr_add, ← Nat.mul_add, Nat.mul_zero, Nat.add_zero]
  exact in_word_of hrows hsrc hi hj (by omega) (by omega)

/-! ## The rows' first halves at lane `c` as regions -/

omit [Host] in
/-- The rows' first halves at lane `c`: the block's (regions `13` to `16`), with a source also the
source's (`17` to `20`). -/
def ldX (s : Bool) : List (Nat × Nat) :=
  [(64, 32), (65, 32), (66, 32), (67, 32)] ++ if s then [(68, 32), (69, 32), (70, 32), (71, 32)] else []

/-- Their aliases. -/
def ldY (s : Bool) : List (Sym × Nat × Int) :=
  [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0)] ++
    if s then [(a8 46, 17, 0), (a8 61, 18, 0), (a8 62, 19, 0), (a8 63, 20, 0)] else []

omit [Host] in
theorem ldRs_eq (s : Bool) : ldRs s = rs13 ++ ldX s := by cases s <;> rfl

omit [Host] in
theorem ldAl_eq (s : Bool) : ldAl s = cellAl ++ ldY s := by cases s <;> rfl

omit [Host] in
theorem blkRs_eq : blkRs = rs13 ++ ldX false := rfl

omit [Host] in
theorem blkAl_eq : blkAl = cellAl ++ ldY false := rfl

/-- **The rows' first halves at lane `c` as a cut's new regions**: the block's born and writable,
the source's read-only. -/
theorem fresh_ld (h : QuadPre S a m0) (hS : 800 ≤ S) {B : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hBrs : B.rs = rs13 ++ ldX s)
    (hR : B.regions g = R13 a m0 ++ (ldX s).map fun p => (g p.1, p.2))
    (hro13 : ∀ r < 13, r ≠ 0 → r ≠ 4 → r ∈ B.ro) (hborn : B.born = [13, 14, 15, 16])
    (hro : B.ro = roB ++ (if s then [17, 18, 19, 20] else [])) {i c : Nat} (hi : i < a.q)
    (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    Fresh2 m0 d (OutB S a m0) B g 13 := by
  refine fresh_chunks h hS R13_ok hk hR (nR := 13) rfl hro13 hi hc (by decide) fun r b n hr hb => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [regions_hi (B := B.toCut) hBrs (m := 13) rfl] at hb
  rw [hborn, hro]
  cases s with
  | false =>
    rcases j with _ | _ | _ | _ | j <;> simp [ldX] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩]
  | true =>
    obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [ldX] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨0, by simp, rfl, by decide, by decide, p, len, hs, hsr 0 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨1, by simp, rfl, by decide, by decide, p, len, hs, hsr 1 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨2, by simp, rfl, by decide, by decide, p, len, hs, hsr 2 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨3, by simp, rfl, by decide, by decide, p, len, hs, hsr 3 (by decide)⟩⟩]

/-- **The rows' first halves' aliases**: each region's base is its row's word at lane `c`. -/
theorem al_ld {B : Cut2} {s s' : Bool} {g : Nat → BitVec 64} {d : MachineData}
    {i c : Nat} (hBrs : B.rs = rs13 ++ ldX s) (hL : LaneG a g s' i c) (hs' : s = true → s' = true)
    (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    ∀ q ∈ ldY s, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hbase : ∀ j x, (ldX s)[j]? = some (x, 32) → (B.envAt k g d).base (13 + j) = g x :=
    fun j x hx => Env.base_eq (n := 32) (by
      show (B.regions g)[13 + j]? = _
      rw [regions_hi (B := B.toCut) hBrs (m := 13) rfl, hx]
      rfl)
  obtain ⟨-, h42, h43, h44, h45, h58, -⟩ := id hL
  have hblk : ∀ j < 4, ∀ x, g (42 + j) = x → x + BitVec.ofNat 64 (8 * c) = g (64 + j) →
      (a8 (42 + j)).eval (B.envAt k g d) = g (64 + j) := fun j _ x hx he =>
    (a8_eval (c := c) rfl h58).trans ((congrArg (· + _) hx).trans he)
  intro q hq
  cases s with
  | false =>
    simp only [ldY, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> rw [h0, BitVec.add_zero]
    · exact (hblk 0 (by decide) _ h42 (hch 0 (by decide)).symm).trans (hbase 0 64 rfl).symm
    · exact (hblk 1 (by decide) _ h43 (hch 1 (by decide)).symm).trans (hbase 1 65 rfl).symm
    · exact (hblk 2 (by decide) _ h44 (hch 2 (by decide)).symm).trans (hbase 2 66 rfl).symm
    · exact (hblk 3 (by decide) _ h45 (hch 3 (by decide)).symm).trans (hbase 3 67 rfl).symm
  | true =>
    obtain rfl := hs' rfl
    obtain ⟨p, len, hs, h46, -, h61, h62, h63, -⟩ := hL.src_true
    obtain ⟨p', len', hs', hsr⟩ := hsrc rfl
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    simp only [ldY, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      rw [h0, BitVec.add_zero]
    · exact (hblk 0 (by decide) _ h42 (hch 0 (by decide)).symm).trans (hbase 0 64 rfl).symm
    · exact (hblk 1 (by decide) _ h43 (hch 1 (by decide)).symm).trans (hbase 1 65 rfl).symm
    · exact (hblk 2 (by decide) _ h44 (hch 2 (by decide)).symm).trans (hbase 2 66 rfl).symm
    · exact (hblk 3 (by decide) _ h45 (hch 3 (by decide)).symm).trans (hbase 3 67 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h46).trans (hsr 0 (by decide)).symm)).trans
        (hbase 4 68 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h61).trans (hsr 1 (by decide)).symm)).trans
        (hbase 5 69 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h62).trans (hsr 2 (by decide)).symm)).trans
        (hbase 6 70 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h63).trans (hsr 3 (by decide)).symm)).trans
        (hbase 7 71 rfl).symm

/-! ## A group's end -/

omit [Host] in
/-- What `σEnd` sets. -/
theorem svEnd : sv σEnd 41 = .bin .add .W64 (.var 41) (.lit 1) ∧ sv σEnd 46 = .var 47 ∧
    ∀ j < 4, sv σEnd (42 + j) = .bin .add .W64 nS8 (.var (42 + j)) := by
  decide

omit [Host] in
theorem σEnd_lo : ∀ q ∈ σEnd, 41 ≤ q.1 := by decide

/-- **A group's end, at the next group's head**: its lanes done, `i + 1 < q`. -/
theorem tail_193 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hq : QL S a m0 g st.data) {s : Bool}
    {i c : Nat} (hL : LaneG a g s i c) (hi : i + 1 < a.q)
    (hR4 : (A.envAt k g st.data).regions[4]? = some (fBase 680 m0, 680)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + c193.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σEnd A c193 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (c193.envAt k (gOf σEnd (A.envAt k g st.data)) st'.data) c193.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hsw : s = true → ∀ j < 3, ∀ u < 8,
      findWrite 4 (592 + 8 * j + u) (Sy.mem ++ Sy.known) = some (.var (72 + j), u))
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g' st' ∧
      g' 41 = BitVec.ofNat 64 (i + 1) := by
  obtain ⟨⟨hb0, hG⟩, -, -, h56, -⟩ := id hq
  obtain ⟨h41, h42, h43, h44, h45, -, hsrc⟩ := hL
  let E := A.envAt k g st.data
  have e56 : E.vars 56 = BitVec.ofNat 64 a.n := h56
  have hlow : ∀ j < 41, gOf σEnd E j = g j := fun j hj => gOf_below hj σEnd_lo
  have g41 : gOf σEnd E 41 = BitVec.ofNat 64 (i + 1) := by
    show (sv σEnd 41).eval E = _
    rw [svEnd.1]
    show BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1) = _
    rw [add64, h41, ← BitVec.ofNat_add]
  have hrow : ∀ j < 4, g (42 + j) = a.shape.row j i := fun j hj => by
    interval_cases j
    exacts [h42, h43, h44, h45]
  have hnext : ∀ j < 4, gOf σEnd E (42 + j) = a.shape.row j (i + 1) := fun j hj => by
    have he : gOf σEnd E (42 + j) =
        BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 56) (BitVec.ofNat 64 8)) (g (42 + j)) := by
      show (sv σEnd (42 + j)).eval E = _
      rw [svEnd.2.2 j hj]
      rfl
    rw [he, add64, mul64, e56, hrow j hj, ← BitVec.ofNat_mul, BitVec.add_comm, Nat.mul_comm,
      ← QuadArgs.shape_n, Shape.row_succ]
  have g46 : gOf σEnd E 46 = g 47 := by
    show (sv σEnd 46).eval E = _
    rw [svEnd.2.1]
    rfl
  have hgrp : ∀ d' : MachineData, d' = st'.data → GrpG a m0 (gOf σEnd E) d' (i + 1) := by
    rintro d' rfl
    refine ⟨g41, hnext 0 (by omega), hnext 1 (by omega), hnext 2 (by omega), hnext 3 (by omega), ?_⟩
    revert hsrc
    cases hs : a.src with
    | none => exact fun ⟨_, _, h47⟩ => g46.trans h47
    | some q =>
      obtain ⟨p, len⟩ := q
      rintro ⟨rfl, -, h47, -, -, -, h72, h73, h74, -, -⟩
      refine ⟨g46.trans h47, fun t h1 h4 => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      rw [show 584 + 8 * (j + 1) = 592 + 8 * j by omega,
        word_known hm hR4 (o := 592 + 8 * j) (by omega) (hsw rfl j (by omega))]
      have hj3 : j < 3 := by omega
      have : (Sym.var (72 + j)).eval E = a.shape.srow p (j + 1) (i + 1) := by
        show g (72 + j) = _
        interval_cases j
        exacts [h72, h73, h74]
      rw [this]
  exact Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc hok hlim hcov rfl rfl rfl
    (fun j hj => hlow j (by omega)) (Q := fun g' d => P193 S a m0 g' d ∧ g' 41 = BitVec.ofNat 64 (i + 1))
    fun hb' _ => ⟨⟨hq.of_low hb' (fun j hj => hlow j (by omega)) (gOf_not_mem (by decide))
      (gOf_not_mem (by decide)), i + 1, hi, hgrp _ rfl, hrows.next⟩, g41⟩)

/-- **A group's end, at the return**: its lanes done, every group done. -/
theorem tail_1431 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hq : QL S a m0 g st.data) {i : Nat}
    (hi : i + 1 = a.q) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + c1431.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 [] A c1431 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (c1431.envAt k (gOf [] (A.envAt k g st.data)) st'.data) c1431.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g' st' := by
  obtain ⟨⟨hb0, hG⟩, -⟩ := hq
  exact to_lp0 h hS hA hb0 hG hm hpc hok hlim hcov rfl rfl rfl (fun _ _ => rfl) fun hb' hG' =>
    ⟨⟨hb', hG'⟩, by have := hrows.next; rwa [hi] at this⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
