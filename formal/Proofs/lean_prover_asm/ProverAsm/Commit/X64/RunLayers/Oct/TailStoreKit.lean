module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit

/-!
# The radix-8 closure: a group's last lanes, the stores' step

After the schedule (`c2454 s`, `c2454B s` with `r ≥ 4`) the code stores the sixteen output
half-rows, row by row: with `r < 4` it writes row `j`'s first half to the frame's buffer and
`memcpy`s its `r` words to the block (`cS s (2j)`); with `r > 4` it stores row `j`'s first half whole
(region `14 + j`), writes its second half to the buffer and `memcpy`s its `r - 4` words
(`cS s (2j + 1)`); with `r = 4` it stores the eight first halves whole. Then the group's end `c287`.

The stores keep `r` in R15 and `min(r, 4)` in RBX, ghosts `117` and `118`, which the edge into the
stores sets (`σS`) and the stores' readings `tS` read. `PStore s k`: after the `memcpy` of output
half-row `k`, rows `0 … k / 2` stored (`RowsP`). `to_cS`: a leaf's `memcpy` into `cS s k'`;
`rows_end`: a group's end, every row stored. `st_step`: a store's walk, its leaves checked by one
Boolean (`stLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The stores' cuts -/

/-- The directive after the `memcpy` of output half-row `k`. -/
def retS (k : Nat) : Nat := stSites.getD k 0 + 1

/-- The output half-rows in the frame from the outputs' stores on; row `0`'s first half is in
YMM9, then the buffer. -/
def fOut : List (Nat × Nat × Nat × Nat) :=
  [(64, 12, 6, 1), (96, 12, 6, 0), (192, 10, 2, 0), (288, 9, 1, 0), (384, 11, 4, 0), (512, 9, 0, 1),
    (576, 9, 1, 1), (608, 10, 3, 0), (672, 12, 7, 0), (704, 11, 5, 0), (736, 11, 4, 1),
    (768, 10, 3, 1), (928, 10, 2, 1), (960, 12, 7, 1), (992, 11, 5, 1)]

/-- The registers `memcpy` keeps in the stores: `r` (R15, ghost `117`) and `min(r, 4)` (RBX, `118`). -/
def regsS : List (Reg64 × Sym) :=
  [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40), (.rbx, .var 118), (.r12, .var 65), (.r14, nnS),
    (.r15, .var 117), (.r13, .var 76)]

/-- **After the `memcpy` of output half-row `k`**: `k` even with `r < 4`, odd with `r > 4`. The last
`memcpy` with `r < 4` takes `8 min(r, 4)` in RBX; the last with `r > 4` is after R15's restore. -/
def cS (s : Bool) (k : Nat) : Cut2 where
  i := retS k
  rs := if k % 2 = 1 then rs14 ++ tlX false else rs14
  regs := if k = 14 then regsS.filter (·.1 != .rbx)
    else if k = 15 then regsS.map fun q => if q.1 == .r15 then (.r15, .var 30) else q
    else regsS
  words := tailW s 16 ++ laneW fOut
  bounds := bnds
  aliases := if k % 2 = 1 then cellAl ++ tlAl false else cellAl
  dirty := if k % 2 = 1 then halfD else frD
  labels := labR
  born := if k % 2 = 1 then (List.range 8).map (14 + ·) else []
  ro := if k % 2 = 1 then tlRo false else roL
  ret := if k + 2 < 16 then retS (k + 2) else 0

/-- **The stores' readings**: the tail's, `r` (`117`) and `min(r, 4)` (`118`). -/
def tS (s : Bool) (r : Nat) (j : Nat) : Option Aff :=
  if j = 117 then some (false, r) else if j = 118 then some (false, min r 4) else tA s r j

/-- The ghosts the stores read. -/
def tSD : List Nat := tD ++ [117, 118]

/-- `r` and `min(r, 4)` as the code computes them into R15 and RBX. -/
def rSt : Sym := .ite (.not (.cmp .ult .W64 nnS (.var 76))) rS (.lit 0)
def minSt : Sym := .ite (.cmp .ult .W64 rSt (.lit 4)) rSt (.lit 4)

/-- **Into the stores**: `r` and `min(r, 4)`. -/
def σS : List (Nat × Sym) := [(117, rSt), (118, minSt)]

/-- **Into the group's end**: lane `n`. -/
def σ287 : List (Nat × Sym) := [(76, nnS)]

/-- **A leaf no lane count `r ∈ R` reaches**, the ghosts read by `T`. -/
def DeadT (T : Nat → Nat → Option Aff) (s : Bool) (R : List Nat) (cs : List (SBool × Bool)) : Bool :=
  R.all fun r => Refutes (T r) (nzOf s) cs

/-! ## The leaves' checks -/

/-- Output row `j`'s butterflies: rows `0` and `1` are done after the schedule's ninth, rows `2`
and `3` after its tenth, `4` and `5` its eleventh, `6` and `7` its twelfth. -/
def mOut (j : Nat) : Nat := 9 + j / 2

/-- The outputs' entries. -/
def outL : List (Nat × Nat × Nat) := (List.range 8).flatMap fun j => [(mOut j, j, 0), (mOut j, j, 1)]

/-- Lane `t` of half `h` of output row `j`: its ghost. -/
def oWord (j h t : Nat) : Sym := ghS 200 (mOut j) j h t

/-- The leaf wrote output half-row `(j, h)` to the frame's buffer (region offset `40`). -/
def bufOk (j h : Nat) (Sy : SState) : Bool :=
  (List.range 4).all fun t => (List.range 8).all fun u =>
    findWrite 4 (40 + 8 * t + u) Sy.mem == some (oWord j h t, u)

/-- The leaf stored row `j`'s first half whole (region `14 + j`). -/
def wholeOk (j : Nat) (Sy : SState) : Bool :=
  (List.range 4).all fun t => (List.range 8).all fun u =>
    findWrite (14 + j) (8 * t + u) Sy.mem == some (oWord j 0 t, u)

/-- The writes of the whole stores of rows `W`. -/
def whL (W : List Nat) : List (Nat × Nat × Nat) := W.map fun j => (14 + j, 0, 32)

/-- The row stored whole before the `memcpy` of output half-row `k`: row `k / 2` with `k` odd. -/
def mcW (k : Nat) : List Nat := if k % 2 = 1 then [k / 2] else []

/-- The block's destination of output half-row `k`. -/
def dstS (k : Nat) : Sym := if k % 2 = 0 then a8 (60 + k / 2) else a84 (60 + k / 2)

/-- **The leaves of a store's walk** handled: the `memcpy` of output half-row `k'` into `cS s k'`
(its tests refuting the counts `Rn`), or the group's end `c287` with the rows `W` stored whole
(refuting `Re`); the ghosts read by `T`. -/
def stLive (T : Nat → Nat → Option Aff) (s : Bool) (A : Cut2) (k' : Nat) (σN : List (Nat × Sym))
    (len : Sym) (Rn W Re : List Nat) (lf : Leaf) : Bool :=
  (lf.stop == .call "memcpy" (cS s k').i && DeadT T s Rn lf.conds &&
    callOk2 σN [] [] A (cS s k') A.rs.length lf.S (frL ++ whL (mcW k')) [] [] &&
    (A.dirty ++ (frL ++ whL (mcW k')) ++ []).all (covered σN (exOf [] []) A (cS s k')) &&
    lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (dstS k') &&
    lf.S.reg .rsi == some (.ptr 4 40) && lf.S.reg .rdx == some len &&
    bufOk (k' / 2) (k' % 2) lf.S && (mcW k').all (fun j => wholeOk j lf.S)) ||
  (lf.stop == .at (c287 s).i && DeadT T s Re lf.conds &&
    edgeOkF 18 σ287 A (c287 s) 14 lf.S (frL ++ whL W) && (frD ++ frL).all (covered σ287 [] A (c287 s)) &&
    W.all (fun j => wholeOk j lf.S))

section
variable [Host]

/-- **The stores' facts**: the tail's, the stores' ghosts read. -/
def TailGS (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) (i c : Nat) : Prop :=
  PS S a m0 g d ∧ i < a.e ∧ c ≤ a.n ∧ a.n < c + 8 ∧ LaneG a g s i c ∧ Reads (tS s (a.n - c)) c g

/-- **After the `memcpy` of output half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows'
first halves at lane `c`), rows `0 … k / 2` stored. -/
def PStore (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailGS S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c) ∧
    a.shape.RowsP m0.dmem d.dmem i c (a.n - c) (k / 2 + 1) ∧ LanesG a.shape m0.dmem i c a.n 200 g outL

end

/-! ## The readings -/

theorem tS_dom {s : Bool} {r j : Nat} {x : Aff} (h : tS s r j = some x) : j ∈ tSD := by
  unfold tS at h
  split at h
  · subst_vars; simp [tSD]
  · split at h
    · subst_vars; simp [tSD]
    · exact List.mem_append_left _ (tA_dom h)

theorem tA_117 (s : Bool) (r : Nat) : tA s r 117 = none := by cases s <;> simp [tA, tB]
theorem tA_118 (s : Bool) (r : Nat) : tA s r 118 = none := by cases s <;> simp [tA, tB]

/-- The stores' readings give the tail's. -/
theorem reads_tA {s : Bool} {r c : Nat} {g : Nat → BitVec 64} (hv : Reads (tS s r) c g) :
    Reads (tA s r) c g := fun j x hx => by
  refine hv j x ?_
  unfold tS
  have h1 : j ≠ 117 := fun e => by subst e; rw [tA_117] at hx; cases hx
  have h2 : j ≠ 118 := fun e => by subst e; rw [tA_118] at hx; cases hx
  simp only [h1, h2, ↓reduceIte, hx]

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

theorem TailGS.toG {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailGS S a m0 s g d i c) : TailG S a m0 s g d i c :=
  ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, reads_tA ht.2.2.2.2.2⟩

/-- **The stores' facts under an edge** that sets only `r` and `min(r, 4)` (`117`, `118`), read so
from the readings `T`. -/
theorem TailGS.of_edge {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (h : OctPre S a m0) (ht : TailG S a m0 s g d i c)
    {T : Nat → Option Aff} (hv : Reads T c g) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, q.1 = 117 ∨ q.1 = 118)
    (hrd : readsOk T (tS s (a.n - c)) (nzOf s) σ tSD = true)
    (hb : OctBase S a m0 d') : TailGS S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, j < 117 → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by rcases hk q hq with h | h <;> omega).trans (congrFun hE j)
  have hnz := ht.nz h
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  subst hE
  obtain ⟨hP, hi, hc, hnc, hL, -⟩ := ht
  exact ⟨hP.of_low (fun j hj => hkeep j (by omega)) hb, hi, hc, hnc,
    hL.of_low fun j hj => hkeep j (by omega),
    reads_gOf (fun _ _ h => tS_dom h) hrd hv (nzOf_ok hnz) hc32⟩

omit [Host] in
/-- The outputs' ghosts under an edge that sets only ghosts below `200`. -/
theorem lanes_keep [Kraken.Labels] {sh : Shape} {d0 : DataMem} {i c lim : Nat} {E : Env}
    {L : List (Nat × Nat × Nat)} (hl : LanesG sh d0 i c lim 200 E.vars L) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, q.1 < 200) : LanesG sh d0 i c lim 200 (gOf σ E) L := by
  intro e he t ht hn
  show K.ofLane (UInt64.ofBitVec (gOf σ E _)) = _
  rw [gOf_not_mem fun q hq he' => by have := hk q hq; simp only [gh] at he'; omega]
  exact hl e he t ht hn

omit [Host] in
/-- The chunks' ghosts under an edge that sets only ghosts from `110`. -/
theorem ChunkG.keepS [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 110 ≤ q.1) :
    ChunkG a (gOf σ E) i c := fun r hr =>
  ((gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE _)).trans (hch r hr)

/-! ## The outputs' words -/

omit [Host] in
/-- Output row `j` after `mOut j` butterflies: the lane's output. -/
theorem out_val {d0 : DataMem} {i l j : Nat} (hj : j < 8) :
    a.shape.val d0 i l (mOut j) j = (a.shape.out d0 i l).getD j 0 := by
  rw [← Shape.val_out]
  have key : ∀ m, mOut j ≤ m → m < 12 → ∀ x, a.shape.sched[m]? = some x → x.1 ≠ j ∧ x.2.1 ≠ j := by
    intro m h1 h2 x hx
    have hc : ∀ j < 8, ∀ m < 12, mOut j ≤ m →
        (radix8Schedule[m]?.all fun x => x.1 != j && x.2.1 != j) = true := by decide
    have := hc j hj m h2 h1
    change radix8Schedule[m]? = some x at hx
    rw [hx] at this
    simpa using this
  have hlen : a.shape.sched.length = 12 := rfl
  rw [hlen]
  have : ∀ d, mOut j + d ≤ 12 → a.shape.val d0 i l (mOut j + d) j = a.shape.val d0 i l (mOut j) j := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, Shape.val_succ_other (key _ (by omega) (by omega)), ih (by omega)]
  have h := this (12 - mOut j) (by unfold mOut; omega)
  rw [show mOut j + (12 - mOut j) = 12 by unfold mOut; omega] at h
  exact h.symm

omit [Host] in
/-- **An output's word** is the lane's output. -/
theorem kOf_out [Kraken.Labels] {d0 : DataMem} {E : Env} {i c : Nat}
    (hl : LanesG a.shape d0 i c a.n 200 E.vars outL) {j h t : Nat} (hj : j < 8) (hh : h < 2)
    (ht : t < 4) (hn : c + 4 * h + t < a.n) :
    kOf (oWord j h t) E = (a.shape.out d0 i (c + 4 * h + t)).getD j 0 := by
  rw [← out_val hj]
  have hmem : ∀ j < 8, ∀ h < 2, outL.contains (mOut j, j, h) = true := by decide
  exact hl (mOut j, j, h) (List.contains_iff_mem.mp (hmem j hj h hh)) t ht hn

/-! ## The stores' cuts' regions -/

/-- A word of the block, in numbers. -/
theorem blkW (h : OctPre S a m0) {r l : Nat} (hr : r < 8 * a.e) (hl : l < a.n) :
    (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))).toNat = a.blk.toNat + 8 * (r * a.n + l) ∧
      8 * (r * a.n + l) + 8 ≤ 8 * a.be := by
  have hnw := blk_nw h
  have hw := a.shape.word_in (r := r) (l := l) hr hl
  simp only [OctArgs.shape_n, OctArgs.shape_be] at hw
  exact ⟨toNat_add_ofNat _ _ (by omega), hw⟩

/-- Row `j`'s chunk at lane `c`, in numbers. -/
theorem chunkW (h : OctPre S a m0) {i c j : Nat} (hi : i < a.e) (hj : j < 8) (hc : c < a.n) :
    (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat = a.blk.toNat + 8 * ((j * a.e + i) * a.n + c) := by
  rw [Shape.row_chunk]
  exact (blkW h (Shape.slab_row_lt hj hi) hc).1

/-- **A store's cut's regions**: `R14`'s, with `big` the rows' first halves at lane `c`; the frames
scratch, the dirty bytes the frames' or the block's. -/
theorem st_regs (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {big : Bool}
    (hArs : A.rs = rs14 ++ (if big then tlX false else [])) (hAd : A.dirty = if big then halfD else frD)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g) {i c : Nat} (hi : i < a.e)
    (hbig : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c) :
    let E := A.envAt k g st.data
    E.regions[4]? = some (fBase 1384 m0, 1384) ∧ (∀ x, InLim E frL x → scratch m0 S x) ∧
    (∀ x, InLim E frD x → scratch m0 S x) ∧
    (∀ j < 8, big = true → E.regions[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → (R14 a m0)[r]? = some (b, n) ∨
      (big = true ∧ ∃ j < 8, b = a.shape.row j i + BitVec.ofNat 64 (8 * c) ∧ n = 32)) ∧
    (∀ x, InLim E A.dirty x → InLim E frD x ∨ InRange a.blk (8 * a.be) x) := by
  intro E
  have hR := rsX_R (B := A.toCut) hArs hA.fixed.base_eq ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  have hRE : E.regions = R14 a m0 ++ (if big then tlX false else []).map fun p => (g p.1, p.2) := hR
  have h14 : (R14 a m0).length = 14 := by simp [R14, R10]
  have hlo : ∀ r < 14, E.regions[r]? = (R14 a m0)[r]? := fun r hr => by
    rw [hRE, List.getElem?_append_left (by omega)]
  have hhi : ∀ j, E.regions[14 + j]? = ((if big then tlX false else [])[j]?).map fun p => (g p.1, p.2) :=
    regions_hi (B := A.toCut) hArs (m := 14) rfl g
  have hch : ∀ j < 8, big = true → E.regions[14 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj hb => by
    subst hb
    rw [hhi, ← (hbig rfl).2 j hj]
    simp only [↓reduceIte, tlX_blk false j hj, Option.map_some]
  have hR4 : E.regions[4]? = some (fBase 1384 m0, 1384) := by rw [hlo 4 (by decide)]; rfl
  have hfr := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hfD := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frD) (by decide)
  refine ⟨hR4, hfr, hfD, hch, fun r b n hb => ?_, fun x hx => ?_⟩
  · by_cases hr : r < 14
    · exact .inl (by rw [← hlo r hr]; exact hb)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr)
      cases big with
      | false => rw [hhi] at hb; simp at hb
      | true =>
        have hj : j < 8 := by
          by_contra hj
          rw [hhi, List.getElem?_eq_none (by simp [tlX, blkH]; omega)] at hb
          cases hb
        rw [hch j hj rfl] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inr ⟨rfl, j, hj, rfl, rfl⟩
  · cases big with
    | false => rw [hAd] at hx; exact .inl hx
    | true =>
      simp only [hAd, ↓reduceIte] at hx
      rw [halfD, inLim_append] at hx
      refine hx.imp id fun ⟨q, hq, b, n, hb, h1, h2⟩ => ?_
      have hc4 := (hbig rfl).1
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      rw [hch j hj rfl] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hcw := chunkW h hi hj (show c < a.n by omega)
      have hin := a.shape.chunk_in (w := 4) hi (j := j) (by simpa using hj) (c := c) hc4 (by decide)
      simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
      dsimp only at h1 h2
      rw [inRange_iff (blk_nw h)]
      omega

/-! ## The block after a store's leaf -/

/-- **A word the leaf does not store**: as at the cut. -/
theorem blk_keep (h : OctPre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {W : List Nat}
    (hw : writesWithin Sy (frL ++ whL W) = true) (hfr : ∀ x, InLim E frL x → scratch m0 S x)
    {i c : Nat} (hi : i < a.e) (hc4 : W ≠ [] → c + 4 ≤ a.n)
    (hreg : ∀ j ∈ W, j < 8 ∧ E.regions[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    {r l jj : Nat} (hr : r < a.e) (hl : l < a.n) (hjj : jj < 8)
    (hn : ¬(r = i ∧ jj ∈ W ∧ c ≤ l ∧ l < c + 4)) :
    a.shape.blkAt d'.dmem (jj * a.e + r) l = a.shape.blkAt E.mem0 (jj * a.e + r) l := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  obtain ⟨e1, hw8⟩ := blkW h (Shape.slab_row_lt (k := 8) hjj hr) hl
  unfold Shape.blkAt kAt
  simp only [OctArgs.shape_blk, OctArgs.shape_n]
  congr 2
  refine wordOf_congr fun x hx => hm.sameOutside_within hwf hw _ fun hin => ?_
  have e2 : (a.blk + BitVec.ofNat 64 (8 * ((jj * a.e + r) * a.n + l)) + BitVec.ofNat 64 x).toNat =
      a.blk.toNat + 8 * ((jj * a.e + r) * a.n + l) + x := by
    rw [toNat_add_ofNat _ x (by rw [e1]; have := blk_nw h; omega), e1]
  rcases inLim_append.mp hin with hf | ⟨q, hq, b, n, hb, h1, h2⟩
  · have := hfr _ hf
    rw [scratch_iff hS0, e2] at this
    have := blk_nw h
    omega
  · simp only [whL, List.mem_map] at hq
    obtain ⟨j2, hj2, rfl⟩ := hq
    obtain ⟨hj24, hreg2⟩ := hreg j2 hj2
    rw [hreg2] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hc : c + 4 ≤ a.n := hc4 (List.ne_nil_of_mem hj2)
    rw [chunkW h hi hj24 (by omega), e2] at h1 h2
    dsimp only at h1 h2
    have hap := Lone.word_apart (r := jj * a.e + r) (q := j2 * a.e + i) (c := c) (m := 4) hl hc
      fun ⟨e, h3, h4⟩ => by
        have hri := Shape.slab_eq hr hi e
        subst hri
        obtain rfl : jj = j2 := Nat.eq_of_mul_eq_mul_right (show 0 < a.e by omega) (by omega)
        exact hn ⟨rfl, hj2, h3, h4⟩
    omega

/-- **A word the leaf stores whole**: lane `c + t` of row `j`, the output's. -/
theorem blk_whole {E : Env} {Sy : SState} {d' : MachineData} (hm : Match E Sy d')
    {i c j : Nat} (hj : j < 8)
    (hreg : E.regions[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    (hwh : wholeOk j Sy = true) (hl : LanesG a.shape m0.dmem i c a.n 200 E.vars outL) {t : Nat}
    (ht : t < 4) (hn : c + t < a.n) :
    a.shape.blkAt d'.dmem (j * a.e + i) (c + t) = (a.shape.out m0.dmem i (c + t)).getD j 0 := by
  have hw : ∀ u < 8, findWrite (14 + j) (8 * t + u) Sy.mem = some (oWord j 0 t, u) := fun u hu => by
    have := List.all_eq_true.mp (List.all_eq_true.mp hwh t (List.mem_range.mpr ht)) u
      (List.mem_range.mpr hu)
    exact beq_iff_eq.mp this
  have hwd := word_write hm hreg (o := 8 * t) (by omega) hw
  have ha : a.shape.blk + BitVec.ofNat 64 (8 * ((j * a.e + i) * a.shape.n + (c + t))) =
      a.shape.row j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 (8 * t) := by
    rw [Shape.row_chunk, addr_add, OctArgs.shape_q, ← Nat.mul_add, Nat.add_assoc]
  have hk := kOf_out hl hj (h := 0) (by decide) ht (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at hk
  unfold Shape.blkAt
  rw [ha, kAt_of_word hwd, ← hk]
  rfl

/-- **The block after a `memcpy` of `L` bytes** from the buffer to the block at `o`: a word outside
the destination as before, a word inside it the buffer's. -/
theorem blk_mc (h : OctPre S a m0) {d1 d2 : DataMem} {fb : BitVec 64} {o L : Nat}
    (hblk : ∀ x < 8 * a.be, d2.get? (a.blk + BitVec.ofNat 64 x) =
      if o ≤ x ∧ x < o + L then d1.get? (fb + BitVec.ofNat 64 (40 + (x - o)))
      else d1.get? (a.blk + BitVec.ofNat 64 x)) {r l : Nat} (hr : r < 8 * a.e) (hl : l < a.n) :
    (8 * (r * a.n + l) + 8 ≤ o ∨ o + L ≤ 8 * (r * a.n + l) →
      a.shape.blkAt d2 r l = a.shape.blkAt d1 r l) ∧
    (o ≤ 8 * (r * a.n + l) → 8 * (r * a.n + l) + 8 ≤ o + L →
      a.shape.blkAt d2 r l = kAt d1 (fb + BitVec.ofNat 64 (40 + (8 * (r * a.n + l) - o)))) := by
  have hw8 := (blkW h hr hl).2
  unfold Shape.blkAt kAt
  simp only [OctArgs.shape_blk, OctArgs.shape_n]
  refine ⟨fun hout => ?_, fun h1 h2 => ?_⟩
  · congr 2
    refine wordOf_congr fun u hu => ?_
    rw [addr_add, hblk _ (by omega)]
    split
    · rename_i hc
      exact absurd hc (by omega)
    · rfl
  · congr 2
    refine wordOf_congr2 fun u hu => ?_
    rw [addr_add, hblk _ (by omega)]
    split
    · rw [addr_add, show 40 + (8 * (r * a.n + l) + u - o) = 40 + (8 * (r * a.n + l) - o) + u by omega]
    · rename_i hc
      exact absurd ⟨by omega, by omega⟩ hc

/-- **A word of the buffer the leaf wrote**: lane `t` of output half-row `(j, h)`. -/
theorem buf_out {E : Env} {Sy : SState} {d' : MachineData} (hm : Match E Sy d')
    (hR4 : E.regions[4]? = some (fBase 1384 m0, 1384)) {j h : Nat} (hbuf : bufOk j h Sy = true)
    {t : Nat} (ht : t < 4) :
    kAt d'.dmem (fBase 1384 m0 + BitVec.ofNat 64 (40 + 8 * t)) = kOf (oWord j h t) E := by
  have hw : ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (oWord j h t, u) := fun u hu => by
    have := List.all_eq_true.mp (List.all_eq_true.mp hbuf t (List.mem_range.mpr ht)) u
      (List.mem_range.mpr hu)
    exact beq_iff_eq.mp this
  exact kAt_of_word (word_write hm hR4 (o := 40 + 8 * t) (by omega) hw)

/-- **A group's end**: every row stored, from rows `0 … J - 1` and the rows `W` the leaf stores
whole. -/
theorem rows_end (h : OctPre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {W : List Nat}
    (hw : writesWithin Sy (frL ++ whL W) = true) (hfr : ∀ x, InLim E frL x → scratch m0 S x)
    {i c J : Nat} (hi : i < a.e) (hcn : c < a.n) (hJ : J ≤ 8) (hc4 : W ≠ [] → c + 4 ≤ a.n)
    (hn4 : J < 8 → a.n ≤ c + 4)
    (hreg : ∀ j ∈ W, j < 8 ∧ E.regions[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    (hWJ : ∀ j, J ≤ j → j < 8 → j ∈ W) (hWJ' : ∀ j ∈ W, J ≤ j)
    (hwh : W.all (fun j => wholeOk j Sy) = true) (hl : LanesG a.shape m0.dmem i c a.n 200 E.vars outL)
    (hrows : a.shape.RowsP m0.dmem E.mem0 i c (a.n - c) J) :
    a.shape.Rows m0.dmem d'.dmem i a.n := by
  have hrows' : a.shape.RowsP m0.dmem d'.dmem i c (a.n - c) 8 :=
    hrows.stepTo hJ (fun j h1 h2 l hcl hlc hln => by
      have hjW := hWJ j h1 h2
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hcl
      have hln' : c + t < a.n := hln
      exact blk_whole hm (by omega) (hreg j hjW).2 (List.all_eq_true.mp hwh j hjW) hl
        (show t < 4 by have := hn4 (by omega); omega) hln')
      fun r hr l hl j hj hn => blk_keep h hwf hm hw hfr hi hc4 hreg hr hl hj
        fun ⟨e, hjW, h1, h2⟩ => hn ⟨e, hWJ' j hjW, hj, h1, by have : l < a.n := hl; omega⟩
  have := hrows'.toRows le_rfl
  rwa [show c + (a.n - c) = a.n by omega] at this

/-! ## A store's leaves -/

omit [Host] in
/-- **A store's destination**: row `k / 2`'s chunk at lane `c + 4 (k % 2)`. -/
theorem dstS_eval [Kraken.Labels] {E : Env} {s : Bool} {i c k' : Nat} (hL : LaneG a E.vars s i c)
    (hk : k' < 16) :
    (dstS k').eval E = a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2)))) := by
  obtain ⟨-, hrow, h76, -⟩ := hL
  have hrow' : E.vars (60 + k' / 2) = a.shape.row (k' / 2) i := hrow _ (by omega)
  have he : a.shape.row (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))) =
      a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2)))) := Shape.row_chunk _ _ _
  unfold dstS
  rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
  · rw [h0] at he ⊢
    simp only [↓reduceIte]
    rw [a8_eval (c := c) hrow' h76, ← he]
    rfl
  · rw [h1] at he ⊢
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [a84_eval (c := c) hrow' h76, ← he]

/-- **A store's leaf calls `memcpy`** for output half-row `k'` (row `k' / 2`, half `k' % 2`), from
the frame's buffer to the block, row `k' / 2`'s first half stored whole before with `k'` odd: rows
`0 … k' / 2` stored, on to `cS s k'`. -/
theorem to_cS {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S) (h : OctPre S a m0)
    (hS : 1600 ≤ S) {A : Cut2} {big : Bool} (hArs : A.rs = rs14 ++ (if big then tlX false else []))
    (hAd : A.dirty = if big then halfD else frD) {P : (Nat → BitVec 64) → MachineData → Prop}
    {s : Bool} {k' : Nat} (hk16 : k' < 16) (hbk : big = true ↔ k' % 2 = 1) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {i c : Nat}
    (ht : TailG S a m0 s g st.data i c) {T : Nat → Option Aff} (hv : Reads T c g) (hcn : c < a.n)
    (hbig : big = true → c + 4 < a.n ∧ ChunkG a g i c) (hsmall : big = false → a.n < c + 4)
    (hrows : a.shape.RowsP m0.dmem st.data.dmem i c (a.n - c) (k' / 2))
    (hl : LanesG a.shape m0.dmem i c a.n 200 g outL) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" (cS s k').i)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A (cS s k') A.rs.length Sy (frL ++ whL (mcW k')) [] [] = true)
    (hcov : (A.dirty ++ (frL ++ whL (mcW k')) ++ []).all (covered σ (exOf [] []) A (cS s k')) = true)
    (hkσ : ∀ q ∈ σ, q.1 = 117 ∨ q.1 = 118)
    (hrd : readsOk T (tS s (a.n - c)) (nzOf s) σ tSD = true) {len : Sym}
    (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (dstS k'))
    (hrsi : Sy.reg .rsi = some (.ptr 4 40)) (hrdx : Sy.reg .rdx = some len)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hbuf : bufOk (k' / 2) (k' % 2) Sy = true) (hwh : (mcW k').all (fun j => wholeOk j Sy) = true) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cS s k')
      (PStore S a m0 s k') g' st' ∧ g' 57 = g 57) st1 := by
  let E := A.envAt k g st.data
  obtain ⟨⟨⟨⟨⟨⟨hb, hG⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ht.1
  have hi := ht.2.1
  have hL := ht.2.2.2.2.1
  have hbig' : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c := fun hb =>
    ⟨by have := (hbig hb).1; omega, (hbig hb).2⟩
  obtain ⟨hR4, hfr, -, hch, hcls, -⟩ := st_regs h hS hArs hAd hA hG hi hbig'
  have hnwb := blk_nw h
  have hj8 : k' / 2 < 8 := by omega
  -- the destination: lanes `l0 … n - 1` of row `k' / 2`
  have hl0 : c + 4 * (k' % 2) < a.n := by
    rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · rw [h0]; omega
    · have := (hbig (hbk.mpr h1)).1; rw [h1]; omega
  have hw4 : a.n - (c + 4 * (k' % 2)) ≤ 4 := by
    rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · have := hsmall (by cases big <;> simp_all); rw [h0]; omega
    · have := ht.2.2.2.1; rw [h1]; omega
  have hr : k' / 2 * a.e + i < 8 * a.e := Shape.slab_row_lt (k := 8) hj8 hi
  obtain ⟨-, hlast⟩ := blkW h hr (l := a.n - 1) (by omega)
  have hoL : 8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2))) + 8 * (a.n - (c + 4 * (k' % 2))) ≤
      8 * a.be := by omega
  have hmcW : ∀ j ∈ mcW k', j = k' / 2 ∧ big = true := fun j hj => by
    unfold mcW at hj
    split at hj
    · rename_i h1
      exact ⟨List.mem_singleton.mp hj, hbk.mpr h1⟩
    · cases hj
  have hreg : ∀ j ∈ mcW k', j < 8 ∧ E.regions[14 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj => by
    obtain ⟨rfl, hbt⟩ := hmcW j hj
    exact ⟨hj8, hch _ hj8 hbt⟩
  have hlim : ∀ x, InLim E (frL ++ whL (mcW k')) x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => by
      rcases inLim_append.mp hx with hx | ⟨q, hq, b, n, hb, h1, h2⟩
      · exact .inr (hfr x hx)
      · simp only [whL, List.mem_map] at hq
        obtain ⟨j2, hj2, rfl⟩ := hq
        obtain ⟨hj24, hreg2⟩ := hreg j2 hj2
        rw [hreg2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hc4 := (hbig (hmcW j2 hj2).2).1
        have hcw := chunkW h hi hj24 hcn
        have hin := a.shape.chunk_in (w := 4) hi (j := j2) (by simpa using hj24) (c := c) (by simp; omega) (by decide)
        simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
        dsimp only at h1 h2
        exact .inl ((inRange_iff hnwb).mpr ⟨by omega, by omega⟩)
  have hlow : ∀ d2 : MachineData, ∀ j < 117, gC σ [] [] E d2 j = g j := fun d2 j hj =>
    show gOf σ E j = g j from gOf_not_mem fun q hq he => by rcases hkσ q hq with h' | h' <;> omega
  refine (memcpy_to_blk hmc (by omega) h hS (bo := 40) (by decide) hA hb hR4
    (o := 8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2)))) (L := 8 * (a.n - (c + 4 * (k' % 2))))
    (fun r b n hrb u hu => ?_) hm hpc rfl hok hlim
    (fun d2 x hx => covered_all (gC_gok _ _ _ _ _) hcov hx) (fun d2 hb2 hk2 => ?_) hrsp hrdi hrsi hrdx
    (by omega) (by omega) hoL (dstS_eval hL hk16) hlen
    (Q := fun g' d => PStore S a m0 s k' g' d ∧ g' 57 = g 57) fun d2 hb2 hblk2 => ?_).mono
    fun _ hs => Lone.At2.split hs
  -- no region of the cut is outer memory or the destination
  · rcases hcls r b n hrb with hr14 | ⟨hbt, j2, hj2, rfl, rfl⟩
    · have hno := R_outB h hS R14_ok hr14 hu
      exact ⟨fun ho => hno (.inl ho), fun hx => hno (.inr (inRange_dst h (by omega) hoL hx))⟩
    · have hc4 := (hbig hbt).1
      have h1 : k' % 2 = 1 := hbk.mp hbt
      refine ⟨blk_not_out h hS (chunk_blk h hi (j := j2) (w := 4) (by simpa using hj2) (by simp; omega)
        (by decide) hu),
        fun hx => ?_⟩
      have hcw := chunkW h hi hj2 hcn
      have hin := a.shape.chunk_in (w := 4) hi (j := j2) (by simpa using hj2) (c := c) (by simp; omega)
        (by decide)
      simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
      have hx1 : (a.shape.row j2 i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u).toNat =
          a.blk.toNat + 8 * ((j2 * a.e + i) * a.n + c) + u := by
        rw [toNat_add_ofNat _ _ (by rw [hcw]; omega), hcw]
      have hd0 : (a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2))))).toNat =
          a.blk.toNat + 8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2))) :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [hd0]; omega), hd0, hx1] at hx
      have hap := Lone.word_apart (n := a.n) (r := j2 * a.e + i) (l := c + u / 8) (q := k' / 2 * a.e + i)
        (c := c + 4) (m := a.n - (c + 4)) (by omega) (by omega) (by omega)
      rw [h1] at hx
      omega
  -- the next cut's new regions, aliases and bounds
  · rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · have hbf : big = false := by cases big <;> simp_all
      subst hbf
      have hAl : A.rs.length = 14 := by rw [hArs]; rfl
      rw [hAl]
      exact b14_facts h hS hA (by simp [cS, h0]) (by simp [cS, h0]) rfl
        (fun j hj => hlow d2 j (by omega)) hG hb2
    · have hbt : big = true := hbk.mpr h1
      subst hbt
      have hBrs : (cS s k').rs = rs14 ++ tlX false := by simp [cS, h1]
      have hR2 := rsX_R (B := (cS s k').toCut) hBrs ((hlow d2 17 (by omega)).trans hA.fixed.base_eq)
        ((hlow d2 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1))
        (G11_of hG fun j hj => hlow d2 j (by omega))
      refine ⟨fresh2_none (by rw [hBrs, hArs]; decide), fun q hq => ?_,
        bnds_ok h hS ((base_of hR2 4).trans rfl) ((base_of hR2 3).trans rfl)⟩
      have hal : (cS s k').aliases = cellAl ++ tlAl false := by simp [cS, h1]
      rw [hal] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact cellAl_ok h hR2 hb2.2 q hq
      · exact al_half (s := false) (s' := s) hBrs (hL.of_low fun j hj => hlow d2 j (by omega))
          (ChunkG.keepS rfl (hbig rfl).2 fun q hq => by rcases hkσ q hq with h' | h' <;> omega)
          (fun h => absurd h (by decide)) q hq
  -- the next cut's facts: row `k' / 2` stored
  · have hw : writesWithin Sy (frL ++ whL (mcW k')) = true := writes_of_callOk2 hok
    have hrows2 : a.shape.RowsP m0.dmem d2.dmem i c (a.n - c) (k' / 2 + 1) := by
      refine hrows.stepTo (Nat.le_succ _) (fun j h1 h2 l hcl hlc hln => ?_)
        fun r hr' l hl' jj hjj hn => ?_
      · obtain rfl : j = k' / 2 := by omega
        change a.shape.blkAt d2.dmem (k' / 2 * a.e + i) l = _
        have hln' : l < a.n := hln
        obtain ⟨hout, hin⟩ := blk_mc h (d1 := st1.data.dmem) hblk2 hr hln'
        by_cases hlo : c + 4 * (k' % 2) ≤ l
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlo
          rw [hin (by omega) (by omega), show 40 + (8 * ((k' / 2 * a.e + i) * a.n +
              (c + 4 * (k' % 2) + t)) - 8 * ((k' / 2 * a.e + i) * a.n + (c + 4 * (k' % 2)))) =
              40 + 8 * t by omega, buf_out hm hR4 hbuf (by omega)]
          exact kOf_out hl hj8 (Nat.mod_lt _ (by decide)) (by omega) (by omega)
        · have h1 : k' % 2 = 1 := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hcl
          rw [hout (.inl (by omega))]
          have hmem : k' / 2 ∈ mcW k' := by simp [mcW, h1]
          exact blk_whole hm hj8 (hreg _ hmem).2 (List.all_eq_true.mp hwh _ hmem) hl (by omega) hln
      · change a.shape.blkAt d2.dmem (jj * a.e + r) l = a.shape.blkAt st.data.dmem (jj * a.e + r) l
        have hl'' : l < a.n := hl'
        have hjj8 : jj < 8 := hjj
        have hout := (blk_mc h (d1 := st1.data.dmem) hblk2 (Shape.slab_row_lt (k := 8) hjj8 hr') hl'').1
        have hap := Lone.word_apart (r := jj * a.e + r) (l := l) (q := k' / 2 * a.e + i)
          (c := c + 4 * (k' % 2)) (m := a.n - (c + 4 * (k' % 2))) hl'' (by omega) fun ⟨e, h1, h2⟩ => by
            have hri := Shape.slab_eq hr' hi e
            subst hri
            obtain rfl : jj = k' / 2 := Nat.eq_of_mul_eq_mul_right (show 0 < a.e by omega) (by omega)
            exact hn ⟨rfl, le_rfl, by omega, by omega, by omega⟩
        rw [hout (by omega)]
        refine blk_keep h hA.wf hm hw hfr hi (fun hW => ?_) hreg hr' hl'' hjj8 fun ⟨e, hjW, h1, h2⟩ => ?_
        · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hW
          exact Nat.le_of_lt (hbig (hmcW j hj).2).1
        · obtain ⟨rfl, hbt⟩ := hmcW jj hjW
          exact hn ⟨e, le_rfl, by omega, h1, by have := (hbig hbt).1; omega⟩
    refine ⟨⟨i, c, TailGS.of_edge rfl h ht hv hkσ hrd hb2, fun h0 => ⟨hcn, hsmall (by cases big <;> simp_all)⟩,
      fun h1 => ⟨(hbig (hbk.mpr h1)).1, ChunkG.keepS rfl (hbig (hbk.mpr h1)).2
        fun q hq => by rcases hkσ q hq with h' | h' <;> omega⟩, hrows2,
      lanes_keep hl fun q hq => by rcases hkσ q hq with h' | h' <;> omega⟩, hlow d2 57 (by omega)⟩

/-- **A group's end from the stores**: lane `n`, every row stored. -/
theorem to_287 (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s : Bool}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {i c : Nat} (ht : TailG S a m0 s g st.data i c)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c287 s).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ287 A (c287 s) 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim ((c287 s).envAt k (gOf σ287 (A.envAt k g st.data)) st'.data) (c287 s).dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g' st' ∧ g' 57 = g 57 := by
  obtain ⟨hP, hi, -, -, hL, -⟩ := ht
  obtain ⟨⟨⟨⟨⟨⟨hb, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, -⟩ := id hP
  let E := A.envAt k g st.data
  have hlow : ∀ j, j ≠ 76 → gOf σ287 E j = g j := fun j hj =>
    gOf_not_mem fun q hq he => by
      rcases List.mem_singleton.mp hq with rfl
      exact hj he.symm
  have hL' : LaneG a (gOf σ287 E) s i a.n := by
    obtain ⟨h57, hrow, -, hsrc⟩ := hL
    refine ⟨(hlow 57 (by omega)).trans h57, fun j hj => (hlow _ (by omega)).trans (hrow j hj),
      (by show (sv σ287 76).eval E = _; rw [show sv σ287 76 = nnS from rfl]; exact h47), ?_⟩
    revert hsrc
    cases a.src with
    | none =>
      rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hlow 59 (by omega)).trans h2, (hlow 93 (by omega)).trans h3⟩
    | some q =>
      rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, (hlow 59 (by omega)).trans h2, (hlow 93 (by omega)).trans h3, fun j hj =>
        ⟨(hlow _ (by omega)).trans (h4 j hj).1, (hlow _ (by omega)).trans (h4 j hj).2⟩⟩
  exact Lone.At2.split (to_lp h hS hA hb hG hm hpc hok hlim hcov (X := []) (Y := [])
    (by simp [c287, lnCut]) rfl (by simp [c287, lnCut]) (fun j hj => hlow j (by omega))
    (Q := fun g' d => P287 S a m0 s g' d ∧ g' 57 = g 57)
    fun hb' _ => ⟨fresh2_none (by rw [show (c287 s).rs = rs14 from rfl]; decide), (fun _ h => nomatch h),
      ⟨hP.of_low (fun j hj => hlow j (by omega)) hb', i, hi, hL', hrows.next⟩, hlow 57 (by omega)⟩)

/-- What a store's step reaches. -/
def AfterS (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k' : Nat) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  (k' < 16 ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cS s k') (PStore S a m0 s k') g' st ∧ g' 57 = g 57) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g' st ∧ g' 57 = g 57)

/-- **A store's walk**: its leaves refuted for the counts `R`, or `stLive`'s: the `memcpy` of output
half-row `k'` (the counts past `Rn`, `hN`'s facts), or the group's end with the rows `W` stored whole
(the counts past `Re`, `hE`'s); the ghosts read by `T`. -/
theorem st_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {A : Cut2} {big : Bool}
    (hArs : A.rs = rs14 ++ (if big then tlX false else [])) (hAd : A.dirty = if big then halfD else frD)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs A.i A.S = some lv) {T : Nat → Nat → Option Aff} {R : List Nat} {k' : Nat}
    {σN : List (Nat × Sym)} {len : Sym} {Rn W Re : List Nat}
    (hchk : lv.all (fun lf => retB A lf.stop &&
      (DeadT T s R lf.conds || stLive T s A k' σN len Rn W Re lf)) = true)
    {i c J : Nat} (ht : TailG S a m0 s g st.data i c) (hv : Reads (T (a.n - c)) c g) (hcn : c < a.n)
    (hbig : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c) (hsmall : big = false → a.n < c + 4)
    (hrows : a.shape.RowsP m0.dmem st.data.dmem i c (a.n - c) J)
    (hl : LanesG a.shape m0.dmem i c a.n 200 g outL) (hr : a.n - c ∈ R)
    (hN : a.n - c ∉ Rn → k' < 16 ∧ k' / 2 = J ∧ (big = true ↔ k' % 2 = 1) ∧
      (big = true → c + 4 < a.n) ∧ (∀ q ∈ σN, q.1 = 117 ∨ q.1 = 118) ∧
      readsOk (T (a.n - c)) (tS s (a.n - c)) (nzOf s) σN tSD = true ∧
      len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hE : a.n - c ∉ Re → J ≤ 8 ∧ (J < 8 → a.n ≤ c + 4) ∧ (∀ j, J ≤ j → j < 8 → j ∈ W) ∧
      (∀ j ∈ W, J ≤ j ∧ j < 8) ∧ (W ≠ [] → big = true)) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  have hnz := ht.nz h
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  obtain ⟨⟨⟨⟨⟨⟨hb, hG⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ht.1
  have hi := ht.2.1
  obtain ⟨hR4, hfr, hfD, hch, -, hd⟩ := st_regs h hS hArs hAd hA hG hi hbig
  let E := A.envAt k g st.data
  -- a group's end: every row stored
  have hend : a.n - c ∉ Re → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (frL ++ whL W) = true → W.all (fun j => wholeOk j Sy) = true →
      (∀ x, InLim E (frL ++ whL W) x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x) ∧
      (∀ x, InLim E (A.dirty ++ (frL ++ whL W)) x → InLim E (frD ++ frL) x ∨ InRange a.blk (8 * a.be) x) ∧
      a.shape.Rows m0.dmem st'.data.dmem i a.n := fun hre {Sy st'} hm hwr hwh => by
    obtain ⟨hJ8, hn4, hWJ, hWJ', hWb⟩ := hE hre
    have hc4 : W ≠ [] → c + 4 ≤ a.n := fun hW => (hbig (hWb hW)).1
    have hreg : ∀ j ∈ W, j < 8 ∧ E.regions[14 + j]? =
        some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj =>
      ⟨(hWJ' j hj).2, hch j (hWJ' j hj).2 (hWb (List.ne_nil_of_mem hj))⟩
    have hwb : ∀ x, InLim E (whL W) x → InRange a.blk (8 * a.be) x := fun x ⟨q, hq, b, n, hb, h1, h2⟩ => by
      simp only [whL, List.mem_map] at hq
      obtain ⟨j2, hj2, rfl⟩ := hq
      obtain ⟨hj24, hreg2⟩ := hreg j2 hj2
      rw [hreg2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hc4' := hc4 (List.ne_nil_of_mem hj2)
      have hcw := chunkW h hi hj24 hcn
      have hin := a.shape.chunk_in (w := 4) hi (j := j2) (by simpa using hj24) (c := c) (by simp; omega)
        (by decide)
      simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
      dsimp only at h1 h2
      exact (inRange_iff (blk_nw h)).mpr ⟨by omega, by omega⟩
    refine ⟨fun x hx => (inLim_append.mp hx).elim (fun hx => .inr (hfr x hx)) fun hx => .inl (hwb x hx),
      fun x hx => ?_, rows_end h hA.wf hm hwr hfr hi hcn hJ8 hc4 hn4 hreg hWJ (fun j hj => (hWJ' j hj).1)
        hwh hl hrows⟩
    rcases inLim_append.mp hx with hx | hx
    · rcases hd x hx with hx | hx
      · exact .inl (inLim_append.mpr (.inl hx))
      · exact .inr hx
    · rcases inLim_append.mp hx with hx | hx
      · exact .inl (inLim_append.mpr (.inr hx))
      · exact .inr (hwb x hx)
  refine At2.walkT hp hA hw (dead := fun lf => DeadT T s R lf.conds) hchk
    (fun lf _ hdd => unreached (A := T) hdd hr hv (nzOf_ok hnz) hc32) fun lf _ hlv st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, DeadT T s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := T) hdd hr' hv (nzOf_ok hnz) hc32 hcs
  unfold stLive at hlv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hlv
  rcases hlv with ⟨hst, hdn, hok, hcov, hrsp, hrdi, hrsi, hrdx, hbuf, hwh⟩ |
    ⟨hst, hde, hok, hcov, hwh⟩
  · rw [hst] at hpc
    obtain ⟨hk16, rfl, hbk, hbig4, hkσ, hrd, hlen⟩ := hN (hnot hdn)
    exact (to_cS hmc hSm h hS hArs hAd hk16 hbk hA ht hv hcn (fun hb => ⟨hbig4 hb, (hbig hb).2⟩) hsmall
      hrows hl hm hpc hok hcov hkσ hrd hrsp hrdi hrsi hrdx hlen hbuf hwh).mono fun _ h => .inl ⟨hk16, h⟩
  · rw [hst] at hpc
    obtain ⟨hlim, hcv, hrows'⟩ := hend (hnot hde) hm (writes_of_edgeOkF hok) hwh
    exact .done _ (.inr (to_287 h hS hA ht hm hpc hok hlim
      (fun x hx => (hcv x hx).imp (covered_all (ex := []) (fun _ _ => rfl) hcov) id) hrows'))


/-! ## The stores' cuts' steps -/

/-- `memcpy`'s length with `r < 4` for row `0`, `8 min(r, 4)` as the code computes `min(r, 4)`. -/
def len0 : Sym := .bin .mul .W64 minSt (.lit 8)

/-- For rows `1` to `6`. -/
def len2 : Sym := .bin .mul .W64 (.var 118) (.lit 8)

/-- For row `7`, a shift. -/
def len4 : Sym := .bin .shl .W64 (.var 118) (.lit 3)

omit [Host] in
/-- **The stores' readings**: `σS` from the tail's, and the empty edge keeps them. -/
theorem rd_st (s : Bool) : (List.range 8).all (fun r => readsOk (tA s r) (tS s r) (nzOf s) σS tSD &&
    readsOk (tS s r) (tS s r) (nzOf s) [] tSD) = true := by
  cases s <;> decide

omit [Host] in
/-- **`memcpy`'s length with `r < 4`**, `8 r`, as the stores of rows `0` to `6` compute it. -/
theorem len_st (s : Bool) : [1, 2, 3].all (fun r => affS (tA s r) (nzOf s) len0 == some (false, 8 * r) &&
    affS (tS s r) (nzOf s) len2 == some (false, 8 * r)) = true := by
  cases s <;> decide

omit [Host] in
theorem σS_keys : ∀ q ∈ σS, q.1 = 117 ∨ q.1 = 118 := by decide

omit [Host] in
/-- The outputs are among the entries at `c2454`. -/
theorem outL_sub : ∀ e ∈ outL, e ∈ laneL y2454 f2454 := by
  have : outL.all (fun e => (laneL y2454 f2454).contains e) = true := by decide
  intro e he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp this e he)

omit [Host] in
theorem rd_of {s : Bool} {r : Nat} (hr : r < 8) :
    readsOk (tA s r) (tS s r) (nzOf s) σS tSD = true ∧ readsOk (tS s r) (tS s r) (nzOf s) [] tSD = true := by
  have := List.all_eq_true.mp (rd_st s) r (List.mem_range.mpr hr)
  simpa only [Bool.and_eq_true] using this

/-- **`memcpy`'s length with `r < 4`** for row `0`. -/
theorem len0_eval (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) (hcn : c < a.n) (hnc : a.n < c + 4) :
    len0.eval E = BitVec.ofNat 64 (8 * (a.n - c)) := by
  have := List.all_eq_true.mp (len_st s) (a.n - c) (by simp; omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  subst hE
  rw [aff_eval ht.reads (nzOf_ok (ht.nz h)) (tail_c32 h ht.2.1 ht.2.2.1) this.1]
  simp [Aff.val]

/-- **`memcpy`'s length with `r < 4`** for rows `1` to `6`. -/
theorem len2_eval (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailGS S a m0 s g d i c) {E : Env} (hE : E.vars = g) (hcn : c < a.n) (hnc : a.n < c + 4) :
    len2.eval E = BitVec.ofNat 64 (8 * (a.n - c)) := by
  have := List.all_eq_true.mp (len_st s) (a.n - c) (by simp; omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  subst hE
  rw [aff_eval ht.2.2.2.2.2 (nzOf_ok (ht.toG.nz h)) (tail_c32 h ht.2.1 ht.2.2.1) this.2]
  simp [Aff.val]

/-- **`memcpy`'s length with `r < 4`** for row `7`, a shift. -/
theorem len4_eval {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailGS S a m0 s g d i c) {E : Env} (hE : E.vars = g) (hnc : a.n < c + 4) :
    len4.eval E = BitVec.ofNat 64 (8 * (a.n - c)) := by
  have h118 := (ht.2.2.2.2.2 118 _ rfl).2
  simp only [Aff.val, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h118
  show BinOp.apply .shl .W64 (E.vars 118) (BitVec.ofNat 64 3) = _
  rw [shl64 _ 3 (by decide), hE, h118, Nat.min_eq_left (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The outputs with `r < 4`** (`c2454 s`): the `memcpy` of row `0`'s first half. -/
theorem c2454n_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c2454 s) (POut false S a m0 s) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs (c2454 s).i (c2454 s).S = some lv)
    (hchk : lv.all (fun lf => retB (c2454 s) lf.stop && (DeadT (tA s) s [1, 2, 3] lf.conds ||
      stLive (tA s) s (c2454 s) 0 σS len0 [] [] (List.range 8) lf)) = true) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 0 g) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl, -, hsm⟩ := hA.p
  have hnc : a.n < c + 4 := hsm rfl
  refine st_step hp hmc hSm h hS (big := false) rfl rfl hA hw hchk ht ht.reads hcn
    (fun h => absurd h (by decide)) (fun _ => hnc) (hrows.toP _) (LanesG.sub hl outL_sub) (by simp; omega)
    (fun _ => ⟨by decide, rfl, by decide, fun h => absurd h (by decide), σS_keys, (rd_of (by omega)).1,
      by simpa using len0_eval h ht rfl hcn hnc⟩)
    fun hn => absurd (List.mem_range.mpr (by omega)) hn

/-- **The outputs with `r ≥ 4`** (`c2454B s`): with `r = 4` the eight first halves stored whole
and the group's end, with `r > 4` row `0`'s first half stored whole and the `memcpy` of its second. -/
theorem c2454b_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c2454B s) (POut true S a m0 s) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs (c2454B s).i (c2454B s).S = some lv)
    (hchk : lv.all (fun lf => retB (c2454B s) lf.stop && (DeadT (tA s) s [4, 5, 6, 7] lf.conds ||
      stLive (tA s) s (c2454B s) 1 σS (.var 114) [4] (List.range 8) [5, 6, 7] lf)) = true) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 1 g) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl, hbig, -⟩ := hA.p
  obtain ⟨hc4, hch⟩ := hbig rfl
  have hnc := ht.2.2.2.1
  refine st_step hp hmc hSm h hS (big := true) rfl rfl hA hw hchk ht ht.reads hcn (fun _ => ⟨hc4, hch⟩)
    (fun h => absurd h (by decide)) (hrows.toP _) (LanesG.sub hl outL_sub) (by simp; omega)
    (fun hn => ⟨by decide, rfl, by decide, fun _ => by simp at hn; omega, σS_keys, (rd_of (by omega)).1,
      ?_⟩) fun hn => ?_
  · simp only [List.mem_singleton] at hn
    rw [(len_eval ht rfl).2, show 8 * min (a.n - c - 4) 4 = 8 * (a.n - (c + 4 * (1 % 2))) by omega]
  · simp at hn
    refine ⟨by decide, fun _ => by omega, fun j _ hj => by simp; omega, fun j hj => by simp at hj; omega,
      fun _ => rfl⟩

/-- **A store's cut with `r < 4`** (`cS s k`, `k` even): the `memcpy` of row `k / 2 + 1`'s first half
(`k < 14`), or the group's end (`k = 14`). -/
theorem cSe_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 0) (hk14 : kk ≤ 14)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (PStore S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jtT cs (cS s kk).i (cS s kk).S = some lv) {k' : Nat}
    {len : Sym} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cS s kk) lf.stop && (DeadT (tS s) s [1, 2, 3] lf.conds ||
      stLive (tS s) s (cS s kk) k' [] len Rn [] Re lf)) = true)
    (hRn : kk < 14 → Rn = [] ∧ k' = kk + 2) (hRn14 : kk = 14 → Rn = List.range 8)
    (hRe : kk < 14 → Re = List.range 8) (hRe14 : kk = 14 → Re = [])
    (hlen : kk < 14 → ∀ {g' : Nat → BitVec 64} {d : MachineData} {i c : Nat} {E : Env},
      TailGS S a m0 s g' d i c → E.vars = g' → c < a.n → a.n < c + 4 →
      len.eval E = BitVec.ofNat 64 (8 * (a.n - c))) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, hev, -, hrows, hl⟩ := hA.p
  obtain ⟨hcn, hnc⟩ := hev hk2
  refine st_step hp hmc hSm h hS (big := false) (by simp [cS, hk2]) (by simp [cS, hk2]) hA hw hchk
    ht.toG ht.2.2.2.2.2 hcn (fun h => absurd h (by decide)) (fun _ => hnc) hrows hl (by simp; omega)
    (fun hn => ?_) fun hn => ?_
  · rcases Nat.lt_or_ge kk 14 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      refine ⟨by omega, by omega, by simp; omega, fun h => absurd h (by decide),
        fun q hq => absurd hq (by simp), (rd_of (by omega)).2, ?_⟩
      rw [show c + 4 * ((kk + 2) % 2) = c by omega]
      exact hlen h6 ht rfl hcn hnc
    · exact absurd (List.mem_range.mpr (by omega)) (hRn14 (by omega) ▸ hn)
  · rcases Nat.lt_or_ge kk 14 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 14 := by omega
      exact ⟨le_rfl, fun h => absurd h (by decide), fun j h1 h2 => absurd h2 (by omega),
        fun j hj => absurd hj (by simp), fun h => absurd rfl h⟩

/-- **A store's cut with `r > 4`** (`cS s k`, `k` odd): row `k / 2 + 1`'s first half stored whole and
the `memcpy` of its second (`k < 15`), or the group's end (`k = 15`). -/
theorem cSo_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 1) (hk15 : kk ≤ 15)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (PStore S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jtT cs (cS s kk).i (cS s kk).S = some lv) {k' : Nat}
    {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cS s kk) lf.stop && (DeadT (tS s) s [5, 6, 7] lf.conds ||
      stLive (tS s) s (cS s kk) k' [] (.var 114) Rn [] Re lf)) = true)
    (hRn : kk < 15 → Rn = [] ∧ k' = kk + 2) (hRn15 : kk = 15 → Rn = List.range 8)
    (hRe : kk < 15 → Re = List.range 8) (hRe15 : kk = 15 → Re = []) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, -, hodd, hrows, hl⟩ := hA.p
  obtain ⟨hc4, hch⟩ := hodd hk2
  have hnc := ht.2.2.2.1
  refine st_step hp hmc hSm h hS (big := true) (by simp [cS, hk2]) (by simp [cS, hk2]) hA hw hchk
    ht.toG ht.2.2.2.2.2 (by omega) (fun _ => ⟨by omega, hch⟩) (fun h => absurd h (by decide)) hrows hl
    (by simp; omega) (fun hn => ?_) fun hn => ?_
  · rcases Nat.lt_or_ge kk 15 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      refine ⟨by omega, by omega, ⟨fun _ => by omega, fun _ => rfl⟩, fun _ => hc4,
        fun q hq => absurd hq (by simp), (rd_of (by omega)).2, ?_⟩
      rw [(len_eval ht.toG rfl).2, show (kk + 2) % 2 = 1 by omega,
        show 8 * min (a.n - c - 4) 4 = 8 * (a.n - (c + 4 * 1)) by omega]
    · exact absurd (List.mem_range.mpr (by omega)) (hRn15 (by omega) ▸ hn)
  · rcases Nat.lt_or_ge kk 15 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 15 := by omega
      exact ⟨le_rfl, fun h => absurd h (by decide), fun j h1 h2 => absurd h2 (by omega),
        fun j hj => absurd hj (by simp), fun h => absurd rfl h⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
