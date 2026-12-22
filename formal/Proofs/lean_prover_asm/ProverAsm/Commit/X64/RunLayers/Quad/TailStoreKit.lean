module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStageKit

/-!
# The radix-4 closure: a group's last lanes, the stores' step

After the schedule (`c1181 s big`) the code stores the eight output half-rows, row by row: with
`r < 4` it writes row `j`'s first half to the frame's buffer and `memcpy`s its `r` words to the
block (`cS s (2j)`); with `r > 4` it stores row `j`'s first half whole (region `13 + j`), writes its
second half to the buffer and `memcpy`s its `r - 4` words (`cS s (2j + 1)`); with `r = 4` it stores
the four first halves whole. Then the group's end: the next group's head `c193` or the return
`c1431`.

`POut s k`: after the `memcpy` of output half-row `k`, rows `0 … k / 2` stored (`RowsP`). `to_cS`: a
leaf's `memcpy` into `cS s k'`; `rows_end`: a group's end, every row stored. `st_step`: a store's
walk, its leaves checked by one Boolean (`stLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **Rows `J … J' - 1` stored**: their words of lanes `c … c + m - 1` of group `j` the schedule's,
the others as they were. -/
theorem _root_.ProverAsm.Commit.X64.RunLayers.Shape.RowsP.stepTo {s : Shape} {d0 d d' : DataMem}
    {j c m J J' : Nat} (h : s.RowsP d0 d j c m J) (hJ : J ≤ J')
    (hnew : ∀ i, J ≤ i → i < J' → ∀ l, c ≤ l → l < c + m → l < s.n →
      s.blkAt d' (i * s.q + j) l = (s.out d0 j l).getD i 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.RowsP d0 d' j c m J' := by
  intro r hr l hl i hi
  by_cases hin : r = j ∧ J ≤ i ∧ i < J' ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h0, h1, h2, h3⟩ := hin
    exact ⟨fun _ => hnew i h0 h1 l h2 h3 hl, fun hd => absurd (.inr ⟨rfl, h2, h3, h1⟩) hd⟩
  · have hd : (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J')) ↔
        (Done j c r l ∨ (r = j ∧ c ≤ l ∧ l < c + m ∧ i < J)) := by
      constructor
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, Nat.lt_of_not_le fun hJi => hin ⟨h1, hJi, h4, h2, h3⟩⟩
      · rintro (h1 | ⟨h1, h2, h3, h4⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h3, by omega⟩
    rw [hrest r hr l hl i hi hin, hd]
    exact h r hr l hl i hi

/-! ## The leaves' checks -/

/-- Output row `j`'s butterflies: rows `0` and `1` are done after the schedule's third, rows `2`
and `3` after its fourth. -/
def mOut (j : Nat) : Nat := if j < 2 then 3 else 4

/-- Lane `t` of half `h` of output row `j`: its ghost. -/
def oWord (j h t : Nat) : Sym := tgS (mOut j) j h t

/-- The leaf wrote output half-row `(j, h)` to the frame's buffer (region offset `40`). -/
def bufOk (j h : Nat) (Sy : SState) : Bool :=
  (List.range 4).all fun t => (List.range 8).all fun u =>
    findWrite 4 (40 + 8 * t + u) Sy.mem == some (oWord j h t, u)

/-- The leaf stored row `j`'s first half whole (region `13 + j`). -/
def wholeOk (j : Nat) (Sy : SState) : Bool :=
  (List.range 4).all fun t => (List.range 8).all fun u =>
    findWrite (13 + j) (8 * t + u) Sy.mem == some (oWord j 0 t, u)

/-- The writes of the whole stores of rows `W`. -/
def whL (W : List Nat) : List (Nat × Nat × Nat) := W.map fun j => (13 + j, 0, 32)

/-- The row stored whole before the `memcpy` of output half-row `k`: row `k / 2` with `k` odd. -/
def mcW (k : Nat) : List Nat := if k % 2 = 1 then [k / 2] else []

/-- The block's destination of output half-row `k`. -/
def dstS (k : Nat) : Sym := if k % 2 = 0 then a8 (42 + k / 2) else a84 (42 + k / 2)

/-- The group's end test, `i + 1 = q`. -/
def eqS : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 41) (.lit 1)) (.var 55)

/-- The next group's source rows, kept in the frame. -/
def swOk (Sy : SState) : Bool :=
  (List.range 3).all fun j => (List.range 8).all fun u =>
    findWrite 4 (592 + 8 * j + u) (Sy.mem ++ Sy.known) == some (.var (72 + j), u)

/-- **The leaves of a store's walk** handled: the `memcpy` of output half-row `k'` into `cS s k'`
(its tests refuting the counts `Rn`), or the group's end with the rows `W` stored whole (refuting
`Re`): the next group's head `c193` or the return `c1431`. -/
def stLive (s : Bool) (A : Cut2) (k' : Nat) (σN : List (Nat × Sym)) (len : Sym) (Rn W Re : List Nat)
    (lf : Leaf) : Bool :=
  (lf.stop == .call "memcpy" (cS s k').i && Dead s Rn lf.conds &&
    callOk2 σN [] [] A (cS s k') A.rs.length lf.S (frL ++ whL (mcW k')) [] [] &&
    (A.dirty ++ (frL ++ whL (mcW k')) ++ []).all (covered σN (exOf [] []) A (cS s k')) &&
    lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (dstS k') &&
    lf.S.reg .rsi == some (.ptr 4 40) && lf.S.reg .rdx == some len &&
    bufOk (k' / 2) (k' % 2) lf.S && (mcW k').all (fun j => wholeOk j lf.S)) ||
  (lf.stop == .at c1431.i && Dead s Re lf.conds && lf.conds.head? == some (eqS, true) &&
    edgeOkF 18 [] A c1431 13 lf.S (frL ++ whL W) && (frD ++ frL).all (covered [] [] A c1431) &&
    W.all (fun j => wholeOk j lf.S)) ||
  (lf.stop == .at c193.i && Dead s Re lf.conds && lf.conds.head? == some (eqS, false) &&
    edgeOkF 18 σEnd A c193 13 lf.S (frL ++ whL W) && (frD ++ frL).all (covered σEnd [] A c193) &&
    W.all (fun j => wholeOk j lf.S) && (!s || swOk lf.S))

/-- `memcpy`'s length for row `0` with `r < 4`, `8 min(r, 4)` as `σS` computes `min(r, 4)`. -/
def len0 : Sym := .bin .mul .W64 (sv σS 114) (.lit 8)

/-- For rows `1` and `2`. -/
def len2 : Sym := .bin .mul .W64 (.var 114) (.lit 8)

/-- For row `3`, a shift. -/
def len4 : Sym := .bin .shl .W64 (.var 114) (.lit 3)

/-- **After the `memcpy` of output half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows'
first halves at lane `c`), rows `0 … k / 2` stored. -/
def POut [Host] (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c) ∧
    a.shape.RowsP m0.dmem d.dmem i c (a.n - c) (k / 2 + 1) ∧ LanesG a.shape m0.dmem i c a.n 120 g L3

/-! ## The outputs' words -/

/-- Output row `j` after `mOut j` butterflies: the lane's output. -/
theorem out_L3 {a : QuadArgs} {d0 : DataMem} {i l j : Nat} (hj : j < 4) :
    a.shape.val d0 i l (mOut j) j = (a.shape.out d0 i l).getD j 0 := by
  rw [← Shape.val_out]
  unfold mOut
  split
  · refine (Shape.val_succ_other (m := 3) fun x hx => ?_).symm
    obtain rfl : x = (2, 3, 2) := Option.some.inj (hx.symm.trans rfl)
    exact ⟨fun e => by dsimp only at e; omega, fun e => by dsimp only at e; omega⟩
  · rfl

/-- **An output's word** is the lane's output. -/
theorem kOf_out [Kraken.Labels] {a : QuadArgs} {d0 : DataMem} {E : Env} {i c : Nat}
    (hl : LanesG a.shape d0 i c a.n 120 E.vars L3) {j h t : Nat} (hj : j < 4) (hh : h < 2)
    (ht : t < 4) (hn : c + 4 * h + t < a.n) :
    kOf (oWord j h t) E = (a.shape.out d0 i (c + 4 * h + t)).getD j 0 := by
  rw [← out_L3 hj]
  exact hl (mOut j, j, h) (by unfold mOut; interval_cases j <;> interval_cases h <;> decide) t ht hn

/-- The outputs' ghosts under an edge that sets only `113` and `114`. -/
theorem lanes_L3 [Kraken.Labels] {sh : Shape} {d0 : DataMem} {i c lim : Nat} {E : Env}
    (hl : LanesG sh d0 i c lim 120 E.vars L3) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, q.1 = 113 ∨ q.1 = 114) : LanesG sh d0 i c lim 120 (gOf σ E) L3 := by
  intro e he t ht hn
  have hge : 312 ≤ gh 120 e.1 e.2.1 e.2.2 t := by
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gh] <;> omega
  show K.ofLane (UInt64.ofBitVec (gOf σ E _)) = _
  rw [gOf_not_mem fun q hq he' => by rcases hk q hq with h | h <;> omega]
  exact hl e he t ht hn

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **The tail's facts under an edge** that sets only `r` and `min(r, 4)` (`113`, `114`), read so. -/
theorem TailG.keepR (h : QuadPre S a m0) {s : Bool} {E : Env} {g : Nat → BitVec 64}
    {d d' : MachineData} (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c)
    {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, q.1 = 113 ∨ q.1 = 114)
    (hrd : readsOk (tA s (a.n - c)) (tA s (a.n - c)) (nzOf s) σ tD = true)
    (hb : QuadBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, j < 113 → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by rcases hk q hq with h | h <;> omega).trans (congrFun hE j)
  have hnz := ht.nz h
  have hv := ht.reads
  subst hE
  obtain ⟨hq, hi, hc, hnc, hL, -⟩ := ht
  exact ⟨hq.of_low hb (fun j hj => hkeep j (by omega)) (hkeep 55 (by omega)) (hkeep 56 (by omega)),
    hi, hc, hnc, hL.of_eq fun j hj => hkeep j (by omega),
    reads_gOf (fun _ _ h => tA_dom h) hrd hv (nzOf_ok hnz) (tail_c32 h hi hc)⟩

omit [Host] in
/-- The chunks' ghosts under an edge that sets only `113` and `114`. -/
theorem ChunkG.keepR [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, q.1 = 113 ∨ q.1 = 114) :
    ChunkG a (gOf σ E) i c := fun r hr =>
  ((gOf_not_mem fun q hq he => by rcases hk q hq with h | h <;> omega).trans (congrFun hE _)).trans
    (hch r hr)

/-! ## The stores' cuts' regions -/

/-- A word of the block, in numbers. -/
theorem blkW (h : QuadPre S a m0) {r l : Nat} (hr : r < 4 * a.q) (hl : l < a.n) :
    (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))).toNat = a.blk.toNat + 8 * (r * a.n + l) ∧
      8 * (r * a.n + l) + 8 ≤ 8 * a.be := by
  have hnw := blk_nw h
  have hw := a.shape.word_in (r := r) (l := l) hr hl
  simp only [QuadArgs.shape_n, QuadArgs.shape_be] at hw
  exact ⟨toNat_add_ofNat _ _ (by omega), hw⟩

/-- Row `j`'s chunk at lane `c`, in numbers. -/
theorem chunkW (h : QuadPre S a m0) {i c j : Nat} (hi : i < a.q) (hj : j < 4) (hc : c < a.n) :
    (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat = a.blk.toNat + 8 * ((j * a.q + i) * a.n + c) := by
  rw [Shape.row_chunk]
  exact (blkW h (Shape.slab_row_lt hj hi) hc).1

/-- **A store's cut's regions**: `R13`'s, with `big` the rows' first halves at lane `c`; the frames
scratch, the dirty bytes the frames' or the block's. -/
theorem st_regs (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2} {big : Bool}
    (hArs : A.rs = rs13 ++ (if big then ldX false else [])) (hAd : A.dirty = if big then blkD else frD)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g) {i c : Nat} (hi : i < a.q)
    (hbig : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c) :
    let E := A.envAt k g st.data
    E.regions[4]? = some (fBase 680 m0, 680) ∧ (∀ x, InLim E frL x → scratch m0 S x) ∧
    (∀ x, InLim E frD x → scratch m0 S x) ∧
    (∀ j < 4, big = true → E.regions[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → (R13 a m0)[r]? = some (b, n) ∨
      (big = true ∧ ∃ j < 4, b = a.shape.row j i + BitVec.ofNat 64 (8 * c) ∧ n = 32)) ∧
    (∀ x, InLim E A.dirty x → InLim E frD x ∨ InRange a.blk (8 * a.be) x) := by
  intro E
  have hR := rsX_R (B := A.toCut) hArs hA.fixed.base_eq ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  have hRE : E.regions = R13 a m0 ++ (if big then ldX false else []).map fun p => (g p.1, p.2) := hR
  have h13 : (R13 a m0).length = 13 := by simp [R13, R10]
  have hlo : ∀ r < 13, E.regions[r]? = (R13 a m0)[r]? := fun r hr => by
    rw [hRE, List.getElem?_append_left (by omega)]
  have hhi : ∀ j, E.regions[13 + j]? = ((if big then ldX false else [])[j]?).map fun p => (g p.1, p.2) :=
    regions_hi (B := A.toCut) hArs (m := 13) rfl g
  have hch : ∀ j < 4, big = true → E.regions[13 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj hb => by
    subst hb
    rw [hhi, ← (hbig rfl).2 j hj]
    interval_cases j <;> rfl
  have hR4 : E.regions[4]? = some (fBase 680 m0, 680) := by rw [hlo 4 (by decide)]; rfl
  have hfr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hfD := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frD) (by decide)
  refine ⟨hR4, hfr, hfD, hch, fun r b n hb => ?_, fun x hx => ?_⟩
  · by_cases hr : r < 13
    · exact .inl (by rw [← hlo r hr]; exact hb)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr)
      cases big with
      | false => rw [hhi] at hb; simp at hb
      | true =>
        have hj : j < 4 := by
          by_contra hj
          rw [hhi, List.getElem?_eq_none (by simp [ldX]; omega)] at hb
          cases hb
        rw [hch j hj rfl] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inr ⟨rfl, j, hj, rfl, rfl⟩
  · cases big with
    | false => rw [hAd] at hx; exact .inl hx
    | true =>
      simp only [hAd, ↓reduceIte] at hx
      rw [blkD, inLim_append] at hx
      refine hx.imp id fun ⟨q, hq, b, n, hb, h1, h2⟩ => ?_
      have hc4 := (hbig rfl).1
      have key : ∀ j < 4, q = (13 + j, 0, 32) → InRange a.blk (8 * a.be) x := fun j hj hqj => by
        subst hqj
        rw [hch j hj rfl] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hcw := chunkW h hi hj (show c < a.n by omega)
        have hin := a.shape.chunk_in (w := 4) hi (j := j) (by simpa using hj) (c := c) hc4 (by decide)
        simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
        dsimp only at h1 h2
        rw [inRange_iff (blk_nw h)]
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [key 0 (by decide) rfl, key 1 (by decide) rfl, key 2 (by decide) rfl,
        key 3 (by decide) rfl]

/-! ## The block after a store's leaf -/

/-- **A word the leaf does not store**: as at the cut. -/
theorem blk_keep (h : QuadPre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {W : List Nat}
    (hw : writesWithin Sy (frL ++ whL W) = true) (hfr : ∀ x, InLim E frL x → scratch m0 S x)
    {i c : Nat} (hi : i < a.q) (hc4 : W ≠ [] → c + 4 ≤ a.n)
    (hreg : ∀ j ∈ W, j < 4 ∧ E.regions[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    {r l jj : Nat} (hr : r < a.q) (hl : l < a.n) (hjj : jj < 4)
    (hn : ¬(r = i ∧ jj ∈ W ∧ c ≤ l ∧ l < c + 4)) :
    a.shape.blkAt d'.dmem (jj * a.q + r) l = a.shape.blkAt E.mem0 (jj * a.q + r) l := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  obtain ⟨e1, hw8⟩ := blkW h (Shape.slab_row_lt (k := 4) hjj hr) hl
  unfold Shape.blkAt kAt
  simp only [QuadArgs.shape_blk, QuadArgs.shape_n]
  congr 2
  refine wordOf_congr fun x hx => hm.sameOutside_within hwf hw _ fun hin => ?_
  have e2 : (a.blk + BitVec.ofNat 64 (8 * ((jj * a.q + r) * a.n + l)) + BitVec.ofNat 64 x).toNat =
      a.blk.toNat + 8 * ((jj * a.q + r) * a.n + l) + x := by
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
    have hap := Lone.word_apart (r := jj * a.q + r) (q := j2 * a.q + i) (c := c) (m := 4) hl hc
      fun ⟨e, h3, h4⟩ => by
        have hri := Shape.slab_eq hr hi e
        subst hri
        obtain rfl : jj = j2 := Nat.eq_of_mul_eq_mul_right (show 0 < a.q by omega) (by omega)
        exact hn ⟨rfl, hj2, h3, h4⟩
    omega

/-- **A word the leaf stores whole**: lane `c + t` of row `j`, the output's. -/
theorem blk_whole {E : Env} {Sy : SState} {d' : MachineData} (hm : Match E Sy d')
    {i c j : Nat} (hj : j < 4)
    (hreg : E.regions[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    (hwh : wholeOk j Sy = true) (hl : LanesG a.shape m0.dmem i c a.n 120 E.vars L3) {t : Nat}
    (ht : t < 4) (hn : c + t < a.n) :
    a.shape.blkAt d'.dmem (j * a.q + i) (c + t) = (a.shape.out m0.dmem i (c + t)).getD j 0 := by
  have hw : ∀ u < 8, findWrite (13 + j) (8 * t + u) Sy.mem = some (oWord j 0 t, u) := fun u hu => by
    have := List.all_eq_true.mp (List.all_eq_true.mp hwh t (List.mem_range.mpr ht)) u
      (List.mem_range.mpr hu)
    exact beq_iff_eq.mp this
  have hwd := word_write hm hreg (o := 8 * t) (by omega) hw
  have ha : a.shape.blk + BitVec.ofNat 64 (8 * ((j * a.q + i) * a.shape.n + (c + t))) =
      a.shape.row j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 (8 * t) := by
    rw [Shape.row_chunk, addr_add, QuadArgs.shape_q, ← Nat.mul_add, Nat.add_assoc]
  have hk := kOf_out hl hj (h := 0) (by decide) ht (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at hk
  unfold Shape.blkAt
  rw [ha, kAt_of_word hwd, ← hk]
  rfl

/-- **The block after a `memcpy` of `L` bytes** from the buffer to the block at `o`: a word outside
the destination as before, a word inside it the buffer's. -/
theorem blk_mc (h : QuadPre S a m0) {d1 d2 : DataMem} {fb : BitVec 64} {o L : Nat}
    (hblk : ∀ x < 8 * a.be, d2.get? (a.blk + BitVec.ofNat 64 x) =
      if o ≤ x ∧ x < o + L then d1.get? (fb + BitVec.ofNat 64 (40 + (x - o)))
      else d1.get? (a.blk + BitVec.ofNat 64 x)) {r l : Nat} (hr : r < 4 * a.q) (hl : l < a.n) :
    (8 * (r * a.n + l) + 8 ≤ o ∨ o + L ≤ 8 * (r * a.n + l) →
      a.shape.blkAt d2 r l = a.shape.blkAt d1 r l) ∧
    (o ≤ 8 * (r * a.n + l) → 8 * (r * a.n + l) + 8 ≤ o + L →
      a.shape.blkAt d2 r l = kAt d1 (fb + BitVec.ofNat 64 (40 + (8 * (r * a.n + l) - o)))) := by
  have hw8 := (blkW h hr hl).2
  unfold Shape.blkAt kAt
  simp only [QuadArgs.shape_blk, QuadArgs.shape_n]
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
    (hR4 : E.regions[4]? = some (fBase 680 m0, 680)) {j h : Nat} (hbuf : bufOk j h Sy = true) {t : Nat}
    (ht : t < 4) :
    kAt d'.dmem (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) = kOf (oWord j h t) E := by
  have hw : ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (oWord j h t, u) := fun u hu => by
    have := List.all_eq_true.mp (List.all_eq_true.mp hbuf t (List.mem_range.mpr ht)) u
      (List.mem_range.mpr hu)
    exact beq_iff_eq.mp this
  exact kAt_of_word (word_write hm hR4 (o := 40 + 8 * t) (by omega) hw)

/-- **A group's end**: every row stored, from rows `0 … J - 1` and the rows `W` the leaf stores
whole. -/
theorem rows_end (h : QuadPre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {W : List Nat}
    (hw : writesWithin Sy (frL ++ whL W) = true) (hfr : ∀ x, InLim E frL x → scratch m0 S x)
    {i c J : Nat} (hi : i < a.q) (hcn : c < a.n) (hJ : J ≤ 4) (hc4 : W ≠ [] → c + 4 ≤ a.n)
    (hn4 : J < 4 → a.n ≤ c + 4)
    (hreg : ∀ j ∈ W, j < 4 ∧ E.regions[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32))
    (hWJ : ∀ j, J ≤ j → j < 4 → j ∈ W) (hWJ' : ∀ j ∈ W, J ≤ j)
    (hwh : W.all (fun j => wholeOk j Sy) = true) (hl : LanesG a.shape m0.dmem i c a.n 120 E.vars L3)
    (hrows : a.shape.RowsP m0.dmem E.mem0 i c (a.n - c) J) :
    a.shape.Rows m0.dmem d'.dmem i a.n := by
  have hrows' : a.shape.RowsP m0.dmem d'.dmem i c (a.n - c) 4 :=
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
    (hk : k' < 8) :
    (dstS k').eval E = a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2)))) := by
  obtain ⟨-, h42, h43, h44, h45, h58, -⟩ := hL
  have hrow : E.vars (42 + k' / 2) = a.shape.row (k' / 2) i := by
    have : k' / 2 < 4 := by omega
    interval_cases hj : k' / 2
    exacts [h42, h43, h44, h45]
  have he : a.shape.row (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))) =
      a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2)))) := Shape.row_chunk _ _ _
  unfold dstS
  rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
  · rw [h0] at he ⊢
    show (a8 (42 + k' / 2)).eval E = _
    rw [a8_eval (c := c) hrow h58, ← he]
    rfl
  · rw [h1] at he ⊢
    show (a84 (42 + k' / 2)).eval E = _
    rw [a84_eval (c := c) hrow h58, ← he]

/-- **A store's leaf calls `memcpy`** for output half-row `k'` (row `k' / 2`, half `k' % 2`), from
the frame's buffer to the block, row `k' / 2`'s first half stored whole before with `k'` odd: rows
`0 … k' / 2` stored, on to `cS s k'`. -/
theorem to_cS {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S) (h : QuadPre S a m0)
    (hS : 800 ≤ S) {A : Cut2} {big : Bool} (hArs : A.rs = rs13 ++ (if big then ldX false else []))
    (hAd : A.dirty = if big then blkD else frD) {P : (Nat → BitVec 64) → MachineData → Prop}
    {s : Bool} {k' : Nat} (hk8 : k' < 8) (hbk : big = true ↔ k' % 2 = 1) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {i c : Nat}
    (ht : TailG S a m0 s g st.data i c) (hcn : c < a.n)
    (hbig : big = true → c + 4 < a.n ∧ ChunkG a g i c) (hsmall : big = false → a.n < c + 4)
    (hrows : a.shape.RowsP m0.dmem st.data.dmem i c (a.n - c) (k' / 2))
    (hl : LanesG a.shape m0.dmem i c a.n 120 g L3) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" (cS s k').i)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A (cS s k') A.rs.length Sy (frL ++ whL (mcW k')) [] [] = true)
    (hcov : (A.dirty ++ (frL ++ whL (mcW k')) ++ []).all (covered σ (exOf [] []) A (cS s k')) = true)
    (hkσ : ∀ q ∈ σ, q.1 = 113 ∨ q.1 = 114)
    (hrd : readsOk (tA s (a.n - c)) (tA s (a.n - c)) (nzOf s) σ tD = true) {len : Sym}
    (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (dstS k'))
    (hrsi : Sy.reg .rsi = some (.ptr 4 40)) (hrdx : Sy.reg .rdx = some len)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hbuf : bufOk (k' / 2) (k' % 2) Sy = true) (hwh : (mcW k').all (fun j => wholeOk j Sy) = true) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cS s k')
      (POut S a m0 s k') g' st' ∧ g' 41 = g 41) st1 := by
  let E := A.envAt k g st.data
  obtain ⟨⟨hb, hG⟩, -⟩ := ht.1
  have hi := ht.2.1
  have hnc := ht.2.2.2.1
  have hL := ht.2.2.2.2.1
  have hbig' : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c := fun hb =>
    ⟨by have := (hbig hb).1; omega, (hbig hb).2⟩
  obtain ⟨hR4, hfr, -, hch, hcls, -⟩ := st_regs h hS hArs hAd hA hG hi hbig'
  have hnwb := blk_nw h
  have hj4 : k' / 2 < 4 := by omega
  -- the destination: lanes `l0 … n - 1` of row `k' / 2`
  have hl0 : c + 4 * (k' % 2) < a.n := by
    rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · rw [h0]; omega
    · have := (hbig (hbk.mpr h1)).1; rw [h1]; omega
  have hw4 : a.n - (c + 4 * (k' % 2)) ≤ 4 := by
    rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · have := hsmall (by cases big <;> simp_all); rw [h0]; omega
    · rw [h1]; omega
  have hr : k' / 2 * a.q + i < 4 * a.q := Shape.slab_row_lt (k := 4) hj4 hi
  obtain ⟨-, hlast⟩ := blkW h hr (l := a.n - 1) (by omega)
  have hoL : 8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2))) + 8 * (a.n - (c + 4 * (k' % 2))) ≤
      8 * a.be := by omega
  have hmcW : ∀ j ∈ mcW k', j = k' / 2 ∧ big = true := fun j hj => by
    unfold mcW at hj
    split at hj
    · rename_i h1
      exact ⟨List.mem_singleton.mp hj, hbk.mpr h1⟩
    · cases hj
  have hreg : ∀ j ∈ mcW k', j < 4 ∧ E.regions[13 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj => by
    obtain ⟨rfl, hbt⟩ := hmcW j hj
    exact ⟨hj4, hch _ hj4 hbt⟩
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
        simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
        dsimp only at h1 h2
        exact .inl ((inRange_iff hnwb).mpr ⟨by omega, by omega⟩)
  have hlow : ∀ d2 : MachineData, ∀ j < 113, gC σ [] [] E d2 j = g j := fun d2 j hj =>
    show gOf σ E j = g j from gOf_not_mem fun q hq he => by rcases hkσ q hq with h' | h' <;> omega
  refine (memcpy_to_blk hmc (by omega) h hS (bo := 40) (by decide) hA hb hR4
    (o := 8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2)))) (L := 8 * (a.n - (c + 4 * (k' % 2))))
    (fun r b n hrb u hu => ?_) hm hpc rfl hok hlim
    (fun d2 x hx => covered_all (gC_gok _ _ _ _ _) hcov hx) (fun d2 hb2 hk2 => ?_) hrsp hrdi hrsi hrdx
    (by omega) (by omega) hoL (dstS_eval hL hk8) hlen
    (Q := fun g' d => POut S a m0 s k' g' d ∧ g' 41 = g 41) fun d2 hb2 hblk2 => ?_).mono
    fun _ hs => Lone.At2.split hs
  -- no region of the cut is outer memory or the destination
  · rcases hcls r b n hrb with hr13 | ⟨hbt, j2, hj2, rfl, rfl⟩
    · have hno := R_outB h hS R13_ok hr13 hu
      exact ⟨fun ho => hno (.inl ho), fun hx => hno (.inr (inRange_dst h (by omega) hoL hx))⟩
    · have hc4 := (hbig hbt).1
      have h1 : k' % 2 = 1 := hbk.mp hbt
      refine ⟨blk_not_out h hS (chunk_blk h hi (j := j2) (w := 4) (by simpa using hj2) (by simp; omega)
        (by decide) hu),
        fun hx => ?_⟩
      have hcw := chunkW h hi hj2 hcn
      have hin := a.shape.chunk_in (w := 4) hi (j := j2) (by simpa using hj2) (c := c) (by simp; omega)
        (by decide)
      simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
      have hx1 : (a.shape.row j2 i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u).toNat =
          a.blk.toNat + 8 * ((j2 * a.q + i) * a.n + c) + u := by
        rw [toNat_add_ofNat _ _ (by rw [hcw]; omega), hcw]
      have hd0 : (a.blk + BitVec.ofNat 64 (8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2))))).toNat =
          a.blk.toNat + 8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2))) :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [hd0]; omega), hd0, hx1] at hx
      have hap := Lone.word_apart (n := a.n) (r := j2 * a.q + i) (l := c + u / 8) (q := k' / 2 * a.q + i)
        (c := c + 4) (m := a.n - (c + 4)) (by omega) (by omega) (by omega)
      rw [h1] at hx
      omega
  -- the next cut's new regions, aliases and bounds
  · rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
    · have hbf : big = false := by cases big <;> simp_all
      subst hbf
      have hAl : A.rs.length = 13 := by rw [hArs]; rfl
      rw [hAl]
      exact b13_facts h hS hA (by simp [cS, h0]) (by simp [cS, h0]) rfl
        (fun j hj => hlow d2 j (by omega)) hG hb2
    · have hbt : big = true := hbk.mpr h1
      subst hbt
      have hBrs : (cS s k').rs = rs13 ++ ldX false := by simp [cS, h1, blkRs_eq]
      have hR2 := rsX_R (B := (cS s k').toCut) hBrs ((hlow d2 17 (by omega)).trans hA.fixed.base_eq)
        ((hlow d2 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1))
        (G11_of hG fun j hj => hlow d2 j (by omega))
      refine ⟨fresh2_none (by rw [hBrs, hArs]; decide), fun q hq => ?_,
        bnds_ok h hS ((base_of hR2 4).trans rfl) ((base_of hR2 3).trans rfl)⟩
      have hal : (cS s k').aliases = cellAl ++ ldY false := by simp [cS, h1, blkAl_eq]
      rw [hal] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact cellAl_ok h hR2 hb2.2 q hq
      · exact al_ld (s := false) (s' := s) hBrs (hL.of_eq fun j hj => hlow d2 j (by omega))
          (fun h => absurd h (by decide)) (ChunkG.keepR rfl (hbig rfl).2 hkσ)
          (fun h => absurd h (by decide)) q hq
  -- the next cut's facts: row `k' / 2` stored
  · have hw : writesWithin Sy (frL ++ whL (mcW k')) = true := writes_of_callOk2 hok
    have hrows2 : a.shape.RowsP m0.dmem d2.dmem i c (a.n - c) (k' / 2 + 1) := by
      refine hrows.stepTo (Nat.le_succ _) (fun j h1 h2 l hcl hlc hln => ?_)
        fun r hr' l hl' jj hjj hn => ?_
      · obtain rfl : j = k' / 2 := by omega
        change a.shape.blkAt d2.dmem (k' / 2 * a.q + i) l = _
        have hln' : l < a.n := hln
        obtain ⟨hout, hin⟩ := blk_mc h (d1 := st1.data.dmem) hblk2 hr hln'
        by_cases hlo : c + 4 * (k' % 2) ≤ l
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlo
          rw [hin (by omega) (by omega), show 40 + (8 * ((k' / 2 * a.q + i) * a.n +
              (c + 4 * (k' % 2) + t)) - 8 * ((k' / 2 * a.q + i) * a.n + (c + 4 * (k' % 2)))) =
              40 + 8 * t by omega, buf_out hm hR4 hbuf (by omega)]
          exact kOf_out hl hj4 (Nat.mod_lt _ (by decide)) (by omega) (by omega)
        · have h1 : k' % 2 = 1 := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hcl
          rw [hout (.inl (by omega))]
          have hmem : k' / 2 ∈ mcW k' := by simp [mcW, h1]
          exact blk_whole hm hj4 (hreg _ hmem).2 (List.all_eq_true.mp hwh _ hmem) hl (by omega) hln
      · change a.shape.blkAt d2.dmem (jj * a.q + r) l = a.shape.blkAt st.data.dmem (jj * a.q + r) l
        have hl'' : l < a.n := hl'
        have hjj4 : jj < 4 := hjj
        have hout := (blk_mc h (d1 := st1.data.dmem) hblk2 (Shape.slab_row_lt (k := 4) hjj4 hr') hl'').1
        have hap := Lone.word_apart (r := jj * a.q + r) (l := l) (q := k' / 2 * a.q + i)
          (c := c + 4 * (k' % 2)) (m := a.n - (c + 4 * (k' % 2))) hl'' (by omega) fun ⟨e, h1, h2⟩ => by
            have hri := Shape.slab_eq hr' hi e
            subst hri
            obtain rfl : jj = k' / 2 := Nat.eq_of_mul_eq_mul_right (show 0 < a.q by omega) (by omega)
            exact hn ⟨rfl, le_rfl, by omega, by omega, by omega⟩
        rw [hout (by omega)]
        refine blk_keep h hA.wf hm hw hfr hi (fun hW => ?_) hreg hr' hl'' hjj4 fun ⟨e, hjW, h1, h2⟩ => ?_
        · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hW
          exact Nat.le_of_lt (hbig (hmcW j hj).2).1
        · obtain ⟨rfl, hbt⟩ := hmcW jj hjW
          exact hn ⟨e, le_rfl, by omega, h1, by have := (hbig hbt).1; omega⟩
    refine ⟨⟨i, c, ht.keepR h rfl hkσ hrd hb2, fun h0 => ⟨hcn, hsmall (by cases big <;> simp_all)⟩,
      fun h1 => ⟨(hbig (hbk.mpr h1)).1, ChunkG.keepR rfl (hbig (hbk.mpr h1)).2 hkσ⟩, hrows2,
      lanes_L3 hl hkσ⟩, hlow d2 41 (by omega)⟩

omit [Host] in
/-- The newest of a leaf's tests holds. -/
theorem condsOk_head [Kraken.Labels] {E : Env} {cs : List (SBool × Bool)} {c : SBool} {b : Bool}
    (h : cs.head? = some (c, b)) (hc : CondsOk E cs) : c.eval E = b := by
  cases cs with
  | nil => cases h
  | cons x xs =>
    obtain rfl : x = (c, b) := Option.some.inj h
    exact hc.1

/-- What a store's step reaches. -/
def AfterS (k S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (k' : Nat) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  (k' < 8 ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cS s k') (POut S a m0 s k') g' st ∧ g' 41 = g 41) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g' st ∧ ∀ p, grpM a g' 0 < grpM a g p) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g' st)

/-- **A store's walk**: its leaves refuted for the counts `R`, or `stLive`'s: the `memcpy` of output
half-row `k'` (the counts past `Rn`, `hN`'s facts), or the group's end with the rows `W` stored whole
(the counts past `Re`, `hE`'s). -/
theorem st_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {A : Cut2} {big : Bool}
    (hArs : A.rs = rs13 ++ (if big then ldX false else [])) (hAd : A.dirty = if big then blkD else frD)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {cs : List Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) cs A.i A.S = some lv) {R : List Nat} {k' : Nat}
    {σN : List (Nat × Sym)} {len : Sym} {Rn W Re : List Nat}
    (hchk : lv.all (fun lf => retB A lf.stop &&
      (Dead s R lf.conds || stLive s A k' σN len Rn W Re lf)) = true)
    {i c J : Nat} (ht : TailG S a m0 s g st.data i c) (hcn : c < a.n)
    (hbig : big = true → c + 4 ≤ a.n ∧ ChunkG a g i c) (hsmall : big = false → a.n < c + 4)
    (hrows : a.shape.RowsP m0.dmem st.data.dmem i c (a.n - c) J)
    (hl : LanesG a.shape m0.dmem i c a.n 120 g L3) (hr : a.n - c ∈ R)
    (hN : a.n - c ∉ Rn → k' < 8 ∧ k' / 2 = J ∧ (big = true ↔ k' % 2 = 1) ∧
      (big = true → c + 4 < a.n) ∧ (∀ q ∈ σN, q.1 = 113 ∨ q.1 = 114) ∧
      readsOk (tA s (a.n - c)) (tA s (a.n - c)) (nzOf s) σN tD = true ∧
      len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hE : a.n - c ∉ Re → J ≤ 4 ∧ (J < 4 → a.n ≤ c + 4) ∧ (∀ j, J ≤ j → j < 4 → j ∈ W) ∧
      (∀ j ∈ W, J ≤ j ∧ j < 4) ∧ (W ≠ [] → big = true)) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  have hv := ht.reads
  have hnz := ht.nz h
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  obtain ⟨⟨hb, hG⟩, -, h55, -⟩ := ht.1
  have hi := ht.2.1
  have hL := ht.2.2.2.2.1
  have hqw : a.q < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  obtain ⟨hR4, hfr, hfD, hch, -, hd⟩ := st_regs h hS hArs hAd hA hG hi hbig
  let E := A.envAt k g st.data
  have he1 : ∀ b : Bool, eqS.eval E = b → (i + 1 = a.q ↔ b = true) := fun b hb' => by
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)) (g 55) = b at hb'
    rw [eq64, add64, hL.1, h55, ← BitVec.ofNat_add, Sym.ofNat_beq (by omega) hqw] at hb'
    subst hb'
    simp
  -- a group's end: every row stored
  have hend : a.n - c ∉ Re → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (frL ++ whL W) = true → W.all (fun j => wholeOk j Sy) = true →
      (∀ x, InLim E (frL ++ whL W) x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x) ∧
      (∀ x, InLim E (A.dirty ++ (frL ++ whL W)) x → InLim E (frD ++ frL) x ∨ InRange a.blk (8 * a.be) x) ∧
      a.shape.Rows m0.dmem st'.data.dmem i a.n := fun hre {Sy st'} hm hwr hwh => by
    obtain ⟨hJ4, hn4, hWJ, hWJ', hWb⟩ := hE hre
    have hc4 : W ≠ [] → c + 4 ≤ a.n := fun hW => (hbig (hWb hW)).1
    have hreg : ∀ j ∈ W, j < 4 ∧ E.regions[13 + j]? =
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
      simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
      dsimp only at h1 h2
      exact (inRange_iff (blk_nw h)).mpr ⟨by omega, by omega⟩
    refine ⟨fun x hx => (inLim_append.mp hx).elim (fun hx => .inr (hfr x hx)) fun hx => .inl (hwb x hx),
      fun x hx => ?_, rows_end h hA.wf hm hwr hfr hi hcn hJ4 hc4 hn4 hreg hWJ (fun j hj => (hWJ' j hj).1)
        hwh hl hrows⟩
    rcases inLim_append.mp hx with hx | hx
    · rcases hd x hx with hx | hx
      · exact .inl (inLim_append.mpr (.inl hx))
      · exact .inr hx
    · rcases inLim_append.mp hx with hx | hx
      · exact .inl (inLim_append.mpr (.inr hx))
      · exact .inr (hwb x hx)
  refine At2.walkT hp hA hw (dead := fun lf => Dead s R lf.conds) hchk
    (fun lf _ hdd => unreached (A := tA s) hdd hr hv (nzOf_ok hnz) hc32) fun lf _ hlv st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, Dead s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := tA s) hdd hr' hv (nzOf_ok hnz) hc32 hcs
  unfold stLive at hlv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hlv
  rcases hlv with (⟨hst, hdn, hok, hcov, hrsp, hrdi, hrsi, hrdx, hbuf, hwh⟩ |
    ⟨hst, hde, hhd, hok, hcov, hwh⟩) | ⟨hst, hde, hhd, hok, hcov, hwh, hsw⟩
  · rw [hst] at hpc
    obtain ⟨hk8, rfl, hbk, hbig4, hkσ, hrd, hlen⟩ := hN (hnot hdn)
    exact (to_cS hmc hSm h hS hArs hAd hk8 hbk hA ht hcn (fun hb => ⟨hbig4 hb, (hbig hb).2⟩) hsmall
      hrows hl hm hpc hok hcov hkσ hrd hrsp hrdi hrsi hrdx hlen hbuf hwh).mono fun _ h => .inl ⟨hk8, h⟩
  · rw [hst] at hpc
    obtain ⟨hlim, hcv, hrows'⟩ := hend (hnot hde) hm (writes_of_edgeOkF hok) hwh
    exact .done _ (.inr (.inr (tail_1431 h hS hA ht.1 ((he1 _ (condsOk_head hhd hcs)).mpr rfl) hm hpc hok
      hlim (fun x hx => (hcv x hx).imp (covered_all (ex := []) (fun _ _ => rfl) hcov) id) hrows')))
  · rw [hst] at hpc
    obtain ⟨hlim, hcv, hrows'⟩ := hend (hnot hde) hm (writes_of_edgeOkF hok) hwh
    have hi1 : i + 1 < a.q := by
      have := (he1 _ (condsOk_head hhd hcs))
      have : i + 1 ≠ a.q := fun he => absurd (this.mp he) (by decide)
      omega
    have hsw' : s = true → ∀ j < 3, ∀ u < 8,
        findWrite 4 (592 + 8 * j + u) (lf.S.mem ++ lf.S.known) = some (.var (72 + j), u) :=
      fun hs j hj u hu => by
      subst hs
      have hs' : swOk lf.S = true := by simpa using hsw
      exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hs' j (List.mem_range.mpr hj)) u
        (List.mem_range.mpr hu))
    obtain ⟨g', hA', e41⟩ := tail_193 h hS hA ht.1 hL hi1 hR4 hm hpc hok hlim
      (fun x hx => (hcv x hx).imp (covered_all (ex := []) (fun _ _ => rfl) hcov) id) hsw' hrows'
    exact .done _ (.inr (.inl ⟨g', hA', fun p => grpM_next hL.1 e41 hi hqw p 0⟩))

/-! ## The stores' cuts -/

omit [Host] in
/-- **The stores' readings**: `σS` and the empty edge keep the tail's. -/
theorem rd_st (s : Bool) : (List.range 8).all (fun r => readsOk (tA s r) (tA s r) (nzOf s) σS tD &&
    readsOk (tA s r) (tA s r) (nzOf s) [] tD) = true := by
  cases s <;> decide

omit [Host] in
/-- **`memcpy`'s length with `r < 4`**, `8 r`, as the stores of rows `0` to `2` compute it. -/
theorem len_st (s : Bool) : [1, 2, 3].all (fun r => affS (tA s r) (nzOf s) len0 == some (false, 8 * r) &&
    affS (tA s r) (nzOf s) len2 == some (false, 8 * r)) = true := by
  cases s <;> decide

omit [Host] in
theorem σS_keys : ∀ q ∈ σS, q.1 = 113 ∨ q.1 = 114 := by decide

/-- The tail's readings kept by `σS` and the empty edge. -/
theorem rd_of {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) :
    readsOk (tA s (a.n - c)) (tA s (a.n - c)) (nzOf s) σS tD = true ∧
      readsOk (tA s (a.n - c)) (tA s (a.n - c)) (nzOf s) [] tD = true := by
  have := List.all_eq_true.mp (rd_st s) (a.n - c) (List.mem_range.mpr (by have := ht.2.2.2.1; omega))
  simpa only [Bool.and_eq_true] using this

/-- **`memcpy`'s length with `r < 4`** for rows `0` to `2`. -/
theorem len02_eval (h : QuadPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) (hcn : c < a.n) (hnc : a.n < c + 4) :
    len0.eval E = BitVec.ofNat 64 (8 * (a.n - c)) ∧ len2.eval E = BitVec.ofNat 64 (8 * (a.n - c)) := by
  have := List.all_eq_true.mp (len_st s) (a.n - c) (by simp; omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  subst hE
  have hnz := nzOf_ok (E := E) (ht.nz h)
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  rw [aff_eval ht.reads hnz hc32 this.1, aff_eval ht.reads hnz hc32 this.2]
  simp [Aff.val]

/-- **`memcpy`'s length with `r < 4`** for row `3`, a shift. -/
theorem len4_eval {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) (hnc : a.n < c + 4) :
    len4.eval E = BitVec.ofNat 64 (8 * (a.n - c)) := by
  have h114 := (ht.reads 114 _ rfl).2
  simp only [Aff.val, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h114
  show BinOp.apply .shl .W64 (E.vars 114) (BitVec.ofNat 64 3) = _
  rw [shl64 _ 3 (by decide), hE, h114, Nat.min_eq_left (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The outputs with `r < 4`** (`c1181 s false`): the `memcpy` of row `0`'s first half. -/
theorem c1181n_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1181 s false) (P1181 S a m0 s false) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) cs (c1181 s false).i (c1181 s false).S = some lv)
    (hchk : lv.all (fun lf => retB (c1181 s false) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (c1181 s false) 0 σS len0 [] [] (List.range 8) lf)) = true) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 0 g) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl, hbig, -⟩ := hA.p
  have hnc : a.n < c + 4 := by simp at hbig; omega
  refine st_step hp hmc hSm h hS (big := false) rfl rfl hA hw hchk ht hcn (fun h => absurd h (by decide))
    (fun _ => hnc) (hrows.toP _) hl (by simp; omega) (fun _ => ⟨by decide, rfl, by decide,
      fun h => absurd h (by decide), σS_keys, (rd_of ht).1, ?_⟩)
    fun hn => absurd (List.mem_range.mpr (by omega)) hn
  simpa using (len02_eval h ht rfl hcn hnc).1

/-- **The outputs with `r ≥ 4`** (`c1181 s true`): with `r = 4` the four first halves stored whole
and the group's end, with `r > 4` row `0`'s first half stored whole and the `memcpy` of its second. -/
theorem c1181b_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1181 s true) (P1181 S a m0 s true) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) cs (c1181 s true).i (c1181 s true).S = some lv)
    (hchk : lv.all (fun lf => retB (c1181 s true) lf.stop && (Dead s [4, 5, 6, 7] lf.conds ||
      stLive s (c1181 s true) 1 σS (.var 78) [4] [0, 1, 2, 3] [5, 6, 7] lf)) = true) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 1 g) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl, hbig, hch⟩ := hA.p
  have hc4 : c + 4 ≤ a.n := hbig.mp rfl
  have hnc := ht.2.2.2.1
  refine st_step hp hmc hSm h hS (big := true) rfl rfl hA hw hchk ht hcn (fun _ => ⟨hc4, hch rfl⟩)
    (fun h => absurd h (by decide)) (hrows.toP _) hl (by simp; omega) (fun hn => ⟨by decide, rfl,
      by decide, fun _ => by simp at hn; omega, σS_keys, (rd_of ht).1, ?_⟩) fun hn => ?_
  · have h1 : 1 % 2 = 1 := rfl
    simp only [List.mem_singleton] at hn
    rw [(len_eval ht rfl).2, h1, show 8 * min (a.n - c - 4) 4 = 8 * (a.n - (c + 4 * 1)) by omega]
  · simp at hn
    refine ⟨by decide, fun _ => by omega, fun j _ hj => by simp; omega, fun j hj => by simp at hj; omega,
      fun _ => rfl⟩

/-- **A store's cut with `r < 4`** (`cS s k`, `k` even): the `memcpy` of row `k / 2 + 1`'s first half
(`k < 6`), or the group's end (`k = 6`). -/
theorem cSe_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 0) (hk6 : kk ≤ 6)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (POut S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code (jumpTable code) cs (cS s kk).i (cS s kk).S = some lv) {k' : Nat}
    {len : Sym} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cS s kk) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS s kk) k' [] len Rn [] Re lf)) = true)
    (hRn : kk < 6 → Rn = [] ∧ k' = kk + 2) (hRn6 : kk = 6 → Rn = List.range 8)
    (hRe : kk < 6 → Re = List.range 8) (hRe6 : kk = 6 → Re = [])
    (hlen : kk < 6 → ∀ {g' : Nat → BitVec 64} {d : MachineData} {i c : Nat} {E : Env},
      TailG S a m0 s g' d i c → E.vars = g' → c < a.n → a.n < c + 4 →
      len.eval E = BitVec.ofNat 64 (8 * (a.n - c))) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, hev, -, hrows, hl⟩ := hA.p
  obtain ⟨hcn, hnc⟩ := hev hk2
  refine st_step hp hmc hSm h hS (big := false) (by simp [cS, hk2]) (by simp [cS, hk2]) hA hw hchk ht hcn
    (fun h => absurd h (by decide)) (fun _ => hnc) hrows hl (by simp; omega) (fun hn => ?_) fun hn => ?_
  · rcases Nat.lt_or_ge kk 6 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      refine ⟨by omega, by omega, by simp; omega, fun h => absurd h (by decide),
        fun q hq => absurd hq (by simp), (rd_of ht).2, ?_⟩
      rw [show c + 4 * ((kk + 2) % 2) = c by omega]
      exact hlen h6 ht rfl hcn hnc
    · exact absurd (List.mem_range.mpr (by omega)) (hRn6 (by omega) ▸ hn)
  · rcases Nat.lt_or_ge kk 6 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 6 := by omega
      exact ⟨le_rfl, fun h => absurd h (by decide), fun j h1 h2 => absurd h2 (by omega),
        fun j hj => absurd hj (by simp), fun h => absurd rfl h⟩

/-- **A store's cut with `r > 4`** (`cS s k`, `k` odd): row `k / 2 + 1`'s first half stored whole and
the `memcpy` of its second (`k < 7`), or the group's end (`k = 7`). -/
theorem cSo_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 1) (hk7 : kk ≤ 7)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (POut S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code (jumpTable code) cs (cS s kk).i (cS s kk).S = some lv) {k' : Nat}
    {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cS s kk) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS s kk) k' [] (.var 78) Rn [] Re lf)) = true)
    (hRn : kk < 7 → Rn = [] ∧ k' = kk + 2) (hRn7 : kk = 7 → Rn = List.range 8)
    (hRe : kk < 7 → Re = List.range 8) (hRe7 : kk = 7 → Re = []) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, -, hodd, hrows, hl⟩ := hA.p
  obtain ⟨hc4, hch⟩ := hodd hk2
  have hnc := ht.2.2.2.1
  refine st_step hp hmc hSm h hS (big := true) (by simp [cS, hk2, blkRs_eq]) (by simp [cS, hk2]) hA hw
    hchk ht (by omega) (fun _ => ⟨by omega, hch⟩) (fun h => absurd h (by decide)) hrows hl
    (by simp; omega) (fun hn => ?_) fun hn => ?_
  · rcases Nat.lt_or_ge kk 7 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      refine ⟨by omega, by omega, ⟨fun _ => by omega, fun _ => rfl⟩, fun _ => hc4,
        fun q hq => absurd hq (by simp), (rd_of ht).2, ?_⟩
      rw [(len_eval ht rfl).2, show (kk + 2) % 2 = 1 by omega,
        show 8 * min (a.n - c - 4) 4 = 8 * (a.n - (c + 4 * 1)) by omega]
    · exact absurd (List.mem_range.mpr (by omega)) (hRn7 (by omega) ▸ hn)
  · rcases Nat.lt_or_ge kk 7 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 7 := by omega
      exact ⟨le_rfl, fun h => absurd h (by decide), fun j h1 h2 => absurd h2 (by omega),
        fun j hj => absurd hj (by simp), fun h => absurd rfl h⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
