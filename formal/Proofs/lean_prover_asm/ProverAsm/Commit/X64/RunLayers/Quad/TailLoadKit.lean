module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailInv

/-!
# The radix-4 closure: a group's last lanes, the loads' step

The loads' cuts (`c269`, `cL s k`) and their walks: each leaf is refuted for the cut's counts, or
calls `memcpy` for the next half-row into `cL s k'` (`to_cL`), or reaches the schedule's inputs
`c1043` (`to_1043`, `P1043`: the eight half-rows as the input's, lanes below `n`). `ld_step`: a load's
walk, its leaves checked by one Boolean (`ldLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **The schedule's inputs** (`c1043`): the eight half-rows the input's, lanes below `n`. -/
def P1043 [Host] (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 120 g (halfL 8)

/-- Row `j`'s ghost: the source's rows with a source, the block's without. -/
def rowV (s : Bool) (j : Nat) : Nat := if s then [46, 61, 62, 63].getD j 0 else 42 + j

/-- Row `b`'s chunk at lane `c + 4`. -/
def a84 (b : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.bin .add .W64 (.var 58) (.lit 4)) (.lit 8))

/-- The region of row `j`'s first half at lane `c`: the source's with a source. -/
def ldReg (s : Bool) (j : Nat) : Nat := (if s then 17 else 13) + j

/-- **The leaves of a load's walk** handled: the `memcpy` of the next half-row into `cL s k'`, its
tests refuting the counts `Rn`, the regions of the cut `A` inherited; or the schedule's inputs
`c1043`, refuting `Re`. -/
def ldLive (s : Bool) (A : Cut2) (k' : Nat) (σN σE : List (Nat × Sym)) (src len : Sym)
    (Rn Re : List Nat) (lf : Leaf) : Bool :=
  (lf.stop == .call "memcpy" (cL s k').i && Dead s Rn lf.conds &&
      callOk2 σN [] [] A (cL s k') A.rs.length lf.S frL bufL [] &&
      (A.dirty ++ frL ++ bufL).all (covered σN (exOf [] []) A (cL s k')) &&
      lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (.ptr 4 40) &&
      lf.S.reg .rsi == some src && lf.S.reg .rdx == some len &&
      (List.range 4).all fun t => (List.range 8).all fun u =>
        findWrite 4 (40 + 8 * t + u) lf.S.mem == some (.lit 0, u)) ||
  (lf.stop == .at (c1043 s).i && Dead s Re lf.conds && edgeOkF 18 σE A (c1043 s) 13 lf.S frL &&
      (frD ++ frL).all (covered σE [] A (c1043 s)))

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

omit [Host] in
/-- Row `j`'s ghost is the row the closure reads. -/
theorem rowV_eq {g : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c) {j : Nat}
    (hj : j < 4) : g (rowV s j) = inRow a j i := by
  cases s with
  | false =>
    obtain ⟨hs, -⟩ := hL.src_false
    obtain ⟨-, h42, h43, h44, h45, -⟩ := hL
    unfold rowV inRow
    rw [hs]
    interval_cases j
    exacts [h42, h43, h44, h45]
  | true =>
    obtain ⟨p, len, hs, h46, -, h61, h62, h63, -⟩ := hL.src_true
    unfold rowV inRow
    rw [hs]
    interval_cases j
    exacts [h46, h61, h62, h63]

omit [Host] in
theorem a84_eval [Kraken.Labels] {E : Env} {b c : Nat} {x : BitVec 64} (hb : E.vars b = x)
    (h58 : E.vars 58 = BitVec.ofNat 64 c) : (a84 b).eval E = x + BitVec.ofNat 64 (8 * (c + 4)) := by
  show BinOp.apply .add .W64 (E.vars b)
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 58) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, add64, hb, h58, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The source's row known nonzero.** -/
theorem TailG.nz (h : QuadPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : s = true → g 46 ≠ 0 := fun hs => by
  subst hs
  obtain ⟨⟨-, -, -, -, hn0⟩, hi, -, -, hL, -⟩ := ht
  obtain ⟨p, len, hs, h46, -⟩ := hL.src_true
  rw [h46]
  exact srow_ne h hs hi (by simp) hn0

/-- No byte of the block is outer memory's stack part. -/
theorem blk_not_out (h : QuadPre S a m0) (hS : 800 ≤ S) {x : BitVec 64}
    (hx : InRange a.blk (8 * a.be) x) : ¬Out 680 S m0 x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo
  rw [inRange_iff (blk_nw h)] at hx
  rw [out_iff hS0 hS]
  omega

/-- No byte of the source's block is outer memory's stack part. -/
theorem src_not_out (h : QuadPre S a m0) (hS : 800 ≤ S) {p : BitVec 64} {len : Nat}
    (hs : a.src = some (p, len)) {x : BitVec 64} (hx : InRange (a.shape.srcBlk p) (8 * a.be) x) :
    ¬Out 680 S m0 x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hsnw, hso, -, -⟩ := src_facts h hs
  have hg := frame_geom 680 (m0 := m0) (by omega)
  rw [inRange_iff hsnw] at hx
  rw [out_iff hS0 hS]
  omega

/-- A byte of row `j`'s chunk of `32` bytes at lane `c` is in the block. -/
theorem chunk_blk (h : QuadPre S a m0) {i c j : Nat} (hi : i < a.q) (hj : j < 4) (hc : c + 4 ≤ a.n)
    {u : Nat} (hu : u < 32) :
    InRange a.blk (8 * a.be) (a.shape.row j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u) := by
  have hnw := blk_nw h
  have hin := a.shape.chunk_in (w := 4) hi (by simpa using hj) (by simpa using hc) (by decide)
  simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
  rw [Shape.row_chunk, addr_add, inRange_iff hnw]
  simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk]
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the source's row `j`'s chunk at lane `c` is in the source's block. -/
theorem chunk_src (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len))
    {i c j : Nat} (hi : i < a.q) (hj : j < 4) (hc : c + 4 ≤ a.n) {u : Nat} (hu : u < 32) :
    InRange (a.shape.srcBlk p) (8 * a.be)
      (a.shape.srow p j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u) := by
  obtain ⟨hsnw, -⟩ := src_facts h hs
  have hin := a.shape.chunk_in (w := 4) hi (by simpa using hj) (by simpa using hc) (by decide)
  simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin hsnw
  rw [Shape.srow_chunk, addr_add, inRange_iff hsnw]
  simp only [QuadArgs.shape_q, QuadArgs.shape_n]
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The regions of a cut with the rows' first halves at lane `c`**: none is outer memory, its
dirty chunks are the block's. -/
theorem ld_regs (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hBrs : A.rs = rs13 ++ ldX s)
    (hR : A.regions g = R13 a m0 ++ (ldX s).map fun p => (g p.1, p.2)) {i c : Nat} (hi : i < a.q)
    (hc : c + 4 ≤ a.n) (hL : LaneG a g s i c) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 u)) ∧
    (∀ j < 4, (A.envAt k g d).regions[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32)) ∧
    (∀ j < 4, (A.envAt k g d).regions[ldReg s j]? = some (inRow a j i + BitVec.ofNat 64 (8 * c), 32)) := by
  have hreg : ∀ j, (A.regions g)[13 + j]? = (ldX s)[j]?.map fun p => (g p.1, p.2) :=
    regions_hi (B := A.toCut) hBrs (m := 13) rfl g
  have hblk : ∀ j < 4, (A.regions g)[13 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) :=
    fun j hj => by
      rw [hreg, ← hch j hj]
      cases s <;> interval_cases j <;> rfl
  have hsr : ∀ p len, a.src = some (p, len) → s = true → ∀ j < 4,
      (A.regions g)[17 + j]? = some (a.shape.srow p j i + BitVec.ofNat 64 (8 * c), 32) :=
    fun p len hs hs1 j hj => by
      subst hs1
      obtain ⟨p', len', hs', hsr⟩ := hsrc rfl
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
      rw [show 17 + j = 13 + (4 + j) by omega, hreg, ← hsr j hj]
      interval_cases j <;> rfl
  refine ⟨fun r b n hr u hu hx => ?_, hblk, fun j hj => ?_⟩
  · by_cases hr13 : r < 13
    · rw [R_get hR (by simp [R13, R10]; omega)] at hr
      exact R_outB h hS R13_ok hr hu (.inl hx)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr13)
      have hj : j < (ldX s).length := by
        rw [hreg] at hr
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hr
        cases hr
      by_cases hj4 : j < 4
      · rw [hblk j hj4] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact blk_not_out h hS (chunk_blk h hi hj4 hc hu) hx
      · cases s with
        | false => simp [ldX] at hj; omega
        | true =>
          obtain ⟨p, len, hs, -⟩ := hsrc rfl
          have hj' : j - 4 < 4 := by simp [ldX] at hj; omega
          rw [show 13 + j = 17 + (j - 4) by omega, hsr p len hs rfl _ hj'] at hr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          exact src_not_out h hS hs (chunk_src h hs hi hj' hc hu) hx
  · show (A.regions g)[ldReg s j]? = _
    unfold ldReg inRow
    cases s with
    | false =>
      rw [hL.src_false.1]
      exact hblk j hj
    | true =>
      obtain ⟨p, len, hs, -⟩ := hL.src_true
      rw [hs]
      exact hsr p len hs rfl j hj

/-- **A cut with the rows' first halves at lane `c` after a call**: its new regions, aliases and
bounds. -/
theorem bld_facts (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) {s : Bool} (hBrs : B.rs = rs13 ++ ldX s)
    (hBal : B.aliases = cellAl ++ ldY s) (hBbd : B.bounds = bnds)
    (hro13 : ∀ r < 13, r ≠ 0 → r ≠ 4 → r ∈ B.ro) (hborn : B.born = [13, 14, 15, 16])
    (hro : B.ro = roB ++ (if s then [17, 18, 19, 20] else [])) (hlow : ∀ j < 29, g2 j = g j)
    (hG : G11 a m0 g) (hb2 : QuadBase S a m0 d2) (hk : Kept m0.dmem d2.dmem) {i c : Nat}
    (hi : i < a.q) (hc : c + 4 ≤ a.n) (hL : LaneG a g2 s i c) (hch : ChunkG a g2 i c)
    (hsrc : s = true → SrcG a g2 i c) :
    Fresh2 m0 d2 (OutB S a m0) B g2 13 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hG2 := G11_of hG hlow
  have hR2 := rsX_R (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
  refine ⟨fresh_ld h hS hk hBrs hR2 hro13 hborn hro hi hc hch hsrc, fun q hq => ?_,
    by rw [hBbd]; exact bnds_ok h hS ((base_of hR2 4).trans rfl) ((base_of hR2 3).trans rfl)⟩
  rw [hBal] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact cellAl_ok h hR2 hb2.2 q hq
  · exact al_ld hBrs hL id hch hsrc q hq

/-- **A load's leaf calls `memcpy` for half-row `k'`** into the buffer, on to `cL s k'`. -/
theorem to_cL {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S) (h : QuadPre S a m0)
    (hS : 800 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {s : Bool} {k' : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hb : QuadBase S a m0 st.data) {L : List (Nat × Nat)}
    (hR : A.regions g = R13 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" (cL s k').i)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A (cL s k') A.rs.length Sy frL bufL [] = true)
    (hcov : (A.dirty ++ frL ++ bufL).all (covered σ (exOf [] []) A (cL s k')) = true)
    (hk : ∀ q ∈ σ, 120 ≤ q.1)
    (hB : ∀ d2 : MachineData, QuadBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σ (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2)).toNat < q.2))
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 40))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) Sy.mem = some (.lit 0, u))
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hk8 : k' < 8)
    (hev : k' % 2 = 0 → c < a.n ∧ a.n < c + 4)
    (hodd : k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c))
    (hlanes : LanesG a.shape m0.dmem i c a.n 120 (gOf σ (A.envAt k g st.data)) (halfL k'))
    (hsrc : src.eval (A.envAt k g st.data) = inRow a (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hpos : c + 4 * (k' % 2) < a.n) (hle : a.n ≤ c + 4 * (k' % 2) + 4) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k')
      (PL S a m0 s k') g' st' ∧ g' 41 = g 41) st1 := by
  let E := A.envAt k g st.data
  have hRE : E.regions = R13 a m0 ++ L.map fun p => (g p.1, p.2) := hR
  have hscr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hlow : ∀ j < 120, gOf σ E j = g j := fun j hj => gOf_below hj hk
  refine (ld_call hmc hSm h hS hA hb (by rw [hR]; rfl) hnout hd hm hpc rfl hok hscr
    (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) hB hrsp hrdi hrsi hrdx hzw
    (Q := fun g' d => PL S a m0 s k' g' d ∧ g' 41 = g 41)
    (j := k' / 2) (l := c + 4 * (k' % 2)) (r := a.n - (c + 4 * (k' % 2))) ht.2.1 (by omega) hrows
    (by omega) (by omega) (by omega) (by omega) hsrc hlen fun d2 hb2 hrows2 hbuf => ?_).mono
    fun _ hs => Lone.At2.split hs
  refine ⟨⟨i, c, ht.keep rfl hk hb2, hev, fun h1 => ?_, hrows2, hlanes, fun t ht4 htn => ?_⟩,
    hlow 41 (by omega)⟩
  · obtain ⟨h2, hch, hsr⟩ := hodd h1
    exact ⟨h2, hch.keep rfl hk, fun hs => (hsr hs).keep rfl hk⟩
  · rw [hbuf t (by omega)]

/-- **A load's leaf into the schedule's inputs** `c1043`. -/
theorem to_1043 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {s : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hb : QuadBase S a m0 st.data) (hG : G11 a m0 g) {L : List (Nat × Nat)}
    (hR : A.regions g = R13 a m0 ++ L.map fun p => (g p.1, p.2))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c1043 s).i)) {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A (c1043 s) 13 Sy frL = true)
    (hcov : (frD ++ frL).all (covered σ [] A (c1043 s)) = true) (hk : ∀ q ∈ σ, 120 ≤ q.1)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hcn : c < a.n) (hlanes : LanesG a.shape m0.dmem i c a.n 120 (gOf σ (A.envAt k g st.data)) (halfL 8)) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1043 s) (P1043 S a m0 s) g' st' ∧ g' 41 = g 41 := by
  let E := A.envAt k g st.data
  have hRE : E.regions = R13 a m0 ++ L.map fun p => (g p.1, p.2) := hR
  have hscr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hlow : ∀ j < 120, gOf σ E j = g j := fun j hj => gOf_below hj hk
  have hcov' : ∀ x, InLim E (A.dirty ++ frL) x →
      InLim ((c1043 s).envAt k (gOf σ E) st'.data) (c1043 s).dirty x ∨ InRange a.blk (8 * a.be) x :=
    fun x hx => by
      rcases inLim_append.mp hx with hx | hx
      · rcases hd x hx with hx | hx
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inl hx)))
        · exact .inr hx
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inr hx)))
  exact Lone.At2.split (to_lp0 h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx)) hcov' rfl rfl
    rfl (fun j hj => hlow j (by omega)) (Q := fun g' d => P1043 S a m0 s g' d ∧ g' 41 = g 41)
    fun hb' _ => ⟨⟨i, c, ht.keep rfl hk hb', hcn,
      rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows, hlanes⟩, hlow 41 (by omega)⟩)

/-- What a load's step reaches. -/
def AfterL (k S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (k' : Nat)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k') (PL S a m0 s k') g' st ∧ g' 41 = g 41) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1043 s) (P1043 S a m0 s) g' st ∧ g' 41 = g 41)

/-- **A load's walk**: its leaves refuted for the counts `R`, or `ldLive`'s: the `memcpy` of the next
half-row (the counts past `Rn`, `hN`'s facts) or the schedule's inputs (the counts past `Re`, `hE`'s). -/
theorem ld_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {cs : List Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) cs A.i A.S = some lv) {R : List Nat} {k' : Nat}
    {σN σE : List (Nat × Sym)} {src len : Sym} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB A lf.stop &&
      (Dead s R lf.conds || ldLive s A k' σN σE src len Rn Re lf)) = true)
    (hb : QuadBase S a m0 st.data) (hG : G11 a m0 g) {L : List (Nat × Nat)}
    (hR : A.regions g = R13 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hr : a.n - c ∈ R) (hkN : ∀ q ∈ σN, 120 ≤ q.1) (hkE : ∀ q ∈ σE, 120 ≤ q.1)
    (hB : a.n - c ∉ Rn → ∀ d2 : MachineData, QuadBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σN (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2)).toNat < q.2))
    (hN : a.n - c ∉ Rn → k' < 8 ∧ (k' % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
      (k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
      LanesG a.shape m0.dmem i c a.n 120 (gOf σN (A.envAt k g st.data)) (halfL k') ∧
      src.eval (A.envAt k g st.data) = inRow a (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))) ∧
      len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))) ∧
      c + 4 * (k' % 2) < a.n ∧ a.n ≤ c + 4 * (k' % 2) + 4)
    (hE : a.n - c ∉ Re → c < a.n ∧
      LanesG a.shape m0.dmem i c a.n 120 (gOf σE (A.envAt k g st.data)) (halfL 8)) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' g) st := by
  have hv := ht.reads
  have hnz := ht.nz h
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  have hd' : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R13 a m0) h hS rfl rfl
      (E := A.envAt k g st.data) hR (lim := frD) (by decide) x hx)) .inl
  refine At2.walkT hp hA hw (dead := fun lf => Dead s R lf.conds) hchk
    (fun lf _ hdd => unreached (A := tA) hdd hr hv hnz hc32) fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, Dead s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := tA) hdd hr' hv hnz hc32 hcs
  unfold ldLive at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hl
  rcases hl with ⟨hst, hdn, hok, hcov, hrsp, hrdi, hrsi, hrdx, hz⟩ | ⟨hst, hde, hok, hcov⟩
  · rw [hst] at hpc
    obtain ⟨hk8, hev, hodd, hlanes, hsrc, hlen, hpos, hle⟩ := hN (hnot hdn)
    refine (to_cL hmc hSm h hS hA hb hR hnout hd' hm hpc hok (List.all_eq_true.mpr hcov) hkN
      (hB (hnot hdn)) hrsp hrdi hrsi hrdx (fun t ht u hu => hz t ht u hu) ht hrows hk8 hev hodd
      hlanes hsrc hlen hpos hle).mono fun _ h => .inl h
  · rw [hst] at hpc
    obtain ⟨hcn, hlanes⟩ := hE (hnot hde)
    exact .done _ (.inr (to_1043 h hS hA hb hG hR hd hm hpc hok (List.all_eq_true.mpr hcov) hkE ht
      hrows hcn hlanes))

/-! ## The loads' cuts -/

/-- `memcpy`'s length, `8 min(r, 4)` (`76`) or `8 min(r - 4, 4)` (`78`), from the readings. -/
theorem len_eval {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) :
    (Sym.var 76).eval E = BitVec.ofNat 64 (8 * min (a.n - c) 4) ∧
      (Sym.var 78).eval E = BitVec.ofNat 64 (8 * min (a.n - c - 4) 4) := by
  have hv := ht.reads
  refine ⟨?_, ?_⟩
  · show E.vars 76 = _
    rw [hE, (hv 76 _ rfl).2]
    simp [Aff.val]
  · show E.vars 78 = _
    rw [hE, (hv 78 _ rfl).2]
    simp [Aff.val]

/-- A loads' cut with `R13`'s regions: their facts for `ld_step`. -/
theorem regs13 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2} (hrs : A.rs = rs13)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g) :
    A.regions g = R13 a m0 ++ ([] : List (Nat × Nat)).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 u)) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 680 m0, 680) := by
  have hR := rs13_R (B := A.toCut) hrs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  refine ⟨by rw [hR]; rfl, fun r b n hr u hu hx => R_outB h hS R13_ok (by rw [← hR]; exact hr) hu (.inl hx),
    by show (A.regions g)[4]? = _; rw [hR]; rfl⟩

/-- A loads' cut with the rows' first halves at lane `c`: their facts for `ld_step`. -/
theorem regsX (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2} {s : Bool} (hrs : A.rs = rs13 ++ ldX s)
    (hdir : A.dirty = blkD) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g)
    {i c : Nat} (hi : i < a.q) (hc : c + 4 ≤ a.n) (hL : LaneG a g s i c) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    A.regions g = R13 a m0 ++ (ldX s).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 680 S m0 (b + BitVec.ofNat 64 u)) ∧
    (∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 680 m0, 680) ∧
    (∀ j < 4, (A.envAt k g st.data).regions[ldReg s j]? =
      some (inRow a j i + BitVec.ofNat 64 (8 * c), 32)) := by
  have hR := rsX_R (B := A.toCut) hrs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  obtain ⟨hnout, hblk, hld⟩ := ld_regs (k := k) (d := st.data) h hS hrs hR hi hc hL hch hsrc
  refine ⟨hR, hnout, fun x hx => ?_, by show (A.regions g)[4]? = _; rw [hR]; rfl, hld⟩
  rw [hdir, blkD, inLim_append] at hx
  refine hx.imp id fun ⟨q, hq, b, n, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have key : ∀ j < 4, q = (13 + j, 0, 32) → InRange a.blk (8 * a.be) x := fun j hj hqj => by
    subst hqj
    rw [hblk j hj] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have := chunk_blk h hi hj hc (u := x.toNat - (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat)
      (by simp only at h1 h2; omega)
    rwa [show a.shape.row j i + BitVec.ofNat 64 (8 * c) +
        BitVec.ofNat 64 (x.toNat - (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat) = x by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := x.isLt
      simp only at h1 h2
      omega] at this
  rcases hq with rfl | rfl | rfl | rfl
  exacts [key 0 (by decide) rfl, key 1 (by decide) rfl, key 2 (by decide) rfl, key 3 (by decide) rfl]

/-- **A load's walk from `cL s k`, `k` even** (`r < 4`): half-row `k` from the buffer, `k + 1` past
`n`; then the `memcpy` of half-row `k + 2` (`k < 6`) or the schedule's inputs (`k = 6`). -/
theorem cLe_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 0) (hk6 : kk ≤ 6)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code (jumpTable code) cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      ldLive s (cL s kk) k' σ σ (a8 (rowV s (kk / 2 + 1))) (.var 76) Rn Re lf)) = true)
    (hRn : kk < 6 → Rn = [] ∧ k' = kk + 2) (hRn6 : kk = 6 → Rn = List.range 8 ∧ k' = 8)
    (hRe : kk < 6 → Re = List.range 8) (hRe6 : kk = 6 → Re = [])
    (hhalf : halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 0), (0, kk / 2, 1)])
    (hsv : ∀ t < 4, sv σ (gh 120 0 (kk / 2) 0 t) = .load 4 (40 + 8 * t) 8)
    (hkσ : ∀ q ∈ σ, 120 + 4 * kk ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, hev, -, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hcn, hnc⟩ := hev hk2
  obtain ⟨⟨hb, hG⟩, -⟩ := ht.1
  have hrs : (cL s kk).rs = rs13 := by simp [cL, hk2]
  obtain ⟨hR, hnout, hR4⟩ := regs13 h hS hrs hA hG
  have hdir : (cL s kk).dirty = frD := by simp [cL, hk2]
  obtain ⟨-, -, -, -, -, h58, -⟩ := ht.2.2.2.2.1
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 120 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  -- the half-rows `0 … kk + 1`
  have hl2 : LanesG a.shape m0.dmem i c a.n 120 (gOf σ E) (halfL (kk + 2)) := by
    rw [hhalf, show [(0, kk / 2, 0), (0, kk / 2, 1)] =
      [(0, kk / 2, 0)] ++ [(0, kk / 2, 1)] from rfl, ← List.append_assoc]
    refine lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) ?_) (lanes_pad (by simp; omega))
    have := lanes_buf (m0 := m0) (a := a) (E := E) (g' := gOf σ E) (k := kk) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step hp hmc hSm h hS hA hw hchk hb hG hR hnout (fun x hx => .inl (hdir ▸ hx)) ht hrows
    (by simp; omega) hσ hσ ?_ ?_ ?_
  · intro hn d2 hb2 _
    rcases Nat.lt_or_ge kk 6 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have hl13 : (cL s kk).rs.length = 13 := by simp only [cL, hk2]; rfl
      rw [hl13]
      exact b13_facts h hS hA (by simp [cL, hk2]) (by simp [cL, hk2]) rfl
        (fun j hj => gOf_below (by omega) hσ) hG hb2
    · obtain ⟨rfl, -⟩ := hRn6 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 6 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 0 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨h76, -⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun _ => ⟨hcn, hnc⟩, fun h1 => absurd h1 (by omega), hl2, ?_, ?_, by omega, by omega⟩
      · rw [e2, e3, Nat.mul_zero, Nat.add_zero]
        exact a8_eval (c := c) (rowV_eq ht.2.2.2.2.1 (by omega)) h58
      · rw [e2, h76]
        congr 2
        omega
    · obtain ⟨rfl, -⟩ := hRn6 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 6 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 6 := by omega
      exact ⟨hcn, hl2⟩

/-- **A load's walk from `cL s k`, `k` odd** (`r > 4`): half-row `k` from the buffer; then the next
row's first half loaded whole and the `memcpy` of its second (`k < 7`), or the schedule's inputs
(`k = 7`). -/
theorem cLo_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 1) (hk7 : kk ≤ 7)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code (jumpTable code) cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      ldLive s (cL s kk) k' σ σ (a84 (rowV s (kk / 2 + 1))) (.var 78) Rn Re lf)) = true)
    (hRn : kk < 7 → Rn = [] ∧ k' = kk + 2) (hRn7 : kk = 7 → Rn = List.range 8 ∧ k' = 8)
    (hRe : kk < 7 → Re = List.range 8) (hRe7 : kk = 7 → Re = [])
    (hhalf : kk < 7 → halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 1), (0, kk / 2 + 1, 0)])
    (hhalf7 : kk = 7 → halfL 8 = halfL 7 ++ [(0, 3, 1)])
    (hsv : ∀ t < 4, sv σ (gh 120 0 (kk / 2) 1 t) = .load 4 (40 + 8 * t) 8)
    (hsw : kk < 7 → ∀ t < 4, sv σ (gh 120 0 (kk / 2 + 1) 0 t) = .load (ldReg s (kk / 2 + 1)) (8 * t) 8)
    (hkσ : ∀ q ∈ σ, 120 + 4 * kk ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' g) st := by
  obtain ⟨i, c, ht, -, hodd, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hc4, hch, hsrc⟩ := hodd hk2
  obtain ⟨⟨hb, hG⟩, -⟩ := ht.1
  have hnc := ht.2.2.2.1
  have hrs : (cL s kk).rs = rs13 ++ ldX s := by simp [cL, hk2, ldRs_eq]
  obtain ⟨hR, hnout, hd, hR4, hld⟩ := regsX (k := k) (st := st) h hS hrs (by simp [cL, hk2]) hA hG
    ht.2.1 (by omega) ht.2.2.2.2.1 hch hsrc
  obtain ⟨-, -, -, -, -, h58, -⟩ := ht.2.2.2.2.1
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 120 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R13 a m0) h hS rfl rfl
      (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  have hb1 : ∀ t < 4, c + 4 * 1 + t < a.n →
      kg (gOf σ E) (gh 120 0 (kk / 2) 1 t) = a.shape.val m0.dmem i (c + 4 * 1 + t) 0 (kk / 2) := by
    have := lanes_buf (m0 := m0) (a := a) (E := E) (g' := gOf σ E) (k := kk) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step hp hmc hSm h hS hA hw hchk hb hG hR hnout hd ht hrows
    (by simp; omega) hσ hσ ?_ ?_ ?_
  · intro hn d2 hb2 hk
    rcases Nat.lt_or_ge kk 7 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 1 := by omega
      have hlow : ∀ j < 120, gOf σ E j = g j := fun j hj => gOf_below hj hσ
      refine ⟨fresh2_none (by simp only [cL, e2, hk2, ↓reduceIte]; exact le_rfl), ?_⟩
      exact (bld_facts h hS hA (by simp [cL, e2, ldRs_eq]) (by simp [cL, e2, ldAl_eq]) rfl
        (by simp only [cL, e2, ↓reduceIte]; cases s <;> decide) (by simp [cL, e2])
        (by cases s <;> simp [cL, e2, ldRo])
        (fun j hj => hlow j (by omega)) hG hb2 hk ht.2.1 (by omega)
        (ht.2.2.2.2.1.of_eq fun j hj => hlow j (by omega)) (hch.keep rfl hσ)
        (fun hs => (hsrc hs).keep rfl hσ)).2
    · obtain ⟨rfl, -⟩ := hRn7 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 7 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 1 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨-, h78⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => ⟨hc4, hch, hsrc⟩, ?_, ?_, ?_, by omega,
        by omega⟩
      · rw [hhalf h6, show [(0, kk / 2, 1), (0, kk / 2 + 1, 0)] =
          [(0, kk / 2, 1)] ++ [(0, kk / 2 + 1, 0)] from rfl, ← List.append_assoc]
        exact lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1)
          (lanes_whole (E := E) (j := kk / 2 + 1) ht.2.1 (by omega) hrows hsame (hld _ (by omega))
            fun t ht => show (sv σ _).eval E = _ by rw [hsw h6 t ht])
      · rw [e2, e3, Nat.mul_one]
        exact a84_eval (c := c) (rowV_eq ht.2.2.2.2.1 (by omega)) h58
      · rw [e2, h78]
        congr 2
        omega
    · obtain ⟨rfl, -⟩ := hRn7 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 7 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 7 := by omega
      exact ⟨by omega, by rw [hhalf7 rfl]; exact lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1⟩

/-- **The first whole load's walk** (`c269`, `r ≥ 4`): with `r = 4` the schedule's inputs, the
first halves loaded whole and the second past `n`; with `r > 4` row `0`'s first half loaded whole
and the `memcpy` of its second. -/
theorem c269_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c269 s) (P269 S a m0 s) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code (jumpTable code) cs (c269 s).i (c269 s).S = some lv)
    {σN σE : List (Nat × Sym)}
    (hchk : lv.all (fun lf => retB (c269 s) lf.stop && (Dead s [4, 5, 6, 7] lf.conds ||
      ldLive s (c269 s) 1 σN σE (a84 (rowV s 0)) (.var 78) [0, 1, 2, 3, 4] [0, 1, 2, 3, 5, 6, 7] lf)) =
        true)
    (hsN : ∀ t < 4, sv σN (gh 120 0 0 0 t) = .load (ldReg s 0) (8 * t) 8)
    (hsE : ∀ j < 4, ∀ t < 4, sv σE (gh 120 0 j 0 t) = .load (ldReg s j) (8 * t) 8)
    (hkN : ∀ q ∈ σN, 120 ≤ q.1) (hkE : ∀ q ∈ σE, 120 ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s 1 g) st := by
  obtain ⟨i, c, ht, hc4, hch, hsrc, hrows⟩ := hA.p
  obtain ⟨⟨hb, hG⟩, -⟩ := ht.1
  have hnc := ht.2.2.2.1
  obtain ⟨hR, hnout, hd, hR4, hld⟩ := regsX (k := k) (st := st) h hS (ldRs_eq s) rfl hA hG
    ht.2.1 hc4 ht.2.2.2.2.1 hch hsrc
  obtain ⟨-, -, -, -, -, h58, -⟩ := ht.2.2.2.2.1
  let E := (c269 s).envAt k g st.data
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R13 a m0) h hS rfl rfl
      (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  refine ld_step hp hmc hSm h hS hA hw hchk hb hG hR hnout hd ht hrows
    (by simp; omega) hkN hkE ?_ ?_ ?_
  · intro hn d2 hb2 hk
    have hlow : ∀ j < 120, gOf σN E j = g j := fun j hj => gOf_below hj hkN
    exact ⟨fresh2_none (by cases s <;> decide), (bld_facts h hS hA (ldRs_eq s) (ldAl_eq s) rfl
      (by cases s <;> decide) rfl (by cases s <;> rfl) (fun j hj => hlow j (by omega)) hG hb2 hk ht.2.1
      hc4 (ht.2.2.2.2.1.of_eq fun j hj => hlow j (by omega)) (hch.keep rfl hkN)
      (fun hs => (hsrc hs).keep rfl hkN)).2⟩
  · intro hn
    obtain ⟨-, h78⟩ := len_eval ht (E := E) rfl
    refine ⟨by decide, fun h0 => absurd h0 (by decide), fun _ => ⟨by simp at hn; omega, hch, hsrc⟩, ?_, ?_, ?_,
      by simp at hn; omega, by omega⟩
    · rw [show halfL 1 = [] ++ [(0, 0, 0)] from rfl]
      exact lanes_snoc (fun e he => absurd he (List.not_mem_nil))
        (lanes_whole (E := E) ht.2.1 (by decide) hrows hsame (hld 0 (by decide)) fun t ht =>
          show (sv σN _).eval E = _ by rw [hsN t ht])
    · exact a84_eval (c := c) (rowV_eq ht.2.2.2.2.1 (j := 0) (by decide)) h58
    · rw [h78]
      congr 2
      omega
  · intro hn
    have h4 : a.n = c + 4 := by simp at hn; omega
    refine ⟨by omega, fun e he t ht4 hl => ?_⟩
    simp only [halfL, List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · have := lanes_whole (g' := gOf σE E) (E := E) (j := m / 2) ht.2.1 (by omega) hrows hsame
        (hld _ (by omega)) (fun t ht => show (sv σE _).eval E = _ by rw [hsE _ (by omega) t ht]) t ht4
      simp only [hm2] at hl ⊢
      exact this (by omega)
    · simp only [hm2] at hl
      omega

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
