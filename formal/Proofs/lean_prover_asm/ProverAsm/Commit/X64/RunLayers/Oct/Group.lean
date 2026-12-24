module

public import ProverAsm.Commit.X64.RunLayers.Oct.LoopKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's head (`c302`) and end (`c287`)

`w302`'s leaves: nine panics (`chunks_exact`'s counters), the inner loop's head `c492` with lane `0`
next when `n ≥ 8`, else the tail's head `c367`, each with or without a source. With a source the
leaf takes the group's source rows from the frame and moves the frame's to the next group's.
`w287`: the next group's head `c302`, its rows `n` words on, or the return's block `c2940`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w302 := run code (jumpTable code) cuts c302.i c302.S
sym_walk w287n := run code (jumpTable code) cuts (c287 false).i (c287 false).S
sym_walk w287s := run code (jumpTable code) cuts (c287 true).i (c287 true).S

/-- The edge into a group's lanes without a source: the first counter less `n`, lane `0`, no next
source row. -/
def σLn : List (Nat × Sym) := [(58, subN 58), (76, .lit 0), (93, .lit 0)]

/-- The edge into a group's lanes with a source: the counters less `n`, lane `0`, the source's rows
`6` and `7` at lane `0`, the group's source rows from the frame, the next group's. -/
def σLs : List (Nat × Sym) :=
  [(58, subN 58), (68, subN 68), (69, subN 69), (70, subN 70), (71, subN 71), (72, subN 72),
    (73, subN 73), (74, subN 74), (75, subN 75), (76, .lit 0), (77, .load 4 880 8),
    (78, .load 4 888 8)] ++
    (List.range 7).map (fun j => (79 + j, Sym.load 4 (840 + 8 * j) 8)) ++
    (List.range 7).map (fun j => (86 + j, plusN (Sym.load 4 (840 + 8 * j) 8))) ++
    [(93, plusN (.var 59))]

/-- The edge to the next group: its index, its source row `0`, its rows `n` words on. -/
def σNext : List (Nat × Sym) :=
  [(57, .bin .add .W64 (.var 57) (.lit 1)), (59, .var 93)] ++
    [60, 61, 62, 63, 64, 65, 66, 67].map fun j =>
      (j, .bin .add .W64 (.bin .mul .W64 nnS (.lit 8)) (.var j))

theorem e302_367n : edgeOkF 18 σLn c302 (c367 false) 14 w302.S1 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e302_492n : edgeOkF 18 σLn c302 (c492 false) 14 w302.S2 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e302_492s : edgeOkF 18 σLs c302 (c492 true) 14 w302.S11 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e302_367s : edgeOkF 18 σLs c302 (c367 true) 14 w302.S12 [(4, 0, 1384)] = true := by
  decide +kernel
theorem c302_367n : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLn [] c302 (c367 false)) = true := by
  decide
theorem c302_492n : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLn [] c302 (c492 false)) = true := by
  decide
theorem c302_492s : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLs [] c302 (c492 true)) = true := by
  decide
theorem c302_367s : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLs [] c302 (c367 true)) = true := by
  decide

theorem e287n_2940 : edgeOkF 18 [] (c287 false) c2940 14 w287n.S0 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e287n_302 : edgeOkF 18 σNext (c287 false) c302 14 w287n.S0 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e287s_2940 : edgeOkF 18 [] (c287 true) c2940 14 w287s.S0 [(4, 0, 1384)] = true := by
  decide +kernel
theorem e287s_302 : edgeOkF 18 σNext (c287 true) c302 14 w287s.S0 [(4, 0, 1384)] = true := by
  decide +kernel
theorem c287n_2940 : ((c287 false).dirty ++ [(4, 0, 1384)]).all (covered [] [] (c287 false) c2940) =
    true := by decide
theorem c287n_302 : ((c287 false).dirty ++ [(4, 0, 1384)]).all (covered σNext [] (c287 false) c302) =
    true := by decide
theorem c287s_2940 : ((c287 true).dirty ++ [(4, 0, 1384)]).all (covered [] [] (c287 true) c2940) =
    true := by decide
theorem c287s_302 : ((c287 true).dirty ++ [(4, 0, 1384)]).all (covered σNext [] (c287 true) c302) =
    true := by decide

/-- What `σLs` sets. -/
theorem svLs : sv σLs 76 = .lit 0 ∧ sv σLs 93 = plusN (.var 59) ∧ sv σLs 77 = .load 4 880 8 ∧
    sv σLs 78 = .load 4 888 8 ∧ ∀ j < 7, sv σLs (79 + j) = .load 4 (840 + 8 * j) 8 ∧
      sv σLs (86 + j) = plusN (.load 4 (840 + 8 * j) 8) := by decide

/-- What `σNext` sets. -/
theorem svNext : sv σNext 57 = .bin .add .W64 (.var 57) (.lit 1) ∧ sv σNext 59 = .var 93 ∧
    ∀ j < 8, sv σNext (60 + j) = .bin .add .W64 (.bin .mul .W64 nnS (.lit 8)) (.var (60 + j)) := by
  decide

/-- The next group's source rows the group's end finds in the frame, from its cut's words. -/
theorem w287_src : ∀ j < 7, ∀ u < 8,
    findWrite 4 (840 + 8 * j + u) (w287s.S0.mem ++ w287s.S0.known) = some (.var (86 + j), u) := by
  decide

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- Drops a leaf's measure into its cut's facts. -/
theorem At2.split' {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {Q : (Nat → BitVec 64) → Prop} {st : MachineState}
    (h : ∃ g, At2 k m0 48 Out H B (fun g d => P g d ∧ Q g) g st) :
    ∃ g, At2 k m0 48 Out H B P g st ∧ Q g := by
  obtain ⟨g, hA⟩ := h
  exact ⟨g, ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1⟩, hA.p.2⟩

/-- The cuts `c302`'s walk reaches, below the measure `M`. -/
def After302 (k S : Nat) (a : OctArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨
    (∃ s g, At2 k m0 48 (OutB S a m0) (HB a) (c492 s) (P492 S a m0 s) g st ∧ μLane 1 a g < M) ∨
    (∃ s g, At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st ∧ μLane 15 a g < M)

set_option maxHeartbeats 1000000 in
/-- **A group's head**: lane `0` next, at the inner loop's head or the tail's. -/
theorem c302_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c302 (P302 S a m0) g st) :
    Eventually (step1 Host.exe) (After302 k S a m0 (μ a g 0)) st := by
  obtain ⟨hPS, i, hi, ⟨h57, hrow, hsrc⟩, hrows⟩ := hA.p
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, -, -, -, hen⟩ := id hPS
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hn0 : 0 < a.n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hen
  have hR := su_R h (B := c302.toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := c302.envAt k g st.data
  have hR4 : E.regions[4]? = some (fBase 1384 m0, 1384) := by
    show (c302.regions g)[4]? = _
    rw [hR]
    rfl
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After302 k S a m0 (μ a g 0)) st' := fun hw hl _ _ hm hpc hrsp =>
    (su_stop hp hA hR4 hm hw hl hpc hrsp).mono fun _ h => .inl (.inr h)
  have hlt : ∀ g' : Nat → BitVec 64, g' 57 = g 57 → g' 76 = BitVec.ofNat 64 0 → ∀ k' ≤ 15,
      0 < k' → μLane k' a g' < μ a g 0 := fun g' e57 e76 k' hk hk0 => by
    unfold μLane
    rw [e76, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
    exact μ_same e57 hk0 (by unfold Wo; omega)
  have hrow' : ∀ σ : List (Nat × Sym), (∀ q ∈ σ, q.1 < 60 ∨ 68 ≤ q.1) →
      ∀ j < 8, gOf σ E (60 + j) = a.shape.row j i := fun σ hσ j hj =>
    (gOf_not_mem fun q hq => by have := hσ q hq; omega).trans (hrow j hj)
  have hPS' : ∀ σ : List (Nat × Sym), (∀ q ∈ σ, 58 ≤ q.1) → ∀ d', OctBase S a m0 d' →
      PS S a m0 (gOf σ E) d' := fun σ hσ d' hd =>
    hPS.of_low (fun x hx => gOf_below (m := 58) (by omega) hσ) hd
  have hscr : ∀ {σ : List (Nat × Sym)} {B : Cut2} {Sy : SState} {st' : MachineState},
      edgeOkF 18 σ c302 B 14 Sy [(4, 0, 1384)] = true → Match E Sy st'.data →
      a.shape.Rows m0.dmem st'.data.dmem i 0 := fun hok hm =>
    rows_of_scr h hA.wf hm (writes_of_edgeOkF hok)
      (fun x hx => scr_of_inLim h hS (by show (c302.regions g)[0]? = _; rw [hR]; rfl) (.inl hR4)
        (by decide) hx) hrows
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w302
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP2998 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP2960 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the tail, no source
    obtain ⟨c0, c1, -⟩ := hc
    have hn8 := (ult_ofNat h47 hnw (by decide) _ c0).mpr rfl
    have h59 : g 59 = 0 := (and_zero _ c1).mpr rfl
    have hs := src_none_of h hi hn0 (x := g 59)
      (fun p len hs => by rw [hs] at hsrc; exact hsrc.1) h59
    refine .done _ (.inr (.inr ⟨false, ?_⟩))
    exact At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e302_367n (by decide) c302_367n rfl rfl rfl
        (fun j hj => gOf_below hj (by decide)) fun hb' _ => ⟨⟨hPS' σLn (by decide) _ hb', i, hi, 0,
          by omega, by omega, ⟨h57, hrow' σLn (by decide), rfl, by rw [hs]; exact ⟨rfl, h59, rfl⟩⟩,
          hscr e302_367n hm⟩, hlt (gOf σLn E) (gOf_below (m := 58) (by omega) (by decide)) rfl 15 (by decide) (by decide)⟩)
  · -- the inner loop, no source
    obtain ⟨c0, c1, -⟩ := hc
    have hn8 := (ult_ofNat h47 hnw (by decide) _ c0).not.mpr (by simp)
    have h59 : g 59 = 0 := (and_zero _ c1).mpr rfl
    have hs := src_none_of h hi hn0 (x := g 59)
      (fun p len hs => by rw [hs] at hsrc; exact hsrc.1) h59
    refine .done _ (.inr (.inl ⟨false, ?_⟩))
    exact At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e302_492n (by decide) c302_492n rfl rfl rfl
        (fun j hj => gOf_below hj (by decide)) fun hb' _ => ⟨⟨hPS' σLn (by decide) _ hb', i, hi, 0,
          by omega, ⟨h57, hrow' σLn (by decide), rfl, by rw [hs]; exact ⟨rfl, h59, rfl⟩⟩,
          fun p len hs' => (by rw [hs] at hs'; cases hs'), hscr e302_492n hm⟩,
          hlt (gOf σLn E) (gOf_below (m := 58) (by omega) (by decide)) rfl 1 (by decide) (by decide)⟩)
  all_goals
    obtain ⟨c0, -, -, -, -, -, -, -, -, c9, -⟩ := hc
    have h59 : g 59 ≠ 0 := fun h0 => absurd ((and_zero _ c9).mp h0) (by simp)
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hs : a.src with
      | none => rw [hs] at hsrc; exact absurd hsrc h59
      | some q => exact ⟨q.1, q.2, rfl⟩
    rw [hs] at hsrc
    obtain ⟨e59, hfr⟩ := hsrc
    have e47 : E.vars 47 = BitVec.ofNat 64 a.n := h47
    have hld : ∀ s, 1 ≤ s → s < 8 → (Sym.load 4 (832 + 8 * s) 8).eval E = a.shape.srow p s i :=
      fun s h1 h8 => frame_load hR4 (hfr s h1 h8)
    have hlane : LaneG a (gOf σLs E) true i 0 := by
      refine ⟨h57, hrow' σLs (by decide), by show (sv σLs 76).eval E = _; rw [svLs.1]; rfl, ?_⟩
      rw [hs]
      refine ⟨rfl, (gOf_not_mem (by decide)).trans e59, ?_, fun j hj => ⟨?_, ?_⟩⟩
      · show (sv σLs 93).eval E = _
        rw [svLs.2.1, eval_plusN e47, show (Sym.var 59).eval E = g 59 from rfl, e59,
          ← OctArgs.shape_n, Shape.srow_succ]
      · show (sv σLs (79 + j)).eval E = _
        rw [((svLs.2.2.2.2) j hj).1, show 840 + 8 * j = 832 + 8 * (j + 1) by omega]
        exact hld _ (by omega) (by omega)
      · show (sv σLs (86 + j)).eval E = _
        rw [((svLs.2.2.2.2) j hj).2, eval_plusN e47, show 840 + 8 * j = 832 + 8 * (j + 1) by omega,
          hld _ (by omega) (by omega), ← OctArgs.shape_n, Shape.srow_succ]
    have hsl : SrcLane a (gOf σLs E) i 0 := fun p' len' hs' => by
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
      refine ⟨?_, ?_⟩
      · show (sv σLs 77).eval E = _
        rw [svLs.2.2.1]
        exact (hld 6 (by omega) (by omega)).trans (by simp)
      · show (sv σLs 78).eval E = _
        rw [svLs.2.2.2.1]
        exact (hld 7 (by omega) (by omega)).trans (by simp)
    have hlow : ∀ j < 58, gOf σLs E j = g j := fun j hj => gOf_below hj (by decide)
    have e76 : gOf σLs E 76 = BitVec.ofNat 64 0 := by
      show (sv σLs 76).eval E = _
      rw [svLs.1]
      rfl
  · -- the inner loop, a source
    have c0' : CmpOp.apply .ult .W64 (g 47) (BitVec.ofNat 64 8) = false := by
      have : (!CmpOp.apply .ult .W64 (g 47) (BitVec.ofNat 64 8)) = true := c0
      simpa using this
    have hn8 := (ult_ofNat h47 hnw (by decide) _ c0').not.mpr (by simp)
    refine .done _ (.inr (.inl ⟨true, ?_⟩))
    exact At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e302_492s (by decide) c302_492s rfl rfl rfl
        (fun j hj => hlow j (by omega)) fun hb' _ => ⟨⟨hPS' σLs (by decide) _ hb', i, hi, 0,
          by omega, hlane, hsl, hscr e302_492s hm⟩, hlt _ (hlow 57 (by omega)) e76 1 (by decide) (by decide)⟩)
  · -- the tail, a source
    have c0' : CmpOp.apply .ult .W64 (g 47) (BitVec.ofNat 64 8) = true := by
      have : (!CmpOp.apply .ult .W64 (g 47) (BitVec.ofNat 64 8)) = false := c0
      simpa using this
    have hn8 := (ult_ofNat h47 hnw (by decide) _ c0').mpr rfl
    refine .done _ (.inr (.inr ⟨true, ?_⟩))
    exact At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e302_367s (by decide) c302_367s rfl rfl rfl
        (fun j hj => hlow j (by omega)) fun hb' _ => ⟨⟨hPS' σLs (by decide) _ hb', i, hi, 0,
          by omega, by omega, hlane, hscr e302_367s hm⟩, hlt _ (hlow 57 (by omega)) e76 15 (by decide) (by decide)⟩)

/-- The cuts `c287`'s walk reaches, below the measure `M`. -/
def After287 (k S : Nat) (a : OctArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c302 (P302 S a m0) g st ∧ μ a g 0 < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c2940 (P2940 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **A group's end**: the next group's head, or with every group done the return's block. -/
theorem c287_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After287 k S a m0 (μ a g (Wo a - 2))) st := by
  obtain ⟨hPS, i, hi, ⟨h57, hrow, -, hsrc⟩, hrows⟩ := hA.p
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, -⟩ := id hPS
  have hew : a.e < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hR := su_R h (B := (c287 s).toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := (c287 s).envAt k g st.data
  have hR4 : E.regions[4]? = some (fBase 1384 m0, 1384) := by
    show ((c287 s).regions g)[4]? = _
    rw [hR]
    rfl
  have e47 : E.vars 47 = BitVec.ofNat 64 a.n := h47
  have hi1 : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) := by
    rw [← BitVec.ofNat_add]
  have he1 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1)) (g 48) = true ↔
      i + 1 = a.e := by
    rw [eq64, add64, h57, h48, hi1, beq_iff_eq]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hew] at this
    · intro he
      rw [he]
  have h57' : gOf σNext E 57 = BitVec.ofNat 64 (i + 1) := by
    show (sv σNext 57).eval E = _
    rw [svNext.1]
    show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1) = _
    rw [add64, h57, hi1]
  have hnext : ∀ j < 8, gOf σNext E (60 + j) = a.shape.row j (i + 1) := fun j hj => by
    have he : gOf σNext E (60 + j) =
        BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 47) (BitVec.ofNat 64 8)) (g (60 + j)) := by
      show (sv σNext (60 + j)).eval E = _
      rw [svNext.2.2 j hj]
      rfl
    rw [he, add64, mul64, e47, hrow j hj, ← BitVec.ofNat_mul, BitVec.add_comm, Nat.mul_comm,
      ← OctArgs.shape_n, Shape.row_succ]
  have hscr : ∀ {B : Cut2} {σ : List (Nat × Sym)} {Sy : SState} {st' : MachineState},
      edgeOkF 18 σ (c287 s) B 14 Sy [(4, 0, 1384)] = true → Match E Sy st'.data →
      a.shape.Rows m0.dmem st'.data.dmem (i + 1) 0 := fun hok hm =>
    rows_of_scr h hA.wf hm (writes_of_edgeOkF hok)
      (fun x hx => scr_of_inLim h hS (by show ((c287 s).regions g)[0]? = _; rw [hR]; rfl) (.inl hR4)
        (by decide) hx) hrows
  have hPS' : ∀ d', OctBase S a m0 d' → PS S a m0 (gOf σNext E) d' := fun d' hd =>
    hPS.of_low (fun x hx => gOf_below (m := 57) (by omega) (by decide)) hd
  have hfin : ∀ {Sy : SState} {st' : MachineState},
      edgeOkF 18 [] (c287 s) c2940 14 Sy [(4, 0, 1384)] = true →
      ((c287 s).dirty ++ [(4, 0, 1384)]).all (covered [] [] (c287 s) c2940) = true →
      Match E Sy st'.data → st'.pc = Host.addrOf (k + c2940.i) → i + 1 = a.e →
      Eventually (step1 Host.exe) (After287 k S a m0 (μ a g (Wo a - 2))) st' :=
    fun hok hcov hm hpc he => .done _ (.inr (to_lp0 h hS hA hR hb0 hG hm hpc hok (by decide) hcov rfl
      rfl rfl (fun _ _ => rfl) fun hb' _ => ⟨⟨hb', hG⟩,
        he ▸ hscr hok hm⟩))
  have hlt : ∀ g' : Nat → BitVec 64, g' 57 = BitVec.ofNat 64 (i + 1) → μ a g' 0 < μ a g (Wo a - 2) :=
    fun g' e57 => μ_next h57 e57 hi hew _ _
  cases s with
  | false =>
    have h93 : g 93 = 0 := by
      revert hsrc
      cases a.src with
      | none => exact fun h => h.2.2
      | some q => exact fun h => absurd h.1 (by decide)
    have hs : a.src = none := by
      revert hsrc
      cases hs : a.src with
      | none => exact fun _ => rfl
      | some q => exact fun h => absurd h.1 (by decide)
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w287n ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => hfin e287n_2940 c287n_2940 hm hpc (he1.mp hc.1),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    have hne : i + 1 ≠ a.e := fun he => by
      have c0 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1)) (g 48) =
        false := hc.1
      rw [he1.mpr he] at c0
      cases c0
    refine .done _ (.inl (At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e287n_302 (by decide) c287n_302
      rfl rfl rfl (fun j hj => gOf_below hj (by decide)) fun hb' _ =>
        ⟨⟨hPS' _ hb', i + 1, by omega, ⟨h57', hnext, ?_⟩, hscr e287n_302 hm⟩, hlt _ h57'⟩)))
    rw [hs]
    show (sv σNext 59).eval E = _
    rw [svNext.2.1]
    exact h93
  | true =>
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      revert hsrc
      cases hs : a.src with
      | none => exact fun h => absurd h.1 (by decide)
      | some q => exact fun _ => ⟨q.1, q.2, rfl⟩
    rw [hs] at hsrc
    obtain ⟨-, -, h93, hsr⟩ := hsrc
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w287s ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => hfin e287s_2940 c287s_2940 hm hpc (he1.mp hc.1),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    have hne : i + 1 ≠ a.e := fun he => by
      have c0 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1)) (g 48) =
        false := hc.1
      rw [he1.mpr he] at c0
      cases c0
    refine .done _ (.inl (At2.split' (to_lp0 h hS hA hR hb0 hG hm hpc e287s_302 (by decide) c287s_302
      rfl rfl rfl (fun j hj => gOf_below hj (by decide)) fun hb' _ =>
        ⟨⟨hPS' _ hb', i + 1, by omega, ⟨h57', hnext, ?_⟩, hscr e287s_302 hm⟩, hlt _ h57'⟩)))
    rw [hs]
    refine ⟨by show (sv σNext 59).eval E = _; rw [svNext.2.1]; exact h93, fun t h1 h8 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
    rw [show 832 + 8 * (j + 1) = 840 + 8 * j by omega,
      word_known hm hR4 (o := 840 + 8 * j) (by omega) (w287_src j (by omega))]
    exact congrArg BitVec.toNat (hsr j (by omega)).2

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
