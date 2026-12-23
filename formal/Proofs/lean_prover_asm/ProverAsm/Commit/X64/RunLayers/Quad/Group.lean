module

public import ProverAsm.Commit.X64.RunLayers.Quad.LoopKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's head (`c193`)

`w193`'s leaves: five panics (`chunks_exact`'s counters), the inner loop's head `c306` with
lane `0` next when `n ≥ 8`, else the tail `c229`, each with or without a source. With a source the
leaf takes the group's source rows from the frame and moves the frame's to the next group's.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w193 := run code (jumpTable code) cuts c193.i c193.S

/-- `x` less `n`. -/
def subN (x : Nat) : Sym := .bin .sub .W64 (.var x) nS

/-- `x`, `n` words on. -/
def plusN (x : Sym) : Sym := .bin .add .W64 x nS8

/-- The edge into the inner loop or the tail without a source: RAX and RCX what they hold. -/
def σ193n : List (Nat × Sym) :=
  [(40, subN 40), (47, .lit 0), (58, .lit 0), (59, .load 4 128 8), (60, .load 4 248 8)]

/-- The edge into the inner loop or the tail with a source: the group's source rows, the next
group's. -/
def σ193s : List (Nat × Sym) :=
  [(40, subN 40), (47, plusN (.var 46)), (50, subN 50), (51, subN 51), (52, subN 52), (53, subN 53),
    (58, .lit 0), (59, .load 4 600 8), (60, .load 4 608 8), (61, .load 4 592 8), (62, .load 4 600 8),
    (63, .load 4 608 8), (72, plusN (.load 4 592 8)), (73, plusN (.load 4 600 8)),
    (74, plusN (.load 4 608 8))]

theorem e193_229n : edgeOkF 18 σ193n c193 (c229 false) 13 w193.S1 [(4, 0, 680)] = true := by
  decide +kernel
theorem e193_306n : edgeOkF 18 σ193n c193 (c306 false) 13 w193.S2 [(4, 0, 680)] = true := by
  decide +kernel
theorem e193_306s : edgeOkF 18 σ193s c193 (c306 true) 13 w193.S7 [(4, 0, 680)] = true := by
  decide +kernel
theorem e193_229s : edgeOkF 18 σ193s c193 (c229 true) 13 w193.S8 [(4, 0, 680)] = true := by
  decide +kernel
theorem c193_306n : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193n [] c193 (c306 false)) = true := by decide
theorem c193_306s : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193s [] c193 (c306 true)) = true := by decide
theorem c193_229n : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193n [] c193 (c229 false)) = true := by
  decide
theorem c193_229s : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193s [] c193 (c229 true)) = true := by
  decide

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

omit [Host] in
/-- `x`, `n` words on. -/
theorem eval_plusN [Kraken.Labels] {E : Env} (h56 : E.vars 56 = BitVec.ofNat 64 a.n) (x : Sym) :
    (plusN x).eval E = x.eval E + BitVec.ofNat 64 (8 * a.n) := by
  show BinOp.apply .add .W64 (x.eval E) (BinOp.apply .mul .W64 (E.vars 56) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, h56, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The cuts `c193`'s walk reaches, below the measure `M`. -/
def After193 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨
    (∃ s g, At2 k m0 48 (OutB S a m0) (HB a) (c306 s) (P306 S a m0 s) g st ∧ μLane 1 a g < M) ∨
    (∃ s g, At2 k m0 48 (OutB S a m0) (HB a) (c229 s) (P229 S a m0 s) g st ∧ μLane 5 a g < M)

set_option maxHeartbeats 1000000 in
/-- **A group's head**: lane `0` next, at the inner loop's head or the tail's. -/
theorem c193_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g st) :
    Eventually (step1 Host.exe) (After193 k S a m0 (grpM a g 0)) st := by
  obtain ⟨hq, i, hi, ⟨h41, h42, h43, h44, h45, hsrc⟩, hrows⟩ := hA.p
  obtain ⟨⟨hb0, hG⟩, -, -, h56, hn0⟩ := id hq
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hR := rs13_R (B := c193.toCut) rfl hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  let E := c193.envAt k g st.data
  have hRE : E.regions = R13 a m0 ++ [] := hR.trans (List.append_nil _).symm
  have hR4 : E.regions[4]? = some (fBase 680 m0, 680) := by rw [hRE]; rfl
  have hscr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := [(4, 0, 680)]) (by decide)
  have hlim : ∀ x, InLim E [(4, 0, 680)] x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inr (hscr x hx)
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After193 k S a m0 (grpM a g 0)) st' := fun hw hl _ _ hm hpc hrsp =>
    (su_stop hp hA hR4 hm hw hl hpc hrsp).mono fun _ h => .inl (.inr h)
  have hlt : ∀ g' : Nat → BitVec 64, g' 41 = g 41 → g' 58 = BitVec.ofNat 64 0 → ∀ k' ≤ 5,
      0 < k' → μLane k' a g' < grpM a g 0 := fun g' e41 e58 k' hk hk0 => by
    unfold μLane
    rw [e58, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
    exact grpM_same e41 hk0 (by unfold Wq; omega)
  -- the source's tests: a row's pointer is zero only without a source
  have hnone : (g 46 = 0) → a.src = none := fun h0 => by
    revert hsrc
    cases hs : a.src with
    | none => intro; rfl
    | some q =>
      obtain ⟨p, len⟩ := q
      rintro ⟨h46, -⟩
      exact absurd (h46.symm.trans h0) (srow_ne h hs hi (by simp) hn0)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w193
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1482 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP1454 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1454 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1454 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1454 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the tail, no source
    obtain ⟨c0, c1, -⟩ := hc
    have hn8 := (ult_ofNat h56 hnw (by decide) _ c0).mpr rfl
    have hs := hnone ((and_zero _ c1).mpr rfl)
    have h46 : g 46 = 0 := (and_zero _ c1).mpr rfl
    refine .done _ (.inr (.inr ⟨false, Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc e193_229n hlim
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c193_229n hx)) rfl rfl rfl
      (fun j hj => gOf_below hj (by decide)) fun hb' _ => ⟨⟨hq.of_low hb' (fun j hj =>
        gOf_below hj (by decide)) rfl rfl, i, hi, 0, by omega, by omega, ?_,
        rows_of_scr h hA.wf hm (writes_of_edgeOkF e193_229n) hscr hrows⟩,
        hlt (gOf σ193n E) rfl rfl 5 (by decide) (by decide)⟩)⟩))
    unfold LaneG
    rw [hs]
    exact ⟨h41, h42, h43, h44, h45, rfl, rfl, h46, rfl⟩
  · -- the inner loop, no source
    obtain ⟨c0, c1, -⟩ := hc
    have hn8 := (ult_ofNat h56 hnw (by decide) _ c0).not.mpr (by simp)
    have hs := hnone ((and_zero _ c1).mpr rfl)
    have h46 : g 46 = 0 := (and_zero _ c1).mpr rfl
    refine .done _ (.inr (.inl ⟨false, Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc e193_306n hlim
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c193_306n hx)) rfl rfl rfl
      (fun j hj => gOf_below hj (by decide)) fun hb' _ => ⟨⟨hq.of_low hb' (fun j hj =>
        gOf_below hj (by decide)) rfl rfl, i, hi, 0, by omega, ?_,
        rows_of_scr h hA.wf hm (writes_of_edgeOkF e193_306n) hscr hrows⟩,
        hlt (gOf σ193n E) rfl rfl 1 (by decide) (by decide)⟩)⟩))
    unfold LaneG
    rw [hs]
    exact ⟨h41, h42, h43, h44, h45, rfl, rfl, h46, rfl⟩
  all_goals
    obtain ⟨c0, -, -, -, -, c5, -⟩ := hc
    have h46 : g 46 ≠ 0 := fun h0 => absurd ((and_zero _ c5).mp h0) (by simp)
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hs : a.src with
      | none => rw [hs] at hsrc; exact absurd hsrc h46
      | some q => exact ⟨q.1, q.2, rfl⟩
    rw [hs] at hsrc
    obtain ⟨e46, hfr⟩ := hsrc
    have e56 : E.vars 56 = BitVec.ofNat 64 a.n := h56
    have hld : ∀ s, 1 ≤ s → s < 4 → (Sym.load 4 (584 + 8 * s) 8).eval E = a.shape.srow p s i :=
      fun s h1 h4 => frame_load hR4 (hfr s h1 h4)
    have hlane : LaneG a (gOf σ193s E) true i 0 := by
      unfold LaneG
      rw [hs]
      refine ⟨h41, h42, h43, h44, h45, rfl, rfl, e46, ?_, hld 1 (by omega) (by omega),
        hld 2 (by omega) (by omega), hld 3 (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · show (plusN (.var 46)).eval E = _
        rw [eval_plusN e56, show (Sym.var 46).eval E = g 46 from rfl, e46, ← QuadArgs.shape_n, Shape.srow_succ]
      · show (plusN (.load 4 592 8)).eval E = _
        rw [eval_plusN e56, hld 1 (by omega) (by omega), ← QuadArgs.shape_n, Shape.srow_succ]
      · show (plusN (.load 4 600 8)).eval E = _
        rw [eval_plusN e56, hld 2 (by omega) (by omega), ← QuadArgs.shape_n, Shape.srow_succ]
      · show (plusN (.load 4 608 8)).eval E = _
        rw [eval_plusN e56, hld 3 (by omega) (by omega), ← QuadArgs.shape_n, Shape.srow_succ]
      · exact (hld 2 (by omega) (by omega)).trans (by simp)
      · exact (hld 3 (by omega) (by omega)).trans (by simp)
    have hlow : ∀ j < 32, gOf σ193s E j = g j := fun j hj => gOf_below hj (by decide)
  · -- the inner loop, a source
    have c0' : CmpOp.apply .ult .W64 (g 56) (BitVec.ofNat 64 8) = false := by
      have : (!CmpOp.apply .ult .W64 (g 56) (BitVec.ofNat 64 8)) = true := c0
      simpa using this
    have hn8 := (ult_ofNat h56 hnw (by decide) _ c0').not.mpr (by simp)
    refine .done _ (.inr (.inl ⟨true, Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc e193_306s hlim
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c193_306s hx)) rfl rfl rfl
      (fun j hj => hlow j (by omega)) fun hb' _ => ⟨⟨hq.of_low hb' hlow rfl rfl, i, hi, 0, by omega,
        hlane, rows_of_scr h hA.wf hm (writes_of_edgeOkF e193_306s) hscr hrows⟩,
        hlt (gOf σ193s E) rfl rfl 1 (by decide) (by decide)⟩)⟩))
  · -- the tail, a source
    have c0' : CmpOp.apply .ult .W64 (g 56) (BitVec.ofNat 64 8) = true := by
      have : (!CmpOp.apply .ult .W64 (g 56) (BitVec.ofNat 64 8)) = false := c0
      simpa using this
    have hn8 := (ult_ofNat h56 hnw (by decide) _ c0').mpr rfl
    refine .done _ (.inr (.inr ⟨true, Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc e193_229s hlim
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c193_229s hx)) rfl rfl rfl
      (fun j hj => hlow j (by omega)) fun hb' _ => ⟨⟨hq.of_low hb' hlow rfl rfl, i, hi, 0,
        by omega, by omega, hlane, rows_of_scr h hA.wf hm (writes_of_edgeOkF e193_229s) hscr hrows⟩,
        hlt (gOf σ193s E) rfl rfl 5 (by decide) (by decide)⟩)⟩))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
