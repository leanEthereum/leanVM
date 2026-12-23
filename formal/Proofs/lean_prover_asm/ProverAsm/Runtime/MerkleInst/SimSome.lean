module

public import ProverAsm.Runtime.MerkleInst.Model

/-!
# The simulation: a step of a task the claim holds

`sim_some`: a claim's step of a task it holds mid-absorb (a climb or an arrival) represents the
model's step of that task (`Ctx.advStep`). `holder_of_run`, `fresh_of_run`: what a run says of a task
that is begun or at its first step.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## The simulation -/

section Sim

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {first : Nat} {fa : DataMem → BitVec 64}

/-- In a run, a task neither at a first step nor done holds a group: about to climb it, or to
arrive with it. -/
theorem holder_of_run {x : Conf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {t : Nat} (h0 : ¬ AtStart (x.2 t))
    (hd : x.2 t ≠ .done) : ∃ s g, φ s g = .held t ∨ φ s g = .climbed t := by
  have hlt : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hd (hR.outside t h)
  have hB : B t = true := by
    cases hb : B t
    · exact absurd ⟨_, _, hR.fresh t hlt hb⟩ h0
    · rfl
  rcases hR.inv.done t rfl hB with ⟨s, g, hh⟩ | h
  · refine ⟨s, g, ?_⟩
    cases hφ : φ s g with
    | pend => rw [hφ] at hh; exact hh.elim
    | held t' => rw [hφ] at hh; simp only [GS.Holds] at hh; subst hh; exact .inl rfl
    | climbed t' => rw [hφ] at hh; simp only [GS.Holds] at hh; subst hh; exact .inr rfl
    | arr => rw [hφ] at hh; exact hh.elim
  · exact absurd h hd

/-- In a run, a task at a first step is not begun. -/
theorem fresh_of_run {x : Conf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {t : Nat} (hlt : t < cx.G0) (h0 : AtStart (x.2 t)) :
    x.2 t = .start (t * 2 ^ cx.sh.b) (cx.rows t) := by
  have hB : B t = false := by
    cases hb : B t
    · rfl
    · exfalso
      obtain ⟨_, _, h0⟩ := h0
      rcases hR.inv.done t rfl hb with ⟨s, g, hh⟩ | hd
      · cases hφ : φ s g with
        | pend => rw [hφ] at hh; exact hh
        | held t' =>
          rw [hφ] at hh; simp only [GS.Holds] at hh; subst hh
          rw [hR.inv.held s g _ hφ] at h0; cases h0
        | climbed t' =>
          rw [hφ] at hh; simp only [GS.Holds] at hh; subst hh
          rw [hR.inv.climbed s g _ hφ] at h0; cases h0
        | arr => rw [hφ] at hh; exact hh
      · rw [hd] at h0; cases h0
  exact hR.fresh t hlt hB

/-- **A step of a task the claim holds.** -/
theorem sim_some (hL : Layout p base uptr N cut Arena Free) {c : Claim} {t : Nat} {d : DataMem}
    {ls : Claim → MLoc} {x : Conf} {pc : AbsorbPc}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) (hc : ls c t = some pc)
    (hfree : ∀ c', c' ≠ c → ls c' t = none) :
    Rep cx p base uptr N cut d0 Arena Free first
      (liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls)) (cx.advStep t x) := by
  have e : liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls) =
      ((memStep cx base uptr N cut pc d).1,
        fun c' ↦ if c' = c then setLoc (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') := by
    simp [liftStep, cstep, hc]
  rw [e]
  have hR0 := hR
  obtain ⟨hM, -, -, -, hLoc, B0, C, B, φ, hRun⟩ := hR
  obtain ⟨ht, hpc, hns⟩ := hLoc.1 c t pc hc
  have hI := hRun.inv
  have hN : x.1.numLeaves = N := hM.numLeaves_eq
  have hN2 : N = 2 ^ cx.sh.h := hN.symm.trans hI.numLeaves
  obtain ⟨B', φ', hRun'⟩ := hRun.step t
  have h0 : ¬ AtStart (x.2 t) := by rw [hpc]; exact hns
  have hns' := memStep_not_start (cx := cx) (base := base) (uptr := uptr) (N := N) (cut := cut) pc d
  by_cases hd : pc = .done
  · subst hd
    have hx : cx.advStep t x = x := Ctx.advStep_done hpc
    have hls : (fun c' ↦ if c' = c then setLoc (ls c) t (some (memStep cx base uptr N cut .done d).2)
        else ls c') = ls := by
      funext c'
      by_cases h : c' = c
      · subst h; simp only [↓reduceIte, memStep]; rw [← hc, setLoc_self]
      · simp [h]
    rw [hx, hls]; exact hR0
  obtain ⟨s, g, hh | hh⟩ := holder_of_run hRun h0 (by rw [hpc]; exact hd)
  · -- The group's climb.
    have hne : φ s g ≠ .pend := by rw [hh]; exact GS.noConfusion
    obtain ⟨hs, hg, -⟩ := hI.rng s g hne
    obtain ⟨f, hf⟩ : ∃ f, 64 - s = f + 1 := ⟨63 - s, by have := Shape.IsStage.le hs; omega⟩
    have hpc0 : pc = .node (f + 1) (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) := by
      rw [← hf]; exact hpc.symm.trans (hI.held s g t hh)
    subst hpc0
    have hca : climbArgs cx N (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) =
        (g * 2 ^ cx.sh.K s, cx.sh.bandH s) := by
      unfold climbArgs
      rw [hN2]
      by_cases htop : cx.sh.Top s
      · obtain rfl := Ctx.G_top_zero htop hg
        rw [ite_eq_left ((Ctx.top_iff hs).mpr htop), Shape.bandH_top htop, Nat.log2_two_pow]; simp
      · rw [ite_eq_right (fun h ↦ htop ((Ctx.top_iff hs).mp h)), Shape.bandH_not_top htop]; rfl
    have hstep := absorbStep_node_eq (cx := cx) (base := base) (uptr := uptr) (cut := cut) hN hI.lanes d
      f (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)
    rw [hca] at hstep
    have hmem : (memStep cx base uptr N cut (.node (f + 1) (cx.sh.L s) (g * 2 ^ cx.sh.K s)
        (2 ^ cx.sh.K s)) d).1 = putNodes cx base N cut d
          (climbNodes (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.bandH s)) := by
      simp only [memStep, hca]
    have hx1 : (cx.advStep t x).1 =
        x.1.climb cx.π (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.bandH s) := by
      show (absorbStep cx.π (x.2 t) x.1).1 = _; rw [hpc, hstep]
    have hx2 : (cx.advStep t x).2 = upd x.2 t (memStep cx base uptr N cut
        (.node (f + 1) (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)) d).2 := by
      show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 = _; rw [hpc, hstep]
    have hband := Ctx.bandH_le (cx := cx) s
    have hex := climb_exact (π := cx.π) (cx.sh.bandH s) (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)
      x.1 (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hband) _) (Nat.pow_dvd_pow 2 hband)
      (hI.base s g hne)
    have hM' : RepMem base uptr N cut d0 (putNodes cx base N cut d
        (climbNodes (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.bandH s)))
        (cx.advStep t x).1 := by
      refine ⟨by rw [hx1, climb_numLeaves]; exact hN, by rw [hx1, climb_cut]; exact hM.cut_eq,
        nodes_eq_of_nodesAt hRun'.inv.good ?_, fun j u hin k hk ↦ ?_⟩
      · refine nodesAt_putNodes hL.node_apart _ (nodesAt_of_rep hI.good hM) fun j i _ ↦ ?_
        rw [hx1, hex j i, mem_climbNodes]
      · rw [putNodes_get_out _ _ (fun ji _ hin' ↦ hL.unit_node ji.1 ji.2 j u hin' hin k hk) d,
          hM.units_eq j u hin k hk, hx1, climb_units]
    rw [hmem]
    exact rep_after hL hR0 ht hfree h0 hns' hx2 hM' (fun q hq ↦ putNodes_get_outB _ hq d)
      ⟨_, _, _, _, hRun'⟩
  · -- The group's arrival.
    have hne : φ s g ≠ .pend := by rw [hh]; exact GS.noConfusion
    obtain ⟨hs, hg, -⟩ := hI.rng s g hne
    have htop := hI.top s g t hh
    have hpc0 := hpc.symm.trans (hI.climbed s g t hh)
    subst hpc0
    have hunit : min unitNodes (N >>> (cx.sh.L s + cx.sh.H s)) = 2 ^ cx.sh.K (s + 1) := by
      rw [hN2]; exact Shape.unit_eq hs htop
    have hu : g * 2 ^ (cx.sh.K s - cx.sh.H s) / min unitNodes (N >>> (cx.sh.L s + cx.sh.H s)) =
        g / cx.sh.R s := by rw [hunit]; exact Shape.arrive_unit hs htop g
    have hs1 : cx.sh.IsStage (s + 1) := Shape.isStage_succ.mpr ⟨hs, htop⟩
    have hle1 := Shape.le_h hs1
    have hL1 : cx.sh.L (s + 1) = cx.sh.L s + cx.sh.H s := Shape.L_succ s
    have hK1 : cx.sh.K (s + 1) = min 10 (cx.sh.h - cx.sh.L s - cx.sh.H s) := Shape.K_succ s
    have hgu : g / cx.sh.R s < cx.sh.G (s + 1) :=
      (Nat.div_lt_iff_lt_mul (Shape.R_pos s)).mpr (by rw [← Shape.G_succ hs htop]; exact hg)
    have hGmul : cx.sh.G (s + 1) * 2 ^ cx.sh.K (s + 1) = 2 ^ (cx.sh.h - cx.sh.L (s + 1)) := by
      unfold Shape.G; rw [← Nat.pow_add]; congr 1; omega
    have hG1024 : cx.sh.G (s + 1) * 1024 ≤ 2 ^ (cx.sh.h - cx.sh.L (s + 1)) + 1023 := by
      by_cases hk : cx.sh.K (s + 1) = 10
      · simp only [hk, Nat.reducePow] at hGmul; omega
      · have hG1 : cx.sh.G (s + 1) = 1 := by
          unfold Shape.G; rw [show cx.sh.h - cx.sh.L (s + 1) - cx.sh.K (s + 1) = 0 by omega]
        have := Nat.one_le_two_pow (n := cx.sh.h - cx.sh.L (s + 1))
        omega
    have hin : InUnits N (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) := by
      refine ⟨by rw [hN2, Nat.log2_two_pow]; omega, ?_⟩
      rw [hN2, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide), ← hL1]
      unfold unitSize
      exact Nat.lt_of_lt_of_le hgu ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
    have hbound : x.1.units (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) < 256 ^ 8 := by
      have hKH := (Shape.K_succ_ge hs htop).1
      rw [hI.count s _ hs htop]
      calc 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s (g / cx.sh.R s)
          ≤ 2 ^ (cx.sh.K s - cx.sh.H s) * cx.sh.R s := Nat.mul_le_mul_left _ (Ctx.cnt_le φ s _)
        _ = 2 ^ cx.sh.K (s + 1) := by unfold Shape.R; rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 256 ^ 8 := by decide
    have hw : wordOf d (unitAddr uptr (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s) /
          min unitNodes (N >>> (cx.sh.L s + cx.sh.H s)))) 8 =
        x.1.units (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s) /
          min unitNodes (N >>> (cx.sh.L s + cx.sh.H s))) := by
      rw [hu]; exact (wordAt_of_digits hbound (hM.units_eq _ _ hin)).2
    have hstep := absorbStep_arrive_eq (cx := cx) (base := base) (cut := cut) hN d (64 - (s + 1))
      (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ (cx.sh.K s - cx.sh.H s)) hw (by rw [hu]; exact hin)
    have hmem : (memStep cx base uptr N cut (.arrive (64 - (s + 1)) (cx.sh.L s + cx.sh.H s)
        (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ (cx.sh.K s - cx.sh.H s))) d).1 =
        putUnit uptr d (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s)
          (x.1.units (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) + 2 ^ (cx.sh.K s - cx.sh.H s)) := by
      simp only [memStep]; rw [hw, hu, ite_eq_left hin]
    have hx2 : (cx.advStep t x).2 = upd x.2 t (memStep cx base uptr N cut (.arrive (64 - (s + 1))
        (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ (cx.sh.K s - cx.sh.H s))) d).2 := by
      show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 = _; rw [hpc, hstep]
    have hx1 : (cx.advStep t x).1 =
        { x.1 with
          units := fun l u ↦ if l = cx.sh.L s + cx.sh.H s ∧ u = g / cx.sh.R s then
            x.1.units (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) + 2 ^ (cx.sh.K s - cx.sh.H s)
            else x.1.units l u } := by
      show (absorbStep cx.π (x.2 t) x.1).1 = _; rw [hpc, hstep]; simp only [hu]
    have hM' : RepMem base uptr N cut d0 (putUnit uptr d (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s)
        (x.1.units (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) + 2 ^ (cx.sh.K s - cx.sh.H s)))
        (cx.advStep t x).1 := by
      rw [hx1]
      refine ⟨hN, hM.cut_eq, fun j i hin' k hk ↦ ?_, fun j u hin' k hk ↦ ?_⟩
      · rw [putUnit, get?_writeBytes _ _ _ _ 8 (by decide),
          ite_not_inRange (hL.node_unit j i _ _ hin' hin k hk)]
        exact hM.nodes_eq j i hin' k hk
      · rw [putUnit, get?_writeBytes _ _ _ _ 8 (by decide)]
        by_cases he : j = cx.sh.L s + cx.sh.H s ∧ u = g / cx.sh.R s
        · obtain ⟨h1, h2⟩ := he
          subst h1 h2
          rw [off_sub _ (by omega), ite_eq_left hk]
          simp
        · have hne' : (j, u) ≠ (cx.sh.L s + cx.sh.H s, g / cx.sh.R s) := fun e ↦ he (Prod.mk.inj e)
          rw [ite_not_inRange (hL.unit_apart j u _ _ hin' hin hne' k hk), hM.units_eq j u hin' k hk]
          simp [he]
    rw [hmem]
    exact rep_after hL hR0 ht hfree h0 hns' hx2 hM'
      (fun q hq ↦ by
        rw [putUnit, get?_writeBytes _ _ _ _ 8 (by decide),
          ite_not_inRange fun h ↦ hq (.inr ⟨_, _, hin, h⟩)])
      ⟨_, _, _, _, hRun'⟩

end Sim

end MerkleInst

end

end ProverAsm.Runtime
