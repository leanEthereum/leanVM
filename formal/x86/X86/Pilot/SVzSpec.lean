module

public import X86.Pilot.SVzStep

/-!
# `ProverState::sample_vec`: the contract with `self`'s first word zero

`n = 0` is `SampleVec.spec`'s; for `n ≠ 0` the entry walk, `allocStep`, then the loop over `callStepZ` and
`slotStepZ`.
-/

namespace X86.Pilot.SVz

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec_3beaba58 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel X86.Pilot.SampleVec
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The contract**: `SampleVec.spec`'s, and `self`'s first word zero after a sample. -/
theorem specZ {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post) : Spec (Host.addrOf k) Pre PostZ := by
  intro m hpre
  by_cases hn : nOf m = 0
  · exact Eventually.mono (spec hp hra hsmp m hpre) fun st ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun h => absurd hn h⟩
  have hs := hpre.stk
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hn16 := hpre.n16
  have oT := hpre.oT
  have t0 := hpre.tNw
  have o0 := hpre.oNw
  unfold NoWrap at t0 o0
  unfold Apart at oT
  have aRo : Apart (R 80 m) 88 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := by
    have h0 : Match EA (init [88, 24] [(.rsp, .ptr 0 80)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg m .rdi = EA.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 VecClone.s16 VecClone.s16) (.lit 0)).eval EA = b →
      (b = true ↔ nOf m = 0) := fun b hb => by
    rw [s16_zero hb, show (EA.regs .rdx) = reg m .rdx from rfl]
    unfold nOf at hn16 ⊢
    omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · exfalso
    have hdx : reg m .rdx = 0 := (zero_test .rdx true hc.1).mp rfl
    exact hn (by unfold nOf; rw [hdx]; rfl)
  · exfalso
    have h1 := (zero_test .rdx false hc.1)
    have h2 := (hz _ hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 (BitVec.eq_of_toNat_eq h2)
  · exact Eventually.bind (allocStep hp hra hpre hm1 hpc1 hn) fun st2 ⟨q, hH⟩ =>
      Sym.loop (Q := RetZ m) (fun n st => ∃ i, n = nOf m - i ∧ HeadZ k m q i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (callStepZ hp hsmp hpre st hH.1)
          fun st2 hA => slotStepZ hp hpre st2 hA) fun st' h =>
            h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.1.inv.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · exfalso
    have h : VecClone.ovf.eval EA = false := hc.1
    rw [VecClone.ovf_true (env := EA) (by unfold nOf at hn16; exact hn16)] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.SVz
