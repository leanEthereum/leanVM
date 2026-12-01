module

public import X86.Pilot.ClmulLow
public import X86.Cfg.SpecWWalk

/-!
# Validation: `verifier::field::clmul_low`, every step's writes confined

`ClmulLow.spec`'s proof with `walk_thenW`, the walk's `writesWithin` (decided in `wA_ok`) bounding its steps.
-/

namespace X86.Pilot.ClmulLow

open X86.Sym X86.Code.F.Field_clmul_low_9a83680f

@[expose] public section

section
variable [XHostV]

/-- **The confined contract**: `clmul_low`, every step writing only the pushes' slots. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre (fun m => InRange (F m) 48) Post := by
  intro m hpre
  have hF : F m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _
  let E := Env.ofMachine m [(F m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans hF).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hsp⟩, hcs⟩, hww⟩, hr⟩ := hok
  have hcov : ∀ a, Written E wA.S0 a → InRange (F m) 48 a := fun a ha => by
    have h := written_range hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hpre.kNw.mono (by decide)) (by decide) ha
    simpa only [BitVec.add_zero, Nat.sub_zero] using h
  refine walk_thenW hp wA hwf (by walk_ret) ⟨hcov, trivial⟩ rfl hm ⟨fun st ⟨hm', _, hpc⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st.data.dmem (InRange (F m) 48) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hpre.kNw.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hpc' : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc
  refine ⟨?_, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 56).trans
    (by rw [← hF, BitVec.add_assoc, ← BitVec.ofNat_add])), ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  · rw [hpc', show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide), hF]
    rfl
  · rw [hm'.regs .rax _ hax, clS_eval, clr_eq]
    rfl

end

end

end X86.Pilot.ClmulLow
