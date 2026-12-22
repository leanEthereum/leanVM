module

public import NativeRustcVmX64.Ring.Target.Loop
public import NativeRustcVmX64.Ring.Target.Wrap

/-! x86-64 `ring_target`, with its exact cubic image and turn computations. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVmX64.Vm.RingTarget
open NativeRustcVm.Transcript (off off_zero)
open NativeRustcVm (EWAt)
open NativeVm.Model

private lemma finalRegs : ∀ r ∈ allRegs, let u := ((input 32).reg r).getD (.reg r)
    stableExpr u = true ∨ u = .reg r := by decide +kernel
private lemma finalMem : ∀ w ∈ (input 32).mem, w.r = 0 ∧ stableExpr w.v = true := by decide +kernel

variable [Host] {m0 m : MachineData} {k : Nat}

private lemma finalMatch (h : Match (E m0 m 0) (input 32) m) : Match (EOut m0 m) retS m := by
  have hbase : Match (EOut m0 m) (init [1720,24] [] [] [] [(.var 1,1,0)]) m := by
    have hal : (Sym.var 1).eval (EOut m0 m) = (EOut m0 m).base 1 + BitVec.ofInt 64 0 := by
      change outA m0 = outA m0 + BitVec.ofInt 64 0
      rw [ofInt_zero64, BitVec.add_zero]
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩
  refine ⟨?_, ?_, hbase.regions, ?_, hbase.labels, hbase.bounds, hbase.aliases, hbase.outside,
    hbase.known, hbase.roRegions, (fun r ls h' => by
      unfold SState.vreg at h'
      rw [show retS.vregs = [] from rfl] at h'
      cases h'), hbase.df⟩
  · intro r u hu
    have hr : (input 32).reg r = some u := hu
    have he := finalRegs r (mem_allRegs r)
    simp only [hr, Option.getD_some] at he
    rcases he with hs | rfl
    · exact (h.regs r u hr).trans (stable_eval u hs)
    · rfl
  · exact hbase.flags
  · intro r b n hb i hi
    cases r with
    | zero =>
      cases hb
      rw [h.mem 0 (fb m0) 1720 rfl i hi]
      change memByte (E m0 m 0) (input 32).mem 0 (fb m0) i =
        memByte (EOut m0 m) (input 32).mem 0 (fb m0) i
      unfold memByte
      cases hh : findWrite 0 i (input 32).mem with
      | none => rfl
      | some x =>
        obtain ⟨u, t⟩ := x
        obtain ⟨w, hw, -, -, -, rfl, -⟩ := foundWrite hh
        exact congrArg (fun x ↦ some (byteOf x t)) (stable_eval _ (finalMem w hw).2)
    | succ r =>
      cases r with
      | zero =>
        cases hb
        unfold memByte
        have hn : findWrite 1 i (input 32).mem = none := noWrites (fun w hw hq ↦ by have := (finalMem w hw).1; omega)
        change m.dmem.get? _ = (match findWrite 1 i (input 32).mem with
          | none => m.dmem.get? _ | some (u,t) => some (byteOf (u.eval (EOut m0 m)) t))
        rw [hn]
      | succ r => simp at hb

abbrev Goal (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ RingTargetPost m0 st.data

private theorem targetReturn (hp : Placed code k) (h : RingTargetPre m0) (hs : AtCall m0 32 m) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b35Offset)⟩ := by
  have hwf : (EOut m0 m).WF := wf h hs.frame.frame.kept
    (fun p hp ↦ by
      rw [List.mem_singleton] at hp
      subst p
      exact ⟨fun i hi ↦ hs.frame.frame.kept _ (h.2.2.2.2.1.1 i hi), h.2.2.2.2.1.2⟩)
    (List.pairwise_pair.mpr (apart_frame h.2.2.2.2.2 h.1.1 F_le).symm)
  refine exec_then (infix_of b35_in_code (by simp [b35]) hp) exit_b35 hwf nofun (finalMatch (hs.sym 0))
    fun st hm hpc ↦ ?_
  obtain ⟨he, hmem, h0, h1, h2⟩ := ok_b35
  obtain ⟨hsv, hsp⟩ := Frame.epilogue hs.frame.frame hwf hm he
  have hm' : EWAt st.data.dmem (outA m0) (accum m0 7) := by
    have hw := NativeRustcVmX64.Sumcheck.ewAt_written hm (r := 1) (o := 0) rfl (by decide) h0 h1 h2
      (accum_eval 7 0 (by decide)) (accum_eval 7 1 (by decide)) (accum_eval 7 2 (by decide))
    simpa only [off_zero] using hw
  have hso : SameOutside m.dmem st.data.dmem (fun q ↦ InRange (outA m0) 24 q ∨ StackWrites m0 N q) := by
    apply writesOutside hm hwf
    intro w hw b sz hb q h1 h2
    rcases hmem w hw with ⟨hR, hle⟩ | ⟨hR, hle⟩
    · right
      rw [hR] at hb
      cases hb
      apply inRange_frame_stack h.1.2.1 h.1.1 F_le
      have hn : NoWrap (fb m0) 1712 := (frame_noWrap h.1 F_le).mono (by decide)
      change InRange (fb m0) 1712 q
      rw [Sym.inRange_iff hn]
      change (fb m0).toNat + w.off ≤ q.toNat at h1
      change q.toNat < (fb m0).toNat + w.off + w.n at h2
      omega
    · left
      rw [hR] at hb
      cases hb
      rw [Sym.inRange_iff (show NoWrap (outA m0) 24 from h.2.2.2.2.1.2)]
      change (outA m0).toNat + w.off ≤ q.toNat at h1
      change q.toNat < (outA m0).toNat + w.off + w.n at h2
      omega
  refine .done _ ⟨hpc.trans (hs.frame.frame.load_ret h.1 F_le), hsp, ?_, ?_, hsv⟩
  · rw [acc_final] at hm'; exact hm'
  · intro q hq
    exact (hso q hq).trans (hs.frame.same q (fun h ↦ h.elim False.elim (fun h ↦ hq (.inr h))))

private abbrev turnPc (k j : Nat) : Int64 :=
  Host.addrOf (k + if h : j < 32 then callO ⟨j,h⟩ else b35Offset)

private theorem runTurns (hp : Placed code k) (h : RingTargetPre m0)
    (hsq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (hpoly : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = turnPc k 0) (hs : Turns m0 st.data) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  refine Sym.loop (fun n st ↦ ∃ j, j ≤ 32 ∧ n = 32 - j ∧ st.pc = turnPc k j ∧ AtCall m0 j st.data)
    (fun n st ⟨j, hj, hn, hpc, ha⟩ ↦ ?_) ⟨0, by decide, rfl, hpc, hs.fr, hs.imgs, fun _ ↦ startMatch hs.fr hs.f hs.out⟩
  obtain ⟨d, z⟩ := st
  change z = _ at hpc
  subst z
  by_cases hj' : j < 32
  · simp only [turnPc, dite_eq_left hj']
    refine (turn_call hp h hsq hpoly hmul ⟨j,hj'⟩ ha).mono fun st ⟨hp', ha'⟩ ↦ .inr
      ⟨32 - (j + 1), by omega, j + 1, by omega, rfl, hp', ha'⟩
  · have hj : j = 32 := by omega
    subst j
    exact (targetReturn hp h ha).mono (fun _ h ↦ .inl h)

public section

/-- `ring_target` needs only Psi, the two field primitives, and polynomial evaluation. -/
theorem ringTarget_spec (hp : Placed code k)
    (hpsi : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.RingPsi.entryLabel) RingPsiPre RingPsiPost)
    (hsq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (hpoly : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.Labels.label! entryLabel) RingTargetPre RingTargetPost := by
  intro m0 h
  refine (image_entry hp h).bind fun st ⟨hpc, hI⟩ ↦ ?_
  refine (imageLoop hp h hpsi hpc hI).bind fun st' ⟨hpc', hT⟩ ↦ ?_
  exact runTurns hp h hsq hpoly hmul hpc' hT

end
end NativeRustcVmX64.Ring.Target
