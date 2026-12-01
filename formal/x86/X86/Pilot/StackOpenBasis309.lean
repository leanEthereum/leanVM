module

public import X86.Pilot.StackOpenBasis309Cbs

/-!
# `stack_open::open`'s basis: the claim blocks' pool task (`b309`, cut 309 to 331)

`walk309` to `dispatch(n + 1, New_call_36, &closure)`; its contract through `ADispatchSpecRg` (`adispatchRg_step`)
over `fam`, entered with `APreRg` (`apre309`: `dat309`, the window below the frame); at its return `post309`: the
writes since cut 288's state `s0` (`Prev309`: the stack, the registry, bytes not data memory at `s0`, which the block
was) carry `Fix281` and the powers (`Fix281.moveC`, `OwnV.keepC`), `RegInv` by the pool's contract, the claims' blocks
by `cbs309`.
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis X86.Pilot.DispatchKit
  X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg X86.Code.F.Stack_open_open_f2283302
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : Callees} {K k : Nat} {m : MachineData} {phi : List V} {lam : V}
  {st s0 : MachineState} {d : MachineData}

/-- The window of `dispatch` and its task below the frame, inside the stack. -/
theorem win309 {D : Nat} (hpre : Pre C K m) (hKD : D + 448 ≤ K) (c : C309 K m st d) {q : BitVec 64}
    (h : InRange (stackWin (D + (stack + 488)) d) (D + (stack + 488) + 8) q) :
    InStk K m q ∧ q.toNat < (B m).toNat := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
    rw [c.rsp, toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [h0]
  have hle : D + (stack + 488) ≤ (rspOf d).toNat := by rw [hr]; omega_only [h0, hKD]
  have hw := toNat_below hle
  unfold stackWin at h
  rw [inRange_iff (by rw [hw]; omega_only [hr, h8, hle]), hw, hr] at h
  exact ⟨⟨by omega_only [h, h0, hKD], by omega_only [h, h0, hKD]⟩, by omega_only [h, hB, h0, hKD]⟩

/-- **`APreRg` at the call.** -/
theorem apre309 {D : Nat} (hpre : Pre C K m) (hKD : D + 448 ≤ K) (a : At309 C K k m phi lam st)
    (pv : Prev309 K m phi lam st s0) (c : C309 K m st d)
    (h36 : Spec (Labels.label X86.Code.F.New_call_260288c3.sym) NC36Model.Pre
      fun m1 m1' => NC36Model.Post m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem)) :
    APreRg D (fam m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax)) d := by
  have hD := dat309 hpre a pv c
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
    rw [c.rsp, toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [h0]
  have hb := a.fx.clv.blk
  have hle : D + (stack + 488) ≤ (rspOf d).toNat := by rw [hr]; omega_only [h0, hKD]
  have hw : (stackWin (D + (stack + 488)) d).toNat = (rspOf m).toNat - 5424 - (D + (stack + 488)) := by
    unfold stackWin; rw [toNat_below hle, hr]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := stackWin (D + (stack + 488)) d) (n := D + (stack + 488) + 8)
    (by rw [hw]; omega_only [h0, hKD]) (by rw [hw]; omega_only [h0, hKD])
  have hal := hpre.al
  refine apreG hD ⟨hle, by omega_only [hr, h8], wM.of_kept c.cf.kept⟩ (by rw [hr]; omega_only [hal, h0])
    (c.cf.df.trans hpre.stk.df) (fun p hp => ?_) wG
    (by show Spec (Int64.ofBitVec (reg d .rsi)) _ _; rw [c.rsi]; exact h36)
  obtain ⟨hs, hlt⟩ := win309 hpre hKD c hp
  refine ⟨fun hro => ?_, fun hbk => ?_⟩
  · rcases hro with h | h | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h
    · rw [inRange_iff (by rw [frame_nat' hpre (by decide)]; omega_only [h0, h8]), frame_nat' hpre (by decide)] at h
      omega_only [h, hlt, hB, h0]
    · exact blk_stk hpre hb (by rwa [Nat.mul_comm] at h) hs
    · rw [inRange_iff (by rw [frame_nat' hpre (by decide)]; omega_only [h0, h8]), frame_nat' hpre (by decide)] at h
      omega_only [h, hlt, hB, h0]
    · unfold clA at h
      by_cases hc : i < clN m
      · simp only [hc, ite_true] at h
        have hclR : RO K m (clP m) (32 * clN m) := hpre.ro .claims trivial
        exact roNS hpre hclR (inR_part hclR.2.1 (show 32 * i + 32 ≤ 32 * clN m by omega) h) hs
      · simp only [hc, ite_false] at h
        rw [inRange_iff (by rw [frame_nat' hpre (by decide)]; omega_only [h0, h8]),
          frame_nat' hpre (by decide)] at h
        omega_only [h, hlt, hB, h0]
    · obtain ⟨e1, e2⟩ := ptD_eq hpre a c i
      rw [e1, e2] at h
      exact roNS hpre (ptO_ro hpre i) h hs
    · exact roNS hpre hpre.eT h hs
  · have h1 := inStk_mE hpre hs
    rw [a.fr p hbk] at h1
    exact absurd h1 (by decide)

end

end

end X86.Pilot.StackOpenBasis309
