module

public import X86.Pilot.LeafBalanceRedKit
public import X86.Pilot.LeafBalanceRedW
public import X86.Pilot.LeafBalanceL835

/-!
# `prove_balance`: the messages' copy (1140 to 1146)

`step1140`: from `M1140` through the walk `wF` (the return slot) and `memcpy(frame 1216, frame 160, 192)`: `A1146`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- The return slot and a 40-byte red zone below it are `XR`'s. -/
theorem xr_low (hpre : Pre C I K m) (hK : 64 ≤ K) {q : BitVec 64} (h1 : (B m).toNat ≤ q.toNat + 48)
    (h2 : q.toNat < (B m).toNat) : XR K m q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  exact .inr (.inr (.inr ⟨by rw [inStack_iff hpre, g4, g5]; omega, h2⟩))

/-- **The messages' copy.** -/
theorem step1140 (hK : 64 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {st : MachineState} (h : M1140 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (A1146 C I k K m al be point ls lam j r L chi) st := by
  have hsh := h.sh
  have hbd := hsh.rn.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1146)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hsh.rsp.trans (b0_add m).symm
  have hm : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  ok_split LeafBalanceRedW.wF_ok with kp dx si di sp l24 ww rg
  walk_open hp LeafBalanceRedW.wF hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hdst : Memcpy.dst st1.data = fa m 1216 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact (eval_ptr (env := E) (r := 0) rfl 1248).trans (b0_off m (by decide))
  have hsrc : Memcpy.src st1.data = fa m 160 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact h.r14
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]; rfl
  have hz : (Memcpy.zone st1.data).toNat = (B m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have f1216 := fa_toNat hpre (m := m) (o := 1216) (by decide)
  have f160 := fa_toNat hpre (m := m) (o := 160) (by decide)
  obtain ⟨dM, dN⟩ := part_ok fM fN hk1 (b := fa m 1216) (n := 192) (by omega) (by omega)
  obtain ⟨sM, sN⟩ := part_ok fM fN hk1 (b := fa m 160) (n := 192) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
    (b := Memcpy.zone st1.data) (n := 48) (by rw [hz, g4]; omega) (by rw [hz, g4, g5]; omega)
  have hP : Memcpy.Pre st1.data := by
    refine ⟨by rw [hdst, hlen]; exact dM, by rw [hdst, hlen]; exact dN, by rw [hsrc, hlen]; exact sM,
      by rw [hsrc, hlen]; exact sN, by rw [hdst, hsrc, hlen]; unfold Apart; omega, zM, zN,
      by rw [hdst, hlen]; unfold Apart; rw [hz]; omega, by rw [hsrc, hlen]; unfold Apart; rw [hz]; omega,
      by omega, hm1.df.trans (hbd.df.trans hpre.stk.df)⟩
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
  rw [hdst, hlen] at hf2
  rw [hdst, hsrc, hlen] at hbytes
  have hzN : NoWrap (Memcpy.zone st1.data) 40 := by unfold NoWrap; rw [hz]; omega
  have hXR : ∀ q, (FW m [(0, 24, 32)] q ∨ (InRange (fa m 1216) 192 q ∨ InRange (Memcpy.zone st1.data) 40 q)) →
      XR K m q := fun q hq => by
    rcases hq with ⟨w, hw, a1, a2⟩ | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      exact xr_low hpre hK (by omega) (by omega)
    · exact .inr (.inr (.inl hq))
    · rw [X86.Sym.inRange_iff hzN, hz] at hq
      exact xr_low hpre hK (by omega) (by omega)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  have hrsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add]
  have hrbp2 : reg st2.data .rbp = reg st.data .rbp :=
    (hcs .rbp rfl).trans (reg_all hm1 kp (q := .rbp) (by simp [LeafBalanceRedW.csR]))
  have hsh2 := Sh.keep hpre hsh hXR (hf1.trans hf2) (hk1.trans hk2) hrsp2 hrbp2 (hsv2.2.2.trans hm1.df)
  have hA : Ag st.data.dmem st1.data.dmem (fa m 160) 192 := fwAg (by omega) hpre hf1 (by decide) (by decide)
  have hw : ∀ o, o + 8 ≤ 192 → word st2.data.dmem (fa m (1216 + o)) = word st.data.dmem (fa m (160 + o)) :=
    fun o ho => by
      rw [← fa_add, ← fa_add, word_of_bytesOf hbytes sM (dM.of_kept hk2) ho]
      exact hA.word (o := o) ho
  refine ⟨hpc2, hsh2, fun t ht c hc' => ?_⟩
  have e := h.acc t ht c hc'
  unfold eAt at e ⊢
  rw [fa_add, fa_add] at e ⊢
  rw [← e, show 1216 + 64 * t + (16 * c + 8) = 1216 + (64 * t + 16 * c + 8) by omega,
    show 1216 + 64 * t + 16 * c = 1216 + (64 * t + 16 * c) by omega, hw _ (by omega), hw _ (by omega),
    show 160 + (64 * t + 16 * c + 8) = 160 + 64 * t + (16 * c + 8) by omega,
    show 160 + (64 * t + 16 * c) = 160 + 64 * t + 16 * c by omega]

end

end

end X86.Pilot.LeafBalanceRound
