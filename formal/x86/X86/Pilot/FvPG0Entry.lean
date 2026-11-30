module

public import X86.Pilot.FvPG0Walks

/-!
# `leanvm_fv_prove`'s guest: the entry to `Reader::fill`'s return at 29

`entry`: from the entry, `w0` (the pushes, the frame, the reader at 10608 holding the guest, the input's pointer at
48) and `Reader::fill` of three words to 1920 (`fill_pre`, `fill_out`): `A29`, the machine back at 29.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPG0Walks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **Back from `Reader::fill` at 29**: RSP the frame's, the caller's words, DF, nothing written below the frame but
the frame and the call slot; the input's pointer at 48, the output, its length and the input's length in RBX, R14 and
R15; AL whether twelve bytes were there; if so the header's bytes at 1920 and the reader past them. -/
structure A29 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (InRange (G m - 8#64) 19664)
  kept : Kept m.dmem st.data.dmem
  w48 : word st.data.dmem (fa m 48) = iP m
  rbx : reg st.data .rbx = oP m
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = reg m .rcx
  al : low .W8 (reg st.data .rax) = if 3 ≤ gN m / 4 then 1 else 0
  out : 12 ≤ gN m → ∀ j < 3, ∀ t < 4,
    st.data.dmem.get? (fa m 1920 + BitVec.ofNat 64 (4 * j + t)) = some ((guestOf m).getD (4 * j + t) 0)
  rd : 12 ≤ gN m → RdAt m st.data.dmem ((guestOf m).drop 12)

omit [XHost] [AllocModel] in
theorem guest_len (m : MachineData) : (guestOf m).length = gN m := by
  unfold guestOf bytesOf; simp

omit [XHost] [AllocModel] in
/-- A frame word of the entry walk's region. -/
theorem fa_r (m : MachineData) (o : Nat) : fa m o = G m - 16#64 + BitVec.ofNat 64 (o + 16) := (fa_ptr m o).symm

/-- **The entry to `Reader::fill`'s return.** -/
theorem entry (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {R : MachineState → Prop}
    (cont : ∀ st, A29 k K m st → Eventually stepX R st) : Eventually stepX R ⟨m, Host.addrOf k⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have glt := hpre.gLt
  have h8 := FvPNode.g8_nat hpre
  have hwf := E_wf hpre (d := m) (Kept.refl _) (Host.addrOf (k + 29)).toBitVec
  have hrs : G m - 16#64 + BitVec.ofNat 64 19672 = rspOf m := by unfold G; bv_omega
  have hm : Match (E m m (Host.addrOf (k + 29)).toBitVec) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrs.symm.trans (E_base m m _ 19672).symm, trivial⟩ trivial trivial trivial
  ok_split f0 with sp rg di si dx bx r14 r15 ww l64 l10624 l10632 l19624 l19632 l19640 l19648 l19656 l19664
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (G m - 8#64) 19664) := by
    have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 19680) (lo := 8) (hi := 19672) rfl
      ((reg0 hpre (Kept.refl _)).2.mono (by decide)) (by decide)
    rw [show G m - 16#64 + BitVec.ofNat 64 8 = G m - 8#64 by bv_omega] at h
    exact h
  have hw1 : ∀ o, o + 8 ≤ 19680 → word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval (E m m (Host.addrOf (k + 29)).toBitVec) :=
    fun o ho => Sym.Match.word hm1 hwf (by rw [rg]; rfl) rfl ho
  have hdi : reg st1.data .rdi = fa m 10608 := (hm1.regs .rdi _ di).trans ((E_base _ _ _ _).trans (fa_ptr m 10608))
  have hsi : reg st1.data .rsi = fa m 1920 := (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 1920))
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 3 := hm1.regs .rdx _ dx
  have hrd1 : word st1.data.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - gN m) := by
    rw [Nat.sub_self, BitVec.add_zero, fa_r, hw1 _ (by decide), l10624]; rfl
  have hrd2 : word st1.data.dmem (fa m 10616) = BitVec.ofNat 64 (gN m) := by
    rw [fa_r, hw1 _ (by decide), l10632]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show gN m < 2 ^ 64 by omega)]
    rfl
  -- The guest's bytes: not in the frame.
  have hg : ∀ i < gN m, st1.data.dmem.get? (gP m + BitVec.ofNat 64 i) = m.dmem.get? (gP m + BitVec.ofNat 64 i) :=
    fun i hi => hs1 _ fun h => by
      have gw := hpre.gW
      have gnw := hpre.gNw
      unfold Apart at gw
      unfold NoWrap at gnw
      rw [n4] at gw
      rw [inRange_iff (by rw [h8]; omega), h8, toNat_add_ofNat _ _ (by omega)] at h
      omega
  have pre := fill_pre hpre hk1 hsp1 hdi hsi hdx (by decide) (by decide) (by decide) (by decide) hrd1 hrd2
    (Nat.le_refl _)
  refine call_leaf hpc1 hc.fill pre fun st2 hpc2 hsp2 hpost => cont st2 ?_
  have hpost' := hpost
  obtain ⟨-, -, -, hal, hso, hsv⟩ := hpost
  have hS : ReaderFill.selfOf st1.data = fa m 10608 := hdi
  have hO : ReaderFill.outOf st1.data = fa m 1920 := hsi
  have hN : ReaderFill.nOf st1.data = 3 := by
    unfold ReaderFill.nOf; rw [show st1.data.regs.get64 .rdx = BitVec.ofNat 64 3 from hdx]; rfl
  have hLn : ReaderFill.lenOf st1.data = gN m := by
    unfold ReaderFill.lenOf
    rw [hS, FvPNode.fa_add, hrd2]
    exact Nat.mod_eq_of_lt (show gN m < 2 ^ 64 by omega)
  have hK : ReaderFill.kOf st1.data ≤ 3 := by unfold ReaderFill.kOf; rw [hN]; omega
  rw [hS, hO] at hso
  have fs := FvPNode.fa_nat hpre (o := 10608) (by omega)
  have fo := FvPNode.fa_nat hpre (o := 1920) (by omega)
  -- What the call changes: the reader and the output.
  have hX : ∀ q, InRange (fa m 10608) 16 q ∨ InRange (fa m 1920) (4 * ReaderFill.kOf st1.data) q →
      InRange (G m - 8#64) 19664 q := fun q hq => by
    rw [inRange_iff (by rw [h8]; omega), h8]
    rcases hq with h | h
    · rw [inRange_iff (by rw [fs]; omega), fs] at h; omega
    · rw [inRange_iff (by rw [fo]; omega), fo] at h; omega
  have hs2 : SameOutside m.dmem st2.data.dmem (InRange (G m - 8#64) 19664) :=
    (hs1.trans hso).mono fun q hq => hq.elim id (hX q)
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  -- A frame word the call keeps.
  have hb : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
    rw [toNat_below (by rw [n5]; omega), n5]; omega
  have hkw : ∀ o, o + 8 ≤ 19680 → (o + 8 ≤ 1936 ∨ 1948 ≤ o ∧ o + 8 ≤ 10624 ∨ 10640 ≤ o) →
      word st2.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) = word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) :=
    fun o ho ho' => hso.word fun i hi h => by
      rw [← add_ofNat_add] at h
      have hq : (G m - 16#64 + BitVec.ofNat 64 (o + i)).toNat = (rspOf m).toNat - 19672 + (o + i) := by
        rw [toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
      rcases h with h | h
      · rw [inRange_iff (by rw [fs]; omega), fs, hq] at h; omega
      · rw [inRange_iff (by rw [fo]; omega), fo, hq] at h; omega
  have hsa0 : SA m = G m - 16#64 + BitVec.ofNat 64 19624 := by unfold SA G; bv_omega
  have hsa : ∀ o, SA m + BitVec.ofNat 64 o = G m - 16#64 + BitVec.ofNat 64 (19624 + o) := fun o => by
    rw [hsa0, add_ofNat_add]
  have hsv2 : WordsAt st2.data.dmem (SA m) (svWs m) := by
    intro p hp
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> rw [hsa, hkw _ (by omega) (by omega)]
    · rw [hw1 _ (by decide), l19624]; rfl
    · rw [hw1 _ (by decide), l19632]; rfl
    · rw [hw1 _ (by decide), l19640]; rfl
    · rw [hw1 _ (by decide), l19648]; rfl
    · rw [hw1 _ (by decide), l19656]; rfl
    · rw [hw1 _ (by decide), l19664]; rfl
    · rw [show 19624 + 48 = 19672 from rfl, hrs]
      exact hs1.word fun i hi h => by
        rw [inRange_iff (by rw [h8]; omega), h8, toNat_add_ofNat _ _ (by omega)] at h; omega
  rw [hN, hLn] at hal
  have hrd1' : word st1.data.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - (guestOf m).length) := by
    rw [guest_len]; exact hrd1
  have hrd2' : word st1.data.dmem (fa m 10616) = BitVec.ofNat 64 (guestOf m).length := by rw [guest_len]; exact hrd2
  have hsfx : guestOf m = (guestOf m).drop (gN m - (guestOf m).length) := by
    rw [guest_len, Nat.sub_self, List.drop_zero]
  have fout : 12 ≤ gN m → _ := fun h12 => fill_out (o := 1920) (n := 3) hpre hpost' hdi hsi hdx (by decide) hrd1'
    hrd2' (Nat.le_of_eq (guest_len m)) hsfx hg (by rw [guest_len]; omega)
  refine ⟨hpc2, hsp2', hsv2, hsv.2.2.trans hm1.df, hs2, hk2,
    by rw [fa_r, hkw _ (by decide) (by decide), hw1 _ (by decide), l64]; rfl,
    (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ bx), (hsv.1 .r14 rfl).trans (hm1.regs .r14 _ r14),
    (hsv.1 .r15 rfl).trans (hm1.regs .r15 _ r15), hal, fun h12 => (fout h12).1, fun h12 => ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (fout h12).2.1
    · exact (fout h12).2.2
  · simp [guest_len]
  · simp only [List.length_drop, guest_len]
    rw [show gN m - (gN m - 12) = 12 by omega]

end

end

end X86.Pilot.FvPG
