module

public import X86.Pilot.FvPGOpKit

/-!
# `leanvm_fv_prove`'s guest: an instruction's record read (49 to 58)

`opFill`: from `IOp i`, `w49` (the record's buffer at 1920 zeroed) and `Reader::fill` of twelve words to 1920
(`fill_pre`, `fill_out`): `A58`, the machine back at 58 with AL whether 48 bytes were left, if so the record's bytes
at 1920 and the reader past them.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **Back from `Reader::fill` at 58**, at instruction `i`. -/
structure A58 (k K : Nat) (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 58)
  bd : Body K m st
  ls : LS m i hd ops rest st.data
  rbp : reg st.data .rbp = word st.data.dmem (fa m 488)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * i)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  al : low .W8 (reg st.data .rax) = if 12 ≤ rest.length / 4 then 1 else 0
  out : 48 ≤ rest.length → ∀ j < 12, ∀ t < 4,
    st.data.dmem.get? (fa m 1920 + BitVec.ofNat 64 (4 * j + t)) = some (rest.getD (4 * j + t) 0)
  rd : 48 ≤ rest.length → RdAt m st.data.dmem (rest.drop 48)

/-- The guest's bytes as at the entry, where only the writable ranges and bytes not data memory changed. -/
theorem guest_body (hpre : Pre K Kn M m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) :
    ∀ i < gN m, d.get? (gP m + BitVec.ofNat 64 i) = m.dmem.get? (gP m + BitVec.ofNat 64 i) := fun i hi =>
  hf _ fun h => by
    rcases h with ⟨r, hr, hin⟩ | hn
    · simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact not_inRange_of_apart hpre.oG.symm hpre.gNw hpre.oNw hi hin
      · exact not_inRange_of_apart (hpre.gW.mono (Nat.le_refl _) (Nat.le_add_right _ _)) hpre.gNw
          (hpre.stk.wNw.mono (Nat.le_add_right _ _)) hi hin
      · exact not_inRange_of_apart hpre.gR hpre.gNw base_nw hi hin
    · have := hpre.gMap i hi
      rw [hn] at this
      cases this

/-- A walk's write in region 0 from the call slot to the caller's words misses the guest. -/
theorem guest_fw (hpre : Pre K Kn M m) {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (hq : FW m lim q)
    (hl : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624) {j : Nat} (hj : j < gN m) : q ≠ gP m + BitVec.ofNat 64 j := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  have g := g16_nat hpre
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := hl p hp
  have gw := hpre.gW
  have gnw := hpre.gNw
  unfold Apart at gw
  unfold NoWrap at gnw
  rw [n4] at gw
  intro e
  rw [e, toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- **An instruction's record read**: from 49 to `fill`'s return at 58. -/
theorem opFill (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {i : Nat}
    {st : MachineState} (hA : At k K m 49 (IOp K m i) st) {R : MachineState → Prop}
    (cont : ∀ hd ops rest st', A58 k K m i hd ops rest st' → Eventually stepX R st') : Eventually stepX R st := by
  obtain ⟨hd, ops, rest, hls, hrd⟩ := ls_of hA.inv
  have hB := hA.bd
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hk := hB.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 58)).toBitVec
  have hm := E_match hB.rsp (Host.addrOf (k + 58)).toBitVec
  ok_split f49 with sp rg di si dx kp ww
  refine walk_then hp w49 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hs1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 8, 16), (0, 1936, 1984)]) :=
    fw_of hm1 hwf ww rfl (by decide) rfl
  have hdi : reg st1.data .rdi = fa m 10608 := (hm1.regs .rdi _ di).trans ((E_base _ _ _ _).trans (fa_ptr m 10608))
  have hsi : reg st1.data .rsi = fa m 1920 := (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 1920))
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 12 := hm1.regs .rdx _ dx
  have hrd1 := RdAt.keep hpre hrd hs1 (by decide)
  have hw1 : word st1.data.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - rest.length) := wAt hrd1.ws (.head _)
  have hw2 : word st1.data.dmem (fa m 10616) = BitVec.ofNat 64 rest.length := wAt hrd1.ws (.tail _ (.head _))
  have pre := fill_pre hpre (hk.trans hk1) hsp1 hdi hsi hdx (by decide) (by decide) (by decide) (by decide) hw1
    hw2 hrd.le
  refine call_leaf hpc1 hc.fill pre fun st2 hpc2 hsp2 hpost => ?_
  have hpost' := hpost
  obtain ⟨-, -, -, hal, hso, hsv⟩ := hpost
  have hS : ReaderFill.selfOf st1.data = fa m 10608 := hdi
  have hO : ReaderFill.outOf st1.data = fa m 1920 := hsi
  have hN : ReaderFill.nOf st1.data = 12 := by
    unfold ReaderFill.nOf; rw [show st1.data.regs.get64 .rdx = BitVec.ofNat 64 12 from hdx]; rfl
  have hLn : ReaderFill.lenOf st1.data = rest.length := by
    unfold ReaderFill.lenOf
    rw [hS, FvPNode.fa_add, hw2]
    exact Nat.mod_eq_of_lt (by have := hrd.le; have := hpre.gLt; omega)
  have hK : ReaderFill.kOf st1.data ≤ 12 := by unfold ReaderFill.kOf; rw [hN]; omega
  rw [hS, hO] at hso
  have g := g16_nat hpre
  have fs := FvPNode.fa_nat hpre (o := 10608) (by omega)
  have fo := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have hso' : SameOutside st1.data.dmem st2.data.dmem (FW m [(0, 10624, 10640), (0, 1936, 1984)]) :=
    hso.mono fun q hq => by
      rcases hq with h | h
      · rw [inRange_iff (by rw [fs]; omega), fs] at h
        exact ⟨(0, 10624, 10640), .head _, by dsimp only; omega, by dsimp only; omega⟩
      · rw [inRange_iff (by rw [fo]; omega), fo] at h
        exact ⟨(0, 1936, 1984), .tail _ (.head _), by dsimp only; omega, by dsimp only; omega⟩
  have hs2 : SameOutside st.data.dmem st2.data.dmem
      (FW m [(0, 8, 16), (0, 1936, 1984), (0, 10624, 10640), (0, 1936, 1984)]) :=
    (hs1.trans hso').mono fun q hq => by
      rcases hq with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
      · exact ⟨p, List.mem_append_left _ hp, h⟩
      · exact ⟨p, List.mem_append_right [(0, 8, 16), (0, 1936, 1984)] hp, h⟩
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  have hB2 := bodyFW hpre hB st2.pc hsp2' (hsv.2.2.trans hm1.df) hs2 (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hk2
  have hls2 := LS.keep hpre hls hs2 (by decide) hk2
  have h488 := fw_word hpre hs2 (ps := prot) (by decide) (r := (496, 520)) (by simp [prot]) (o := 488) (by decide)
    (by decide) (by decide)
  have hcs : ∀ r, r = .rbp ∨ r = .r12 ∨ r = .r13 → reg st2.data r = reg st.data r := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · exact (hsv.1 .rbp rfl).trans (keepR_reg hm1 kp (.head _))
    · exact (hsv.1 .r12 rfl).trans (keepR_reg hm1 kp (.tail _ (.head _)))
    · exact (hsv.1 .r13 rfl).trans (keepR_reg hm1 kp (.tail _ (.tail _ (.head _))))
  rw [hN, hLn] at hal
  have hg : ∀ j < gN m, st1.data.dmem.get? (gP m + BitVec.ofNat 64 j) = m.dmem.get? (gP m + BitVec.ofNat 64 j) :=
    fun j hj => (hs1 _ fun hq => guest_fw hpre hq (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩) hj rfl).trans (guest_body hpre hB.fr j hj)
  have fout : 48 ≤ rest.length → _ := fun h48 => fill_out (o := 1920) (n := 12) hpre hpost' hdi hsi hdx (by decide)
    hw1 hw2 hrd.le hrd.sfx hg h48
  refine cont hd ops rest st2 ⟨hpc2, hB2, hls2, ?_, ?_, ?_, hal, fun h48 => (fout h48).1, fun h48 => ⟨?_, ?_, ?_⟩⟩
  · rw [hcs .rbp (.inl rfl), h488]; exact hA.inv.rbp
  · rw [hcs .r12 (.inr (.inl rfl))]; exact hA.inv.r12
  · rw [hcs .r13 (.inr (.inr rfl))]; exact hA.inv.r13
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (fout h48).2.1
    · exact (fout h48).2.2
  · simp only [List.length_drop]; have := hrd.le; omega
  · have e := hrd.sfx
    have hle := hrd.le
    show rest.drop 48 = (guestOf m).drop (gN m - (rest.drop 48).length)
    rw [List.length_drop, show gN m - (rest.length - 48) = (gN m - rest.length) + 48 by omega]
    conv => lhs; rw [e]
    rw [List.drop_drop]

end

end

end X86.Pilot.FvPG
