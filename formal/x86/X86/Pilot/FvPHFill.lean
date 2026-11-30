module

public import X86.Pilot.FvPHKit
public import X86.Pilot.FvPHWalks
public import X86.Pilot.FvPGOpFill

/-!
# `leanvm_fv_prove`'s guest: a hint record's read (169 to 178)

`hFill`: from `IHint j`, `HS` from its pending drops (`hs_own`), `w169` (the record's buffer zeroed) and
`Reader::fill` of eleven words to 1920 (`FvPG.fill_pre`, `FvPG.fill_out`): `A178`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPHWalks
open X86.Pilot.FvPG (FW fw_of bodyFW fa_eq keepR_reg wAt g16_nat guest_fw guest_body fill_pre fill_out)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem nH_eq {m : MachineData} {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8}
    (h : (hintsPre j).run (guestOf m) = some ((hd, ops, l, hs), rest)) : nH m = hd.getD 2 0 := by
  obtain ⟨g1, h1⟩ := FvPHd.hd_run h
  unfold nH
  rw [h1]

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms}

/-- **A hint record's read**: from 169 to `fill`'s return at 178. -/
theorem hFill : HFill M k K Kn Kc := by
  intro hp hc m hpre j st hA
  obtain ⟨hlt, ⟨⟨hd, ops, l, hs⟩, rest, hrun, hrd, hhd, hops, hhs, hrbx⟩, hp24, hr12, hr15, hown⟩ := hA.inv
  have hB := hA.bd
  have hS := hs_own hown hhs hops
  have hl0 : HL m j hd ops l hs rest st.data.dmem := ⟨hrun, by rw [← nH_eq hrun]; exact hlt, hhd, hops, hhs⟩
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hk := hB.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 178)).toBitVec
  have hm := E_match hB.rsp (Host.addrOf (k + 178)).toBitVec
  ok_split f169 with sp rg di si dx kp ww
  refine walk_then hp w169 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hs1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 8, 16), (0, 1936, 1980)]) :=
    fw_of hm1 hwf ww rfl (by decide) rfl
  have hdi : reg st1.data .rdi = fa m 10608 := (hm1.regs .rdi _ di).trans hr15
  have hsi : reg st1.data .rsi = fa m 1920 := (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 1920))
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 11 := hm1.regs .rdx _ dx
  have hrd1 := FvPG.RdAt.keep hpre hrd hs1 (by decide)
  have hw1 : word st1.data.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - rest.length) := wAt hrd1.ws (.head _)
  have hw2 : word st1.data.dmem (fa m 10616) = BitVec.ofNat 64 rest.length := wAt hrd1.ws (.tail _ (.head _))
  have pre := fill_pre hpre (hk.trans hk1) hsp1 hdi hsi hdx (by decide) (by decide) (by decide) (by decide) hw1
    hw2 hrd.le
  refine call_leaf hpc1 hc.fill pre fun st2 hpc2 hsp2 hpost => ?_
  have hpost' := hpost
  obtain ⟨-, -, -, hal, hso, hsv⟩ := hpost
  have hSf : ReaderFill.selfOf st1.data = fa m 10608 := hdi
  have hO : ReaderFill.outOf st1.data = fa m 1920 := hsi
  have hN : ReaderFill.nOf st1.data = 11 := by
    unfold ReaderFill.nOf; rw [show st1.data.regs.get64 .rdx = BitVec.ofNat 64 11 from hdx]; rfl
  have hLn : ReaderFill.lenOf st1.data = rest.length := by
    unfold ReaderFill.lenOf
    rw [hSf, FvPNode.fa_add, hw2]
    exact Nat.mod_eq_of_lt (by have := hrd.le; have := hpre.gLt; omega)
  have hK : ReaderFill.kOf st1.data ≤ 11 := by unfold ReaderFill.kOf; rw [hN]; omega
  rw [hSf, hO] at hso
  have g := g16_nat hpre
  have fs := FvPNode.fa_nat hpre (o := 10608) (by omega)
  have fo := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have hso' : SameOutside st1.data.dmem st2.data.dmem (FW m [(0, 10624, 10640), (0, 1936, 1980)]) :=
    hso.mono fun q hq => by
      rcases hq with h | h
      · rw [inRange_iff (by rw [fs]; omega), fs] at h
        exact ⟨(0, 10624, 10640), .head _, by dsimp only; omega, by dsimp only; omega⟩
      · rw [inRange_iff (by rw [fo]; omega), fo] at h
        exact ⟨(0, 1936, 1980), .tail _ (.head _), by dsimp only; omega, by dsimp only; omega⟩
  have hs2 : SameOutside st.data.dmem st2.data.dmem
      (FW m [(0, 8, 16), (0, 1936, 1980), (0, 10624, 10640), (0, 1936, 1980)]) :=
    (hs1.trans hso').mono fun q hq => by
      rcases hq with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
      · exact ⟨p, List.mem_append_left _ hp, h⟩
      · exact ⟨p, List.mem_append_right [(0, 8, 16), (0, 1936, 1980)] hp, h⟩
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  have hB2 := bodyFW hpre hB st2.pc hsp2' (hsv.2.2.trans hm1.df) hs2 (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hk2
  obtain ⟨hl2, hS2, h24⟩ := hl_fw hpre hl0 hS hs2 (by decide) hk2
  have hK2 := keepF_fw hpre hs2 (by decide) hk2
  have hcs : ∀ r, r = .rbx ∨ r = .r12 ∨ r = .r15 → reg st2.data r = reg st.data r := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · exact (hsv.1 .rbx rfl).trans (keepR_reg hm1 kp (.head _))
    · exact (hsv.1 .r12 rfl).trans (keepR_reg hm1 kp (.tail _ (.head _)))
    · exact (hsv.1 .r15 rfl).trans (keepR_reg hm1 kp (.tail _ (.tail _ (.head _))))
  rw [hN, hLn] at hal
  have hg : ∀ j < gN m, st1.data.dmem.get? (gP m + BitVec.ofNat 64 j) = m.dmem.get? (gP m + BitVec.ofNat 64 j) :=
    fun j hj => (hs1 _ fun hq => guest_fw hpre hq (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩) hj rfl).trans (guest_body hpre hB.fr j hj)
  have fout : 44 ≤ rest.length → _ := fun h44 => fill_out (o := 1920) (n := 11) hpre hpost' hdi hsi hdx (by decide)
    hw1 hw2 hrd.le hrd.sfx hg h44
  refine .done _ ⟨hd, ops, l, hs, rest, hpc2, hB2, hl2, hS2, ?_, ?_, ?_, ?_, hal, fun h44 => (fout h44).1,
    fun h44 => ⟨?_, ?_, ?_⟩⟩
  · rw [h24, hp24, hK2.w6392]
  · rw [hcs .rbx (.inl rfl)]; exact hrbx
  · rw [hcs .r12 (.inr (.inl rfl))]; exact hr12
  · rw [hcs .r15 (.inr (.inr rfl))]; exact hr15
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (fout h44).2.1
    · exact (fout h44).2.2
  · simp only [List.length_drop]; have := hrd.le; omega
  · have e := hrd.sfx
    show rest.drop 44 = (guestOf m).drop (gN m - (rest.drop 44).length)
    rw [List.length_drop, show gN m - (rest.length - 44) = (gN m - rest.length) + 44 by have := hrd.le; omega]
    conv => lhs; rw [e]
    rw [List.drop_drop]

end

end

end X86.Pilot.FvPH
