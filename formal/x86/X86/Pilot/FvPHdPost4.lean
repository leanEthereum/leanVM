module

public import X86.Pilot.FvPHdPg2

/-!
# `leanvm_fv_prove`'s guest: the program at 556

`fromRet`: from `Program::from`'s return at 545 (`s545`), the first word and byte to 6152 (`w554`): the cut at 556
(`IDec`), the program at 6152 holding the model's stacked bytecode's header (a fresh block of `16 n` words) and IV
(`stackedL_eq`, `gpD_eq` over the instructions read).
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks X86.Pilot.FvPMem
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **From `Program::from`'s return** to the cut at 556. -/
theorem fromRet (hp : Placed code k) (hpre : Pre K Kn M m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {st : MachineState} (hbd : Body K m st)
    (hw : WordsAt st.data.dmem (G m) [(48, iP m), (88, reg m .rcx), (256, oP m), (264, reg m .r9)])
    {c : CompiledV} (hcmp : compiledOf (guestOf m) = some c) (hops : OpsAt st.data.dmem (fa m 480) c.ops)
    (hn0 : c.ops.length ≠ 0) (hcnt : c.ops.length ≤ 2 ^ 30)
    (hown : Own K m st.data (l0 (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488))
      (word st.data.dmem (fa m 6384)) (word st.data.dmem (fa m 6392)) (word st.data.dmem (fa m 6400))))
    {hs : List (Nat × List HintV)} (hhs : HintsAt st.data.dmem (fa m 6384) hs)
    (hfr : ∀ i < 40 * c.ops.length, m.dmem.get? (ptrAt st.data.dmem (fa m 480) + BitVec.ofNat 64 i) = none)
    {mc : MachineData} (ha : AtFrom m st.data.dmem mc) (hbx : reg mc .rbx = fa m 11792) {st' : MachineState}
    (hpc' : st'.pc = Host.addrOf (k + 545)) (hsp' : rspOf st'.data = rspOf mc + 8#64)
    (hpost : IsaFrom.Post mc st'.data) : Eventually stepX (At k K m 556 (IDec K m)) st' := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have hpost' := hpost
  obtain ⟨-, h104, h120, hnz, hfresh, hlive, -, hiv, -, -, hso, hsv⟩ := hpost
  have hkm : Kept m.dmem mc.dmem := hbd.kept.trans ha.kept
  have hk' : Kept m.dmem st'.data.dmem := hkm.trans hsv.2.1
  have hX1 : SameOutside st.data.dmem st'.data.dmem (Fz K m) := fz_from hpre hbd.kept ha hso
  obtain ⟨hP, hN⟩ := pn_of ha
  rw [hops.len] at hN
  have hout : IsaFrom.outOf mc = fa m 11792 := ha.rdi
  have himg : ImageLoaded mc := img_at hpre fun q hq =>
    (ha.wr q fun hw => hq (.inl (wrF_wr hpre hw))).trans (hbd.fr q hq)
  refine s545 hp hpre hmc hbd hops.vec ha hbx hpc' hsp' hpost' fun st2 hpc2 hsp2 hdf2 hk2 hs2 hcp2 hbx2 hr14 hrbp => ?_
  have hk2' : Kept m.dmem st2.data.dmem := hk'.trans hk2
  have hwf := E_wf hpre hk2' (0 : BitVec 64)
  have hm : Match (E m st2.data 0) S554 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E_base m st2.data _ 16).symm), hbx2.trans ((fa_ptr m 6161).symm.trans (E_base m st2.data _ 6177).symm),
      trivial⟩ trivial trivial trivial
  ok_split f554 with sp _rg ww _l1 _l2
  refine walk_then hp w554 hwf (by walk_ret) hpc2 hm ⟨fun st3 hh => ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (InRange (fa m 6152) 9) := by
    have h := hm3.sameOutside_range hwf ww (r := 0) (sz := 19680) (lo := 6168) (hi := 6177) rfl
      ((reg0 hpre hk2').2.mono (by decide)) (by decide)
    rw [show G m - 16#64 + BitVec.ofNat 64 6168 = fa m 6152 by unfold fa; bv_omega] at h
    exact h
  have hk3 : Kept m.dmem st3.data.dmem := hk2'.trans (hm3.kept hwf)
  have hsp3 : rspOf st3.data = G m := (hm3.regs .rsp _ sp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  have hX : SameOutside st.data.dmem st3.data.dmem (Fz K m) := (hX1.trans hs2).trans hs3 |>.mono fun q hq => by
    rcases hq with (h | h) | h
    · exact h
    · rcases h with h | h
      · exact fz_in hpre (o := 6161) (n := 223) (.inr (.inl ⟨by decide, by decide⟩)) h
      · exact h.1
    · exact fz_in hpre (o := 6152) (n := 9) (.inr (.inl ⟨by decide, by decide⟩)) h
  -- The copy: st3's bytes from 6161 are st''s from 11801.
  have hs3' : ∀ o, 6161 ≤ o → o < 6384 →
      st3.data.dmem.get? (fa m o) = st'.data.dmem.get? (fa m (o + 5640)) := by
    intro o h1 h2
    have f := FvPNode.fa_nat hpre (o := 6152) (by omega)
    have fo := FvPNode.fa_nat hpre (o := o) (by omega)
    rw [hs3 _ fun h => by rw [inRange_iff (by rw [f]; omega_only [n2, n3, hkl, hkn]), f, fo] at h; omega]
    have := hcp2 (o - 6161) (by omega)
    rwa [FvPNode.fa_add, FvPNode.fa_add, show 6161 + (o - 6161) = o by omega,
      show 11801 + (o - 6161) = o + 5640 by omega] at this
  have hmp : ∀ o n, o + n ≤ 19664 → 0 < n → Mapped st3.data.dmem (fa m o) n := fun o n h hn =>
    (FvPNode.frm hpre hk3 h hn).1
  have hmq : ∀ o n, o + n ≤ 19664 → 0 < n → Mapped st'.data.dmem (fa m o) n := fun o n h hn =>
    (FvPNode.frm hpre hk' h hn).1
  have cw : ∀ o, 6161 ≤ o → o + 8 ≤ 6384 →
      word st3.data.dmem (fa m o) = word st'.data.dmem (fa m (o + 5640)) := by
    intro o h1 h2
    have hb : bytesOf st3.data.dmem (fa m o) 8 = bytesOf st'.data.dmem (fa m (o + 5640)) 8 := by
      unfold bytesOf
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      rw [FvPNode.fa_add, FvPNode.fa_add, hs3' (o + i) (by omega) (by omega),
        show o + i + 5640 = o + 5640 + i by omega]
    have := word_of_bytesOf hb (hmq _ 8 (by omega) (by omega)) (hmp _ 8 (by omega) (by omega)) (o := 0) (by omega)
    rwa [BitVec.add_zero, BitVec.add_zero] at this
  have hcap : word st3.data.dmem (fa m 6256) = BitVec.ofNat 64 (16 * c.ops.length) := by
    rw [cw 6256 (by omega) (by omega), ← hN, ← h104, hout, FvPNode.fa_add]
  have hptr : word st3.data.dmem (fa m 6264) = IsaFrom.stP mc st'.data := by
    rw [cw 6264 (by omega) (by omega)]; unfold IsaFrom.stP; rw [hout, FvPNode.fa_add]
  have hlen : word st3.data.dmem (fa m 6272) = BitVec.ofNat 64 (16 * c.ops.length) := by
    rw [cw 6272 (by omega) (by omega), ← hN, ← h120, hout, FvPNode.fa_add]
  have h16 : (BitVec.ofNat 64 (16 * c.ops.length)).toNat = 16 * c.ops.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlv : live st3.data.dmem = live st'.data.dmem := live_congr fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, n8, n9, -⟩ := nums hpre
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    have f := FvPNode.fa_nat hpre (o := 6152) (by omega)
    rw [hs3 _ fun h => by rw [inRange_iff (by rw [f]; omega_only [n2, n3, hkl, hkn]), f, hq] at h; omega,
      hs2 _ fun h => ?_]
    rcases h with h | h
    · have f' := FvPNode.fa_nat hpre (o := 6161) (by omega)
      rw [inRange_iff (by rw [f']; omega_only [n2, n3, hkl, hkn]), f', hq] at h; omega
    · exact h.2.2.1 (by rw [inRange_iff base_nw, hq]; omega)
  -- The program's bytes: those at 11792.
  have h9 := b554 hpre hk2' hm3 hr14 hrbp (hmq 11792 9 (by omega) (by omega))
  have hb3 : ∀ o, 6152 ≤ o → o < 6384 →
      st3.data.dmem.get? (fa m o) = st'.data.dmem.get? (fa m (o + 5640)) := by
    intro o h1 h2
    by_cases ho : 6161 ≤ o
    · exact hs3' o ho h2
    · have := h9 (o - 6152) (by omega)
      rwa [show 6152 + (o - 6152) = o by omega, show 11792 + (o - 6152) = o + 5640 by omega] at this
  have hch : SameOutside st.data.dmem st3.data.dmem (fun q => FzW K m q ∨ st.data.dmem.get? q = none) :=
    ((fzw_from hpre ha hso).trans hs2).trans hs3 |>.mono fun q hq => by
      rcases hq with (h | h) | h
      · exact h
      · rcases h with h | h
        · exact .inl (fzw_in hpre (o := 6161) (n := 223) (.inr (.inl ⟨by decide, by decide⟩)) h)
        · exact .inl (fzw_of h.1 h.2.2.2)
      · exact .inl (fzw_in hpre (o := 6152) (n := 9) (.inr (.inl ⟨by decide, by decide⟩)) h)
  refine .done _ ⟨hpc3, ?_, ⟨c, hcmp, ?_, ?_, ?_⟩, hw.keep hX fun p hp' j hj => ?_, ?_⟩
  · exact body_fz hpre hbd st3.pc hsp3 (hm3.df.trans hdf2) hX hk3
  · -- The stacked bytecode's vector.
    rw [show fa m 6152 + 104#64 = fa m 6256 from FvPNode.fa_add m 6152 104]
    have hc0 : capAt st3.data.dmem (fa m 6256) = 16 * c.ops.length := by unfold capAt; rw [hcap, h16]
    have hpa : ptrAt st3.data.dmem (fa m 6256) = IsaFrom.stP mc st'.data := by
      unfold ptrAt; rw [FvPNode.fa_add]; exact hptr
    have hla : lenAt st3.data.dmem (fa m 6256) = 16 * c.ops.length := by
      unfold lenAt; rw [FvPNode.fa_add, hlen, h16]
    rw [hN] at hlive hfresh
    refine ⟨Nat.le_of_eq (hla.trans hc0.symm), by rw [hc0]; omega,
      fun hc' => ⟨by rw [hpa]; exact hnz, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hpa, hc0, hlv, hlive]; congr 1; omega
    · rw [hpa, hc0, show 16 * c.ops.length * 8 = 128 * c.ops.length by omega]
      exact hfresh.2.2.1.of_kept (hk2.trans (hm3.kept hwf))
    · rw [hpa, hc0, show 16 * c.ops.length * 8 = 128 * c.ops.length by omega]; exact hfresh.1
    · rw [hpa, hc0, show 16 * c.ops.length * 8 = 128 * c.ops.length by omega]; exact hfresh.2.2.2
    · rw [hpa, hc0, show 16 * c.ops.length * 8 = 128 * c.ops.length by omega]
      have hn0 : 0 < c.ops.length := by rw [hc0] at hc'; omega
      exact ByteVecKit.fresh_apart hfresh.2.1 hfresh.1 (FvPNode.frm hpre hkm (o := 6256) (n := 24) (by omega)
        (by omega)).1 (by omega) (by omega)
  · rw [show fa m 6152 + 104#64 = fa m 6256 from FvPNode.fa_add m 6152 104]
    unfold lenAt; rw [FvPNode.fa_add, hlen, h16]; rfl
  · -- The IV.
    rw [show fa m 6152 + 128#64 = fa m 6280 from FvPNode.fa_add m 6152 128]
    have hb : bytesAt st3.data.dmem (fa m 6280) 32 = bytesAt st'.data.dmem (fa m 11920) 32 := by
      unfold bytesAt
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      rw [FvPNode.fa_add, FvPNode.fa_add, hs3' (6280 + i) (by omega) (by omega),
        show 6280 + i + 5640 = 11920 + i by omega]
    rw [hb, ivb (hmq 11920 32 (by omega) (by omega)) fun j hj => by
      rw [FvPNode.fa_add, show 11920 + 8 * j = 11792 + (128 + 8 * j) by omega, ← FvPNode.fa_add, ← hout]
      exact hiv j hj]
    show ivBytes (HasherModel.keccak256L (IsaFrom.tagB ++ (IsaFrom.stackedL mc.dmem (IsaFrom.gpD mc.dmem)
      (IsaFrom.progP mc) (IsaFrom.nOf mc)).flatMap ByteVecKit.le8)) = _
    rw [hP, hN, FvPGuest.stackedL_eq (fun e he => FvPGuest.gpD_eq himg he) fun pc hpc => ?_]
    · rfl
    · have hop := hops.op pc hpc
      have hg : c.ops.getD pc [] = c.ops[pc] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc, Option.getD_some]
      rw [hg]
      refine ⟨(opAt_keep fun i hi => ha.wr _ fun hw' => ?_).trans hop.1, hop.2.2⟩
      have := wrF_data hpre hw'
      rw [← add_ofNat_add, hfr _ (by omega)] at this
      cases this
  · -- The arguments' words.
    show ¬Fz K m (fa m p.1 + BitVec.ofNat 64 j)
    rw [FvPNode.fa_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    refine fz_frame hpre ?_ (by unfold frame; rcases hp' with rfl | rfl | rfl | rfl <;> omega)
    rcases hp' with rfl | rfl | rfl | rfl <;> omega
  · -- The program's drop pending.
    exact FvPPg.pgOwnX hpre (pgIn_of hpre hbd.kept (hbd.df.trans hpre.stk.df) rfl rfl rfl rfl rfl hown hops hn0 hcnt
      hhs ha hpost' hb3 hch hlv (hk2.trans (hm3.kept hwf)) ((hm3.df.trans hdf2).trans hpre.stk.df))

end

end

end X86.Pilot.FvPHd
