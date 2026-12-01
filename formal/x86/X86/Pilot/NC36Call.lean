module

public import X86.Pilot.NC36CallPre

/-!
# The claim blocks task: `eq_part` for claim `i`

`w18` checks `i < claims.len()` (its trap excluded by `e ≤ claims.len()`), loads `claims[i]`'s point, length and
offset and `lane_vars`, and calls `eq_part` with the result's slot at 8 in the frame; `Cur` is the point after it
returns: claim `i`'s `gamma` in a fresh block, the slots before `i` as they were.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.FromSums (none_of_kept)

@[expose] public section

def eqPL : Label := X86.Code.F.Basis_eq_part_396ddf76.sym

section
variable [XHostV] [AllocModel]

/-- **Claim `i`'s `eq_part`**: from the head to `eq_part`'s return. -/
theorem toCall {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqPL) BasisEq.Pre BasisEq.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H18 k m i st) :
    Eventually (stepX) (fun st' => ∃ p c, st'.pc = Host.addrOf (k + 29) ∧ Cur m i p c st'.data) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hH.bs.cf.kept
  have h1 := hH.si
  have h2 := hH.ie
  have hen := hpre.en
  have hiL : i < 2 ^ 64 := Nat.lt_trans h2 (reg m .rdx).isLt
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hcs := hpre.cs i h1 h2
  let E := Env.ofMachine st.data [(R 80 m, 88), (cP m + BitVec.ofNat 64 (8 * i), 8), (lvP m, 8), (clm m i, 32)]
    (fun _ => 0) (Host.addrOf (k + 29)).toBitVec
  have hwf : E.WF := envH hpre hk h1 h2 _
  have hro : ∀ {a : BitVec 64} {n : Nat}, Ro m a n → ∀ o, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun hr o ho =>
    ro_word hpre (Nat.le_of_lt h2) hH.bs.fr hr ho
  have hcaM : Mapped st.data.dmem (cP m + BitVec.ofNat 64 (8 * i)) 8 := (hpre.cA.map.shift (by omega)).of_kept hk
  have hca : word st.data.dmem (cP m + BitVec.ofNat 64 (8 * i)) = clm m i := by
    have h := hro hpre.cA (8 * i) (by omega)
    exact h
  have h0 : Match E (init [88, 8, 8, 32] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine
    ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S18 st.data := by
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := cP m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show st.data.regs.get64 .r13 = cP m from hH.rg.r13,
        show st.data.regs.get64 .r14 = BitVec.ofNat 64 i from hH.rg.r14, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
    · show st.data.regs.get64 .r15 = _
      rw [Env.base_eq (b := lvP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hH.rg.r15
    · show E.load 1 0 8 = _
      rw [Env.base_eq (b := clm m i) (n := 32) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        load_eq (r := 1) rfl hcaM (by decide), BitVec.add_zero]
      exact hca
  have h14 : E.regs .r14 = BitVec.ofNat 64 i := hH.rg.r14
  have hbp : E.regs .rbp = BitVec.ofNat 64 (nC m) := hH.rg.rbp
  refine walk_then hp w18 hwf ?_ hH.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.regs .r14) (E.regs .rbp) = true := hl.2.1.1
    rw [h14, hbp, BasisEq.eqNat (b := nC m) hiL (cw m 16).isLt, decide_eq_true_eq] at h
    omega
  have hm1 : Match E w18.S1 st1.data := hl.1
  have hpc1 := hl.2.2
  ok_split w18_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf o17 (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hR8W : ∀ a, InRange (R 80 m) 8 a → InRange (W 488 m) (stack + 488) a := fun a h =>
    inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m i) :=
    (hH.bs.fr.trans hf1).mono fun a h => h.elim id fun h => .inr (.inr (.inl (hR8W a h)))
  have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a :=
    MallocKit.live_eq hf1 fun j hj h => not_inRange_of_apart ((apartRG hpre).symm.mono (Nat.le_refl _)
      (by decide)) base_nw (hFn.mono (by decide)) hj h
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data :=
    CallFrame.walk hH.bs.cf hm1 hwf o17 (r := 0) (sz := 88) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ o13).trans (ptr0 rfl)
  have hld3 : ∀ o, o + 8 ≤ 32 → E.load 3 o 8 = word m.dmem (clm m i + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 3) rfl (hcs.map.of_kept hk) ho).trans (hro hcs o ho)
  have hsi : reg st1.data .rsi = ptP m i := (hm1.regs .rsi _ o11).trans (hld3 8 (by decide))
  have hdx : reg st1.data .rdx = word m.dmem (clm m i + BitVec.ofNat 64 16) :=
    (hm1.regs .rdx _ o10).trans (hld3 16 (by decide))
  have hcx : reg st1.data .rcx = word m.dmem (clm m i + BitVec.ofNat 64 24) :=
    (hm1.regs .rcx _ o9).trans (hld3 24 (by decide))
  have hdi : reg st1.data .rdi = R 80 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ o12).trans (eval_ptr rfl 8)
  have h8 : reg st1.data .r8 = BitVec.ofNat 64 6 := hm1.regs .r8 _ o14
  have h9 : reg st1.data .r9 = word m.dmem (lvP m + BitVec.ofNat 64 0) :=
    (hm1.regs .r9 _ o15).trans ((load_eq (r := 2) rfl (hpre.lvR.map.of_kept hk) (by decide)).trans
      (hro hpre.lvR 0 (by decide)))
  rw [BitVec.add_zero] at h9
  have hP := preCall hpre h1 h2 hkm hfr1 (hm1.df.trans hH.bs.cf.df) hsp1 hdi hsi hdx h8 h9
  have eo : BasisEq.outOf st1.data = R 80 m + BitVec.ofNat 64 8 := hdi
  have eW : (W 408 st1.data).toNat = (rspOf m).toNat - (stack + 488) := by
    unfold W
    rw [hsp1, toNat_below (by omega_only [g0, g2]), g2]
    omega_only [g0]
  have eO : (R 80 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 72 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  obtain ⟨hFm1, -⟩ := frame_ok hpre hkm
  let X : BitVec 64 → Prop := fun a => InRange (BasisEq.outOf st1.data) 24 a ∨ InRange base size a ∨
    InRange (W 408 st1.data) (stack + 408) a ∨ st1.data.dmem.get? a = none
  have hX : ∀ w ∈ ws m, ∀ j < 8, ¬X (R 80 m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j) := by
    intro w hw j hj hx
    have ho : 32 ≤ w.1 ∧ w.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hn' := hFn
    unfold NoWrap at hn'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h | h | h
    · rw [eo, inRange_iff (by omega_only [eO, g0, g3]), eO, toNat_add_ofNat _ _ (by omega_only [hn', ho, hj]),
        g2] at h
      omega_only [h, g0, ho, hj]
    · exact not_inRange_of_apart (apartRG hpre) hFn base_nw (by omega) h
    · rw [inRange_iff (by omega_only [eW, g0, g3]), eW, toNat_add_ofNat _ _ (by omega_only [hn', ho, hj]),
        g2] at h
      omega_only [h, g0, ho, hj]
    · have := hFm1 (w.1 + j) (by omega)
      rw [h] at this
      exact absurd this (by decide)
  refine CallFrame.step hcf1 hpc1 heq hP (X := X) (fun _ hq => ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨BasisEq.ptrO st1.data st2.data, BasisEq.capO st1.data st2.data,
      hpc2, ?_⟩
  obtain ⟨hlen, hcl, hc63, hp0, hF, hlp, htb, hlv', hfr2, hsv⟩ := hq
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hs6 : BasisEq.sOf st1.data = 6 := by unfold BasisEq.sOf; rw [h8]; rfl
  have he : BasisEq.eOf st1.data = lv m := by unfold BasisEq.eOf; rw [h9]; rfl
  have hlenR : BasisEq.lenR st1.data = G m := by unfold BasisEq.lenR G; rw [he, hs6]
  rw [hlenR] at hlen hcl htb
  have hG := G_pos m
  have hn0 : 0 < BasisEq.capO st1.data st2.data * 16 := by omega
  have hY : ∀ a, X a → InRange base size a ∨ InRange (W 488 m) (stack + 496) a ∨ st1.data.dmem.get? a = none ∨
      InRange (outE m i) (40 * (eOf m - i)) a := by
    intro a h
    rcases h with h | h | h | h
    · rw [eo] at h
      exact .inr (.inl (inW_sub hpre (Nat.le_refl _) (by omega_only [eO, g0]) (by omega_only [eO, g0]) h))
    · exact .inl h
    · exact .inr (.inl (inW_sub hpre (Nat.le_refl _) (by omega_only [eW, g0]) (by omega_only [eW, g0]) h))
    · exact .inr (.inr (.inl h))
  have hd1 : Done m st1.data.dmem i := Done.keep hpre hk hH.bs.done h1 (Nat.le_of_lt h2) hf1
    (fun a h => .inr (.inl (BasisEq.inR_mono (hR8W a h) (by omega_only [])))) hk1 fun q _ => hlv1 q
  have hne : ∀ a, (st1.data.dmem.get? a).isSome → a ≠ BasisEq.ptrO st1.data st2.data := fun a ha he => by
    have h0 := hF.2.1 0 hn0
    rw [BitVec.add_zero, ← he] at h0
    rw [h0] at ha
    exact absurd ha (by decide)
  have hd2 : Done m st2.data.dmem i := Done.keep hpre hkm hd1 h1 (Nat.le_of_lt h2) hfr2 hY hk2
    fun q hq => hlv' q (hne q hq) hq
  have hpt : ∀ k' < kq m i, ptA st1.data.dmem (ptP m i + BitVec.ofNat 64 (16 * 6)) k' =
      ptA m.dmem (ptP m i + BitVec.ofNat 64 (16 * 6)) k' := by
    intro k' hk'
    have h6 : 6 ≤ plen m i := by
      rcases Nat.lt_or_ge (plen m i) 6 with h | h
      · exfalso
        unfold kq BasisEq.midN at hk'
        simp only [h, ↓reduceIte, Nat.sub_self] at hk'
        omega
      · exact h
    have hr := hpre.pt i h1 h2 h6
    unfold ptA
    rw [show (16 * 6 : Nat) = 96 from rfl, ← add_ofNat_add (ptP m i + BitVec.ofNat 64 96) (16 * k') 8,
      ro_word hpre (Nat.le_of_lt h2) hfr1 hr (o := 16 * k') (by omega),
      ro_word hpre (Nat.le_of_lt h2) hfr1 hr (o := 16 * k' + 8) (by omega)]
  have hoff : BasisEq.offOf st1.data = offC m i := by unfold BasisEq.offOf; rw [hcx]; rfl
  have hn : BasisEq.nOf st1.data = plen m i := by unfold BasisEq.nOf; rw [hdx]; rfl
  have hpP : BasisEq.pP st1.data = ptP m i := hsi
  rw [resT_eq, hpP, hn, hoff, hs6, he] at htb
  refine ⟨h1, h2, ⟨rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
      (hcs2 .rbx rfl).trans ((hm1.calleeSaved o6 .rbx rfl).trans hH.rg.rbx),
      (hcs2 .rbp rfl).trans ((hm1.calleeSaved o6 .rbp rfl).trans hH.rg.rbp),
      (hcs2 .r12 rfl).trans ((hm1.calleeSaved o6 .r12 rfl).trans hH.rg.r12),
      (hcs2 .r13 rfl).trans ((hm1.calleeSaved o6 .r13 rfl).trans hH.rg.r13),
      (hcs2 .r14 rfl).trans ((hm1.calleeSaved o6 .r14 rfl).trans hH.rg.r14),
      (hcs2 .r15 rfl).trans ((hm1.calleeSaved o6 .r15 rfl).trans hH.rg.r15)⟩,
    ⟨hcf2, hd2, (hfr1.trans hfr2).mono fun a h => ?_, fun a ha => ?_⟩, ?_, ?_, ?_, hcl, hc63,
    ⟨hp0, hF.1, hF.2.2.1, hF.2.2.2, fun u hu => none_of_kept hkm (hF.2.1 u hu), hlp⟩,
    fun j hj => by have h := htb j hj; rw [resA_congr (o := offC m i) hpt j] at h; exact h,
    fun i' h1' h2' => ?_⟩
  · rcases h with h | h | h | h | h
    · exact h
    · rw [eo] at h
      exact .inr (.inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eO, g0]) (by omega_only [eO, g0]) h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eW, g0]) (by omega_only [eW, g0]) h)))
    · exact .inr (.inr (.inr (none_of_kept hkm h)))
  · rw [hlv' a (hne a (hkm a ha)) (hkm a ha), hlv1]
    exact hH.bs.lv a ha
  · show _ = BitVec.ofNat 64 (word st2.data.dmem (BasisEq.outOf st1.data)).toNat
    rw [eo]
    exact ofNatTo _
  · show _ = word st2.data.dmem (BasisEq.outOf st1.data + BitVec.ofNat 64 8)
    rw [eo, ← add_ofNat_add]
  · rw [eo, ← add_ofNat_add] at hlen
    exact hlen
  · obtain ⟨ec, ep⟩ := pc_keep hpre hkm h1 hfr2 hY h1' h2' (Nat.le_of_lt h2)
    rw [ec, ep]
    have hS := hd1.slot i' h1' h2'
    exact (AllocZeroed.fresh_apart hF hn0 hS.blk.map (by have := hS.cap; omega) hS.blk.nw).symm

end

end

end X86.Pilot.NC36Model
