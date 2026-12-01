module

public import X86.Pilot.BumpCall

/-!
# `Mem::bump_access_counts`: the turn through `at`

`turnA`: from the loop head, `w13` reads cell `i` and calls `at`; `A18` is the point after it returns.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData}

/-- **Back from `at`** in turn `i`. -/
structure A18 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  lt : i < nOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : st.data.regs.get64 .r12 = MOf m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = reg m .rdx
  r15 : st.data.regs.get64 .r15 = pOf m
  rbx : st.data.regs.get64 .rbx = oOf m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (i + 1)
  rax : st.data.regs.get64 .rax = cellAddr st.data.dmem (MOf m) (cAt m i)
  clt : cAt m i / 65536 < lenAt st.data.dmem (MOf m)
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = m.df
  eff : Eff m.dmem st.data.dmem (MOf m) (Xs m)
  inv : MemInv st.data.dmem (MOf m)
  hdr : HdrApart st.data.dmem (MOf m)
  dec : memOf st.data.dmem (MOf m) = (mdl m i).2.ensure (cAt m i)
  out : u32s st.data.dmem (oOf m) i = (mdl m i).1

omit [AllocModel] [XHostV] in
theorem ws_bound {p : Nat × BitVec 64} (hp : p ∈ ws m) : 16 ≤ p.1 ∧ p.1 + 8 ≤ 72 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩

omit [AllocModel] [XHostV] in
theorem fw_nat {B : BitVec 64} {o j : Nat} (hB : NoWrap B 72) (h : o + j < 72) :
    (B + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = B.toNat + o + j := by
  unfold NoWrap at hB
  rw [X86.Sym.toNat_add_ofNat _ _ (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
    X86.Sym.toNat_add_ofNat _ _ (by omega)]

theorem turnA {k : Nat} (hp' : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post)
    (hpre : BumpPre m) {i : Nat} {st : MachineState} (hI : Inv k m i st) : Eventually (stepX) (A18 k m i) st := by
  have hp := P.of hpre
  obtain ⟨g1, g2, g3, g4⟩ := geo hp
  have hi := hI.lt
  have mF := win_mapped hp hI.eff (a := F m) (k := 72) (by rw [g2]; omega_only [g3]) (by rw [g2]; omega_only [g3])
  have hCn := slot_nw hp.cN hi
  have mC : Mapped st.data.dmem (pOf m + BitVec.ofNat 64 (4 * i)) 4 := kept_of hI.eff (fun j hj => by
      have := hp.cM (4 * i + j) (by omega_only [hi, hj])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this)
    fun j hj => (hp.cX _ (slot_in hp.cN hi hj)).1
  have aFC : Apart (F m) 72 (pOf m + BitVec.ofNat 64 (4 * i)) 4 := apart_of_out mF.2 (by decide) (by decide)
    fun j hj h => by
      obtain ⟨hk, he⟩ := inRange_eq h
      have hw := frame_win hp hk
      rw [he] at hw
      exact (hp.cX _ (slot_in hp.cN hi hj)).2.1 hw
  rw [Apart] at aFC
  let E := Env.ofMachine st.data [(F m, 72), (pOf m + BitVec.ofNat 64 (4 * i), 4)] (fun _ => 0)
    (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := by env_with [mF, ⟨mC, hCn⟩] [aFC]
  have h15 := hI.r15
  have h13 := hI.r13
  have h12 := hI.r12
  have hm : Match E S13 st.data := by match_with using [S13] [hI.rsp, h15, h13] []
  ok_split w13_ok with hk0 hsi hdi hbp hsp h0 hww hrg
  walk_open hp' w13 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF8 : NoWrap (F m) 8 := mF.2.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff hF8]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only at h1 h2; omega
  have hY1 : ∀ q, InRange (F m) 8 q → Win m q := fun q h => by
    obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact frame_win hp (by omega)
  have hN1 : ∀ q, InRange (F m) 8 q → ¬Near st.data.dmem (MOf m) q := fun q h => notNearW hp hI.eff (hY1 q h)
  obtain ⟨hi1, eB1, eM1⟩ := inv_keep hI.inv hf1 hN1 hp.mc.hNw hk1
  have he1 : Eff m.dmem st1.data.dmem (MOf m) (Xs m) :=
    hI.eff.trans (eff_keep hI.inv hf1 hN1 (fun q h => .inl (hY1 q h)) hp.mc.hNw hk1)
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = MOf m := (reg_of hm1 hdi).trans h12
  have hsi1 : st1.data.regs.get64 .rsi = wordN st.data.dmem (pOf m + BitVec.ofNat 64 (4 * i)) 4 := by
    rw [reg_of hm1 hsi]
    show E.load 1 0 4 = _
    rw [load_eqN (r := 1) rfl mC (by decide), BitVec.add_zero]
  have hbp1 : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (i + 1) := by
    rw [reg_of hm1 hbp]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) _ = _
    rw [h13, show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    have hn32 := hp.n32
    omega_only [hi, hn32]
  have hc : ExecAt.cOf st1.data = cAt m i := by
    unfold ExecAt.cOf
    rw [show reg st1.data .rsi = _ from hsi1, (agreeC hp hI.eff hi).wdN (Nat.le_refl _)]
    exact Nat.mod_eq_of_lt (wordN4_lt (hp.cM.shift (by omega_only [hi])))
  have hP : ExecAt.Pre st1.data := atPre hp hsp1 hdi1 (hm1.df.trans hI.df) he1 hi1
  refine call_leaf hpc1 hat hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hg, hu, huo, hlt, hax, hext, hsv⟩ := hq
  have hM : ExecAt.MOf st1.data = MOf m := hdi1
  rw [hM] at hg hu huo hlt hax hsv
  rw [hc] at hu hlt hax
  have hW := w328 hp hsp1
  have b1 : (rspOf m).toNat - (stack + 4088) ≤ (W 328 st1.data).toNat := by rw [hW]; omega_only [g3]
  have b2 : (W 328 st1.data).toNat + (stack + 336) ≤ (rspOf m).toNat + 8 := by rw [hW]; omega_only [g3]
  have hYw : ∀ q, InRange (W 328 st1.data) (stack + 328) q → Win m q := fun q h => by
    obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact win_of hp b1 b2 (by omega_only [hk])
  have hext' : Ext st1.data.dmem st2.data.dmem
      (AtFr st1.data.dmem (MOf m) (InRange (W 328 st1.data) (stack + 328))) := by
    unfold ExecAt.Fr at hext; rw [hM] at hext; exact hext
  have hhd1 : HdrApart st1.data.dmem (MOf m) := fun b hb => by rw [eB1] at hb; exact hI.hdr b hb
  have hMm1 : Mapped st1.data.dmem (MOf m) 144 := by have := hP.mM; rw [hM] at this; exact this
  obtain ⟨hi2, hh2, hdec2, he12⟩ := at_eff (X := Xs m) hi1 hhd1 hMm1 hp.mc.hNw hp.mc.hG hg hu huo hext'
    (fun q h => notNearW hp he1 (hYw q h)) fun q h => .inl (hYw q h)
  -- what `at` keeps: a byte data memory in `st1`, missing the `Mem` and `at`'s window
  have keep2 : ∀ q, ¬Near st1.data.dmem (MOf m) q → ¬InRange (W 328 st1.data) (stack + 328) q →
      (st1.data.dmem.get? q).isSome → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 h3 =>
    hext' q (notAtFr hp.mc.hNw h1 h2) h3
  have hWn : NoWrap (W 328 st1.data) (stack + 328) := by unfold NoWrap; omega_only [b2]
  have W1 : WordsAt st1.data.dmem (F m) (ws m) := hI.words.keep hf1 fun p hpw j hj h => by
    obtain ⟨o1, o2⟩ := ws_bound hpw
    rw [inRange_iff hF8, fw_nat mF.2 (by omega_only [o2, hj])] at h
    omega_only [h, o1]
  have W2 : WordsAt st2.data.dmem (F m) (ws m) := words_ext W1 hext' fun p hpw j hj => by
    obtain ⟨o1, o2⟩ := ws_bound hpw
    have e := fw_nat mF.2 (o := p.1) (j := j) (by omega_only [o2, hj])
    have hw : Win m (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_win hp (by omega_only [o2, hj])
    refine ⟨notAtFr hp.mc.hNw (notNearW hp he1 hw) fun h => ?_, by
      have := (mF.1.of_kept hk1) (p.1 + j) (by omega_only [o2, hj])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact this⟩
    rw [inRange_iff hWn, e, hW, g2] at h
    omega_only [h, o1, g3]
  have hn32 := hp.n32
  refine ⟨hpc2, hi, by rw [hsp2, hsp1], (hsv.1 .r12 rfl).trans ((reg_all hm1 hk0 (by simp)).trans h12),
    (hsv.1 .r13 rfl).trans ((reg_all hm1 hk0 (by simp)).trans h13),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 hk0 (by simp)).trans hI.r14),
    (hsv.1 .r15 rfl).trans ((reg_all hm1 hk0 (by simp)).trans h15),
    (hsv.1 .rbx rfl).trans ((reg_all hm1 hk0 (by simp)).trans hI.rbx), (hsv.1 .rbp rfl).trans hbp1, hax, hlt, W2,
    hsv.2.2.trans (hm1.df.trans hI.df), he1.trans he12, hi2, hh2, hdec2.trans (by rw [eM1, hI.dec]), ?_⟩
  rw [← hI.out]
  refine u32s_congr fun j hj => ?_
  have hin : InRange (oOf m) (4 * nOf m) (oOf m + BitVec.ofNat 64 j) := inRange_self hp.oN (by omega_only [hj, hi])
  have hX := hp.oX _ hin
  have hs1 : (st1.data.dmem.get? (oOf m + BitVec.ofNat 64 j)).isSome :=
    he1.kept _ hX.1 (hp.oM j (by omega_only [hj, hi]))
  rw [keep2 _ (notNearO hp he1 hin) (fun h => hX.2.1 (hYw _ h)) hs1]
  exact hf1 _ fun h => hX.2.1 (hY1 _ h)

end

end X86.Pilot.Bump
