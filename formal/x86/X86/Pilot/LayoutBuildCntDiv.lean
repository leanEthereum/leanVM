module

public import X86.Pilot.LayoutBuildCntDefs
public import X86.Pilot.LayoutBuildGenWalks
public import X86.Pilot.LayoutBuildSplitEnv

/-!
# `cpu::layout::build`: a row count (`cntDiv`)

`LayoutBuildGenWalks.w353` from `AtR 353 i i` to the `DIV` (region 1 table `i`'s rows' header in the execution,
region 2 its row length's byte in the switch table), then the `DIV` (`D359`): RAX `row_counts()[i]`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildCWalks X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem zext_len : ∀ i : Fin 6, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (rowLens.getD i.val 1)) =
    BitVec.ofNat 64 (rowLens.getD i.val 1) ∧ 4 ≤ rowLens.getD i.val 1 ∧ rowLens.getD i.val 1 < 256 := by
  decide +kernel

theorem idx24 : ∀ i : Fin 6, BinOp.apply .mul .W64 (BinOp.apply .add .W64
    (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 i.val)) (BinOp.apply .mul .W64
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 i.val)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (24 * i.val) ∧ UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val := by
  decide +kernel

theorem udivN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x / y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

section
variable [AllocModel] [XHost]

/-- The environment of `w353` at index `i`. -/
def E353 (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(B0 m, 760), (execP m + BitVec.ofNat 64 (56 + 24 * i), 24), (tbl swL + BitVec.ofNat 64 i, 1)]
    (fun _ => 0) 0

/-- **A row count**: from `AtR 353 i i` past the `DIV`. -/
theorem cntDiv {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap i : Nat} {st : MachineState} (h : Pre D TP m) (htt : TT D m)
    (hA : AtR D V k m B t Pd pcap 353 i i st) :
    Eventually stepX (fun st' => AtR D V k m B t Pd pcap 360 i i st' ∧
      reg st'.data .rax = BitVec.ofNat 64 (nRows m i)) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have kp := hT.bd.kp
  have i6 := hA.i6
  have eM : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have eN : NoWrap (execP m) 248 := h.hNw (execP m, 248) (by simp [hdrs])
  have eW : Apart (execP m) 248 (W D m) (wN D + 8) := h.hW (execP m, 248) (by simp [hdrs])
  have hs : (tbl swL, 6) ∈ ttabs := by simp [ttabs]
  have sM := htt.map _ hs
  have sN := htt.nw _ hs
  have sW := htt.win _ hs
  have sE := htt.hdr _ hs (execP m, 248) (by simp [hdrs])
  dsimp only at sM sN sW sE
  unfold NoWrap at eN sN
  unfold Apart at eW sW sE
  have r0 := hN.r0
  have big := hN.big
  have hb0 := hN.b0
  have hw := hN.w
  rw [hw] at eW sW
  have e1 : (execP m + BitVec.ofNat 64 (56 + 24 * i)).toNat = (execP m).toNat + (56 + 24 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have e2 : (tbl swL + BitVec.ofNat 64 i).toNat = (tbl swL).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hwf : (E353 m st.data i).WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩,
      ⟨(eM.shift (o := 56 + 24 * i) (n' := 24) (by omega)).of_kept hk0, by unfold NoWrap; omega⟩,
      ⟨(sM.shift (o := i) (n' := 1) (by omega)).of_kept hk0, by unfold NoWrap; omega⟩]
      [e1, e2, eW, sW, sE, r0, big, hb0, i6] using [E353]
  obtain ⟨ix1, ix2⟩ := idx24 ⟨i, i6⟩
  dsimp only at ix1 ix2
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrcx : st.data.regs.get64 .rcx = execP m + 56#64 := hA.rcx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i := hA.r14
  have hm : Match (E353 m st.data i) LayoutBuildGenWalks.S353 st.data := by
    match_with using [LayoutBuildGenWalks.S353] [hrsp, hrcx, hr14] [i6]
    all_goals first
      | (show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
            (UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .r14)) (BinOp.apply .mul .W64
              (UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
         rw [hrcx, hr14, ix1, Env.base_eq (r := 1) rfl]
         simp only [BinOp.apply, low_W64, ext_W64]
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add])
      | (show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .r14)) (tbl swL) = _
         rw [hr14, ix2, Env.base_eq (r := 2) rfl]
         simp only [BinOp.apply, low_W64, ext_W64]
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_comm])
  ok_split LayoutBuildGenWalks.w353_ok with a_cs a_k a_ax a_dx a_di a_sp a_m a_rg
  walk_open hp LayoutBuildGenWalks.w353 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a_m
  -- RAX the rows' length, RDI the row length.
  have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (rowsL m i) := by
    refine (hm1.regs .rax _ a_ax).trans ?_
    show (E353 m st.data i).load 1 16 8 = _
    rw [E353, load_eq (r := 1) rfl ((eM.shift (o := 56 + 24 * i) (n' := 24) (by omega)).of_kept hk0) (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : word st.data.dmem (execP m + BitVec.ofNat 64 (56 + 24 * i + 16)) =
        word m.dmem (execP m + BitVec.ofNat 64 (56 + 24 * i + 16)) := word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hdrByte h kp (b := (execP m, 248)) (by simp [hdrs]) (by simp only; omega)
    rw [e]
    unfold rowsL ew
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨zx, l4, l256⟩ := zext_len ⟨i, i6⟩
  dsimp only at zx l4 l256
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (rowLens.getD i 1) := by
    refine (hm1.regs .rdi _ a_di).trans ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (sM i (by omega))
    have hs1 := htt.sAt i i6
    rw [wordN1_get hb] at hs1
    show UnOp.apply (.zext .W8) .W32 ((E353 m st.data i).load 2 0 1) = _
    rw [eload1 (b := b) (by
      rw [show (E353 m st.data i).base 2 = tbl swL + BitVec.ofNat 64 i from Env.base_eq rfl, BitVec.add_zero]
      exact (tabByte h htt kp (x := (tbl swL, 6)) hs (j := i) (by simp only; omega)).trans hb), hs1, zx]
  have hdx : st1.data.regs.get64 .rdx = 0#64 := hm1.regs .rdx _ a_dx
  have hcs1 := hm1.calleeSaved a_cs
  have hsp1 : rspOf st1.data = F m := (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN))
  -- The `DIV`.
  have hk1 : Kept m.dmem st1.data.dmem := by rw [hd1]; exact hk0
  have hwf2 : (Env.ofMachine st1.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk1, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp1 : st1.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp1.trans (fB hN).symm
  have hm2 : Match (Env.ofMachine st1.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildCWalks.ST st1.data := by
    match_with using [LayoutBuildCWalks.ST] [hrsp1] []
  ok_split v359_div with hd k0 ax0 sp0 m0 rg0
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd
  have hdp : (divD .W64 .rdi :: code.drop 360).IsInfixAt Host.prog (k + 359) :=
    List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 360).IsInfixAt code 359 from ⟨[], by decide +kernel⟩)
      hp.1 (List.cons_ne_nil _ _)
  have hpc1' : st1.pc = Host.addrOf (k + 359) := hpc1
  rcases st1 with ⟨d1, pc1⟩
  dsimp only at hpc1' hd1 hax hdi hdx hcs1 hsp1 hk1
  subst hpc1'
  refine Eventually.bind (div_ok rfl hdp hwf2 hm2 hS' ?_ ?_) fun st2 ⟨hm3, hpc3⟩ => .done _ ?_
  · rw [get_low64]; show (d1.regs.get64 .rdx).toNat = 0; rw [hdx]; rfl
  · rw [get_low64]; show (d1.regs.get64 .rdi).toNat ≠ 0; rw [hdi, BitVec.toNat_ofNat]
    show rowLens.getD i 1 % 2 ^ 64 ≠ 0
    omega
  have hD : D359 = S' := by unfold D359; rw [hS']; rfl
  rw [← hD] at hm3
  have hd3 : st2.data.dmem = d1.dmem := hm3.dmem_eq hwf2 m0
  have kr : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      st2.data.regs.get64 r = d1.regs.get64 r := fun r hr => keepR' hm3 k0 hr
  have hd31 : st2.data.dmem = st.data.dmem := hd3.trans hd1
  have hdf : st2.data.df = st.data.df := hm3.df.trans hm1.df
  have hk2 : Kept st.data.dmem st2.data.dmem := by rw [hd31]; exact Kept.refl _
  have ts2 : TS D V m B t Pd pcap [] (LA B t) (DoneB t) st2.data :=
    TS.frame h hT ⟨by rw [hd31]; exact hT.bd.cf.words, by rw [hdf]; exact hT.bd.cf.df, by rw [hd31]; exact hk0⟩ hk2
      (fun a _ => by rw [hd31]) (by rw [hd31]; exact hT.fw) (by rw [hd31]; exact hT.ordAt)
  refine ⟨⟨hpc3, i6, (reg_of hm3 sp0).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ts2,
    fun j hj => by rw [hd31]; exact hA.ob j hj, fun j hj => by rw [hd31]; exact hA.nr j hj⟩, ?_⟩
  · exact (kr .rbx (by simp)).trans ((hcs1 .rbx rfl).trans hA.rbx)
  · exact (kr .rbp (by simp)).trans ((hcs1 .rbp rfl).trans hA.rbp)
  · exact (kr .r12 (by simp)).trans ((hcs1 .r12 rfl).trans hA.r12)
  · exact (kr .r13 (by simp)).trans ((hcs1 .r13 rfl).trans hA.r13)
  · exact (kr .rsi (by simp)).trans ((keepR' hm1 a_k (by simp)).trans hA.rsi)
  · exact (kr .r14 (by simp)).trans ((hcs1 .r14 rfl).trans hA.r14)
  · exact (kr .rcx (by simp)).trans ((keepR' hm1 a_k (by simp)).trans hA.rcx)
  · refine (reg_of hm3 ax0).trans ?_
    show BinOp.apply .udiv .W64 (d1.regs.get64 .rax) (d1.regs.get64 .rdi) = _
    rw [hax, hdi, udivN (by unfold rowsL; exact BitVec.isLt _) (by omega)]
    rfl

end

end

end X86.Pilot.LayoutBuild
