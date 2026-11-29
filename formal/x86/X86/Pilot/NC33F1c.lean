module

public import X86.Pilot.NC33F1b

/-!
# `Lanes::fold`'s pool task, the `F128` arm: `F`'s coefficients and the second `row`

`sA`: a turn of `F`'s loop, to the read or past the lane's end (a zero coefficient); `sB`: the read; the last turn calls
`row` for lane `2 m + 1` (`sAL`, `sBL`, `rcall`), back at 88 (`P88`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

section
variable [Host]

/-- Back from `row` for lane `2 m + 1`: `X F` and `F` in the frame. -/
structure P88 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 88)
  af : AF m i st
  rax : st.data.regs.get64 .rax = (gl m i).1
  rdx : st.data.regs.get64 .rdx = (gl m i).2
  xs : XS m i 8 st.data.dmem
  fs : FS m i 8 st.data.dmem

/-- **`row` for lane `2 m + 1`** from a call leaf, RSP 120 into the frame. -/
theorem rcall {k : Nat} (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post) {m : MachineData} (hpre : Pre m)
    {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hpc : Stop.Ok env k st1 (.call rowL 88))
    (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) (hdi : st1.data.regs.get64 .rdi = lw m 8)
    (hsi : st1.data.regs.get64 .rsi = lw m 16) (hdx : st1.data.regs.get64 .rdx = lw m 32)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 88) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (gl m i).1 → st2.data.regs.get64 .rdx = (gl m i).2 →
      st2.data.dmem = st1.data.dmem → Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  have hP : WhirRow.Pre st1.data := by
    rw [WhirRow.Pre, hsp]
    exact frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  refine call_leaf hpc hrow hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ ?_ hd2 hsv2
  · rw [hax, whirBad, hsi, hdx, hcx, hdi]
    unfold gl rowA
    split <;> rfl
  · rw [hdx2, whirBad, hsi, hdx, hcx]
    unfold gl rowA
    split <;> rfl

/-- The element read at `P69 j`: inside `self`'s buffer, apart from the frame. -/
theorem elemF {m : MachineData} (hpre : Pre m) {i j : Nat} (hs : stk m = false)
    (hin : cI m i + j < (fl m i).2.toNat) :
    let el := (fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))
    (vP m).toNat ≤ el.toNat ∧ el.toNat + 16 ≤ (vP m).toNat + vN m ∧ Apart (Fb m) 1280 el 16 ∧ NoWrap el 16 := by
  intro el
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hsub : ((fl m i).1 = 8 ∧ (fl m i).2 = 0) ∨ ((vP m).toNat ≤ (fl m i).1.toNat ∧
      (fl m i).1.toNat + 16 * (fl m i).2.toNat ≤ (vP m).toNat + vN m) := fl_sub hpre hs _
  obtain ⟨h1, h2⟩ : (vP m).toNat ≤ (fl m i).1.toNat ∧
      (fl m i).1.toNat + 16 * (fl m i).2.toNat ≤ (vP m).toNat + vN m := by
    rcases hsub with ⟨-, h⟩ | h
    · rw [h, show (0 : BitVec 64).toNat = 0 from rfl] at hin
      omega
    · exact h
  have v0 := hpre.vNw
  have vK := hpre.vK
  unfold NoWrap at v0
  unfold Apart at vK
  have hel : el.toNat = (fl m i).1.toNat + 16 * (cI m i + j) := toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold Apart; omega
  · unfold NoWrap; omega

/-- **A turn of `F`'s loop**: past the lane's end, a zero coefficient; else to the read. -/
theorem sA {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P65 k m i j st) :
    Eventually (step1 Host.exe) (fun st' => P65 k m i (j + 1) st' ∨ P69 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA1_some hj
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  unfold a1Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 di0 kp0 wa0 wb0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 si1 sp1 kp1 m1
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp 0
  have hm : Match E (SA1 j) st.data := envJ hpre hP.af.rsp _ ⟨hP.rax, hP.rdi, trivial⟩
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl m i).2) hP.r12
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past the lane's end.
    rw [c0] at hcs
    rw [s0] at hpc1
    have hz := fE_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rcx, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 16 * j, 1136 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 16 * j) (1136 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax0, hm1.regs .rdi _ di0,
      (hkr .rcx (by simp)).trans hP.rcx,
      xs_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      fs_succ (fs_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
    · rw [hw1 _ (by omega), wa0, hz]; rfl
    · rw [hw1 _ (by omega), wb0, hz]; rfl
  · -- To the read.
    rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (fl m i).2.toNat := by
      have h : (ncS j .r12).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    refine ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, ?_, ?_, ?_, (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin,
      hd ▸ hP.xs, hd ▸ hP.fs⟩
    · simp only [beq_iff_eq] at h2
      exact hm1.regs .rax _ h2
    · simp only [beq_iff_eq] at h3
      exact hm1.regs .rdi _ h3
    · exact (hm1.regs .rcx _ (beq_iff_eq.mp (List.all_eq_true.mp h4 .rcx (by simp)))).trans hP.rcx

/-- The element's environment and match at `P69 j`: the frame, the element. -/
theorem envB {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hP : AF m i st)
    (hin : cI m i + j < (fl m i).2.toNat) (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16)] (fun _ => 0)
      ret).WF := by
  obtain ⟨h1, h2, a1, hn⟩ := elemF hpre hP.nstk hin
  obtain ⟨hmF, hnF⟩ := mapF hpre hP.bs.fix.kept
  exact Env.wf_of ⟨⟨hmF, hnF⟩, ⟨(mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hP.bs.fix.kept, hn⟩, trivial⟩
    (by simp [a1])

/-- The element's words: `F`'s coefficient `c + j`. -/
theorem elemW {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hP : AF m i st)
    (hin : cI m i + j < (fl m i).2.toNat) (ret : BitVec 64) :
    (Sym.load 1 0 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)),
      16)] (fun _ => 0) ret) = (fE m i j).1 ∧
    (Sym.load 1 8 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)),
      16)] (fun _ => 0) ret) = (fE m i j).2 := by
  obtain ⟨h1, h2, a1, hn⟩ := elemF hpre hP.nstk hin
  have hk := hP.bs.fix.kept
  have hmel := (mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hk
  have hie : i ≤ eOf m := Nat.le_of_lt hP.bs.lt
  unfold NoWrap at hn
  rw [fE_in hin]
  constructor
  · show Env.load _ 1 0 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_zero,
      roX hpre hie hP.bs.frame hpre.vNw hpre.oV.symm hpre.vK h1 (by omega)]
  · show Env.load _ 1 8 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j) + 8)).toNat =
        ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))).toNat + 8 := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, toNat_add_ofNat _ _ (by omega)]
    rw [roX hpre hie hP.bs.frame hpre.vNw hpre.oV.symm hpre.vK (by omega) (by omega)]

theorem matchB {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : AF m i st)
    (hbx : st.data.regs.get64 .rbx = (fl m i).1)
    (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (cI m i + j))
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)) (hdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j)
    (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16)]
      (fun _ => 0) ret) (SB1 j) st.data := by
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16)]
      (fun _ => 0) ret) (init [1280, 16] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rdi, .lit j)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm, hax, hdi, trivial⟩ trivial trivial
      trivial
  have h1 := h0.withAlias (x := bA) (r := 1) (o := 0) (by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 4)) = _
    rw [hbx, hsi, shl4, Env.base_eq (b := (fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))) (n := 16) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp)
  exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)

end

end

end X86.Pilot.NC33Model
