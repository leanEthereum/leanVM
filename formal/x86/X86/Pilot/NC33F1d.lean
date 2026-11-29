module

public import X86.Pilot.NC33F1c

/-!
# `Lanes::fold`'s pool task, the `F128` arm: the reads of `F` and the second `row`

`sB`: `F`'s coefficient `c + j` read into the frame; the last turn (`sAL`, `sBL`) calls `row` for lane `2 m + 1`.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

section
variable [Host]

/-- **A read of `F`**: coefficient `c + j`, the loop's next head. -/
theorem sB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P69 k m i j st) : Eventually (step1 Host.exe) (P65 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB1_some hj
  unfold b1Leaf at hok
  ok_split hok with s0 rg sp ax di kp w0 w1 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := envB hpre hP.af hP.hin 0
  have hm : Match E (SB1 j) st.data := matchB hpre hP.af hP.rbx hP.rsi hP.rax hP.rdi 0
  obtain ⟨e0, e1⟩ := elemW hpre hP.af hP.hin 0
  refine walk_then hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rcx, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 16 * j, 1136 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 16 * j) (1136 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax, hm1.regs .rdi _ di, (hkr .rcx (by simp)).trans hP.rcx,
    xs_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    fs_succ (fs_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
  · rw [hw1 _ (by omega), w0, e0]
  · rw [hw1 _ (by omega), w1, e1]

/-- The second `row`'s call, from the last turn's leaf: back at 88 with `X F` and `F` in the frame. -/
theorem rowTail {k : Nat} (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st st1 : MachineState} {E : Env} (hA : AF m i st) (hxs : XS m i 8 st.data.dmem)
    (hfs : FS m i 7 st.data.dmem) (hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FR m 120 128 p ∨
      FR m 1232 1248 p)) (hw0 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1232) = (fE m i 7).1)
    (hw1 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1240) = (fE m i 7).2)
    (hpc : Stop.Ok E k st1 (.call rowL 88)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hr13 : st1.data.regs.get64 .r13 =
      st.data.regs.get64 .r13) (hdf : st1.data.df = st.data.df) (hk : Kept st.data.dmem st1.data.dmem)
    (hdi : st1.data.regs.get64 .rdi = lw m 8) (hsi : st1.data.regs.get64 .rsi = lw m 16)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) :
    Eventually (step1 Host.exe) (P88 k m i) st1 := by
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    hrbp hdf hk
  refine rcall hrow hpre hB1 hpc hsp hdi hsi hdx hcx fun st2 hpc2 hsp2 hax hdx2 hd2 hsv2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => FR m 120 128 p ∨ FR m 1232 1248 p) :=
    (hf1.trans (SameOutside.of_eq hd2 (fun _ => False))).mono fun p h => h.elim id fun h => h.elim
  refine ⟨hpc2, af_keep hpre hA hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    ((hsv2.1 .rbp rfl).trans hrbp) (hsv2.2.2.trans hdf) (hk.trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans hr13) hsp2,
    hax, hdx2, xs_keep hpre (by omega) hxs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega),
    fs_succ (fs_keep hpre (by omega) hfs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega))
      (by rw [hd2]; exact hw0) (by rw [hd2]; exact hw1)⟩

omit [Host] in
/-- The last turn's frame. -/
theorem lastFr {m : MachineData} {lim : List (Nat × Nat × Nat)} (hl : lim = [(0, 120, 128), (0, 1232, 1248)])
    {p : BitVec 64} (h : ∃ q ∈ lim, (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) :
    FR m 120 128 p ∨ FR m 1232 1248 p := by
  subst hl
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

/-- **The last turn of `F`'s loop**: past the lane's end to `row`, or to the read. -/
theorem sAL {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P65 k m i 7 st) :
    Eventually (step1 Host.exe) (fun st' => P88 k m i st' ∨ P69 k m i 7 st') st := by
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp (Host.addrOf (k + 88)).toBitVec
  have hm : Match E (SA1 7) st.data := envJ hpre hP.af.rsp _ ⟨hP.rax, hP.rdi, trivial⟩
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl m i).2) hP.r12
  have hrc := wA1L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold rowCall at hrc
  ok_split hrc with sp0 cx0 dx0 si0 di0 kp0 w0 w1 ww0
  ok_split wA1L_1 with si1 cx1 ax1 di1 sp1 kp1 m1 rg1
  refine walk_then hp wA1L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past the lane's end: `row`.
    have hz := fE_oor (hnc.mp hc1.1)
    have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
    have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wA1L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
    refine Eventually.mono (rowTail hrow hpre hP.af hP.xs hP.fs (hf1.mono fun p h => lastFr rfl h) ?_ ?_ hpc1
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
      (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 144 (by decide)).trans hP.af.w144))
      ((hm1.regs .rsi _ si0).trans ((hl 136 (by decide)).trans hP.af.w136))
      ((hm1.regs .rdx _ dx0).trans ((hl 216 (by decide)).trans hP.af.w216)) ?_) fun _ h => .inl h
    · rw [hw _ (by decide), w0, hz]; rfl
    · rw [hw _ (by decide), w1, hz]; rfl
    · rw [hm1.regs .rcx _ cx0]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [hP.rcx, lit_add1]
  · -- To the read.
    have hin : cI m i + 7 < (fl m i).2.toNat := by
      have h : (ncS 7 .r12).eval E = false := hc1.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax1, hm1.regs .rdi _ di1,
      (hm1.regs .rcx _ cx1).trans hP.rcx, (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin,
      hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- **The last read of `F`**, then `row`. -/
theorem sBL {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label rowL) WhirRow.Pre WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P69 k m i 7 st) :
    Eventually (step1 Host.exe) (P88 k m i) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + 7)), 16)]
    (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  have hwf : E.WF := envB hpre hP.af hP.hin _
  have hm : Match E (SB1 7) st.data := matchB hpre hP.af hP.rbx hP.rsi hP.rax hP.rdi _
  obtain ⟨e0, e1⟩ := elemW hpre hP.af hP.hin (Host.addrOf (k + 88)).toBitVec
  obtain ⟨hmF, -⟩ := mapF hpre hP.af.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (Fb m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hrc := wB1L_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold rowCall at hrc
  ok_split hrc with sp0 cx0 dx0 si0 di0 kp0 w0 w1 ww0
  refine walk_then hp wB1L hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
  have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wB1L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine rowTail hrow hpre hP.af hP.xs hP.fs (hf1.mono fun p h => lastFr rfl h) ?_ ?_ hpc1
    ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
    (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 144 (by decide)).trans hP.af.w144))
    ((hm1.regs .rsi _ si0).trans ((hl 136 (by decide)).trans hP.af.w136))
    ((hm1.regs .rdx _ dx0).trans ((hl 216 (by decide)).trans hP.af.w216)) ?_
  · rw [hw _ (by decide), w0, e0]
  · rw [hw _ (by decide), w1, e1]
  · rw [hm1.regs .rcx _ cx0]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    rw [hP.rcx, lit_add1]

end

end

end X86.Pilot.NC33Model
