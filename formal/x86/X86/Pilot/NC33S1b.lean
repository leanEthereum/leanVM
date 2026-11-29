module

public import X86.Pilot.NC33S1

/-!
# `Lanes::fold`'s pool task, the `F64` arm: `F` and the second `row`

`F`'s coefficient loop over `F64` words (`sA3`, `sB3`), the last turn calling `row` for lane `2 m + 1` (`sA3L`,
`sB3L`, `r8call`), back at 201 (`P201`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAt (hAt)

@[expose] public section

theorem mul8N (n : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

section
variable [Host]

omit [Host] in
theorem f8_oor {m : MachineData} {i j : Nat} (h : (fl8 m i).2.toNat ≤ cI m i + j) : f8 m i j = 0 := by
  unfold f8 hAt
  split
  · omega
  · rfl

omit [Host] in
theorem f8_in {m : MachineData} {i j : Nat} (h : cI m i + j < (fl8 m i).2.toNat) :
    f8 m i j = word m.dmem ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j))) := by
  unfold f8 hAt
  split
  · rfl
  · omega

/-- At the read of `F`'s word `c + j`, inside the lane. -/
structure P186 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 186)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (fl8 m i).1
  r12 : st.data.regs.get64 .r12 = (fl8 m i).2
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mI m i)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (cI m i + j)
  hin : cI m i + j < (fl8 m i).2.toNat
  xs : XS8 m i 8 st.data.dmem
  fs : FS8 m i j st.data.dmem

/-- Back from `row` for lane `2 m + 1` over `F64`. -/
structure P201 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 201)
  as : AS m i st
  rax : st.data.regs.get64 .rax = (gl8 m i).1
  rdx : st.data.regs.get64 .rdx = (gl8 m i).2
  xs : XS8 m i 8 st.data.dmem
  fs : FS8 m i 8 st.data.dmem

/-- An `F64` lane's word `x`: inside `self`'s buffer, apart from the frame. -/
theorem elem8 {m : MachineData} (hpre : Pre m) {P len : BitVec 64}
    (hsub : (P = 8 ∧ len = 0) ∨ ((vP m).toNat ≤ P.toNat ∧ P.toNat + 8 * len.toNat ≤ (vP m).toNat + vN m))
    {x : Nat} (hin : x < len.toNat) :
    (vP m).toNat ≤ (P + BitVec.ofNat 64 (8 * x)).toNat ∧ (P + BitVec.ofNat 64 (8 * x)).toNat + 8 ≤ (vP m).toNat + vN m ∧
      Apart (Fb m) 1280 (P + BitVec.ofNat 64 (8 * x)) 8 ∧ NoWrap (P + BitVec.ofNat 64 (8 * x)) 8 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  obtain ⟨h1, h2⟩ : (vP m).toNat ≤ P.toNat ∧ P.toNat + 8 * len.toNat ≤ (vP m).toNat + vN m := by
    rcases hsub with ⟨-, h⟩ | h
    · rw [h, show (0 : BitVec 64).toNat = 0 from rfl] at hin
      omega
    · exact h
  have v0 := hpre.vNw
  have vK := hpre.vK
  unfold NoWrap at v0
  unfold Apart at vK
  have hel : (P + BitVec.ofNat 64 (8 * x)).toNat = P.toNat + 8 * x := toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold Apart; omega
  · unfold NoWrap; omega

/-- **`row` for lane `2 m + 1` over `F64`** from a call leaf, RSP 120 into the frame. -/
theorem r8call {k : Nat} (hrow8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call row8L 201)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = lw m 16) (hsi : st1.data.regs.get64 .rsi = lw m 24)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1))
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 201) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (gl8 m i).1 → st2.data.regs.get64 .rdx = (gl8 m i).2 →
      st2.data.dmem = st1.data.dmem → Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  have hP : WhirRow8.Pre st1.data := by
    rw [WhirRow8.Pre, hsp]
    exact frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  refine call_leaf hpc hrow8 hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ ?_ hd2 hsv2
  · rw [hax, whir8Bad, hsi, hdx, hcx, hdi]
    unfold gl8 row8A
    split <;> rfl
  · rw [hdx2, whir8Bad, hsi, hdx, hcx]
    unfold gl8 row8A
    split <;> rfl

/-- **A turn of `F`'s loop over `F64`.** -/
theorem sA3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P182 k m i j st) :
    Eventually (step1 Host.exe) (fun st' => P182 k m i (j + 1) st' ∨ P186 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA3_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨h0, h1⟩, h2⟩ := hok
  unfold a3Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 kp0 wa0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 cx1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  have hm : Match E (SA3 j) st.data := envJ hpre hP.as.rsp _ ⟨hP.rax, trivial⟩
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl8 m i).2) hP.r12
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := f8_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 8 * j, 1128 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 8 * j) (1128 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0,
      ws_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      ws_succ (ws_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
    rw [hw1 _ (by omega), wa0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (fl8 m i).2.toNat := by
      have h : (ncS j .r12).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2,
      (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- The `F` element's environment, match and word at `P186 j`. -/
theorem envB3 {m : MachineData} (hpre : Pre m) {k i j : Nat} {st : MachineState} (hP : P186 k m i j st)
    (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8)] (fun _ => 0)
      ret).WF ∧
    Match (Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8)] (fun _ => 0)
      ret) (SB3 j) st.data ∧
    (Sym.load 1 0 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)),
      8)] (fun _ => 0) ret) = f8 m i j := by
  have hk := hP.as.bs.fix.kept
  obtain ⟨h1, h2, a1, hn⟩ := elem8 (P := (fl8 m i).1) (len := (fl8 m i).2) hpre (fl8_sub hpre hP.as.isStk _) hP.hin
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hmel := (mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hk
  refine ⟨Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmel, hn⟩, trivial⟩ (by simp [a1]), ?_, ?_⟩
  · have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8)]
        (fun _ => 0) ret) (init [1280, 8] [(.rsp, .ptr 0 128), (.rax, .lit j)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.as.rsp.trans (eval_ptr rfl 128).symm, hP.rax, trivial⟩ trivial trivial
        trivial
    have h1 := h0.withAlias (x := bA8) (r := 1) (o := 0) (by
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)) = _
      rw [hP.rbx, hP.rcx, mul8N, Env.base_eq (b := (fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j))) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      simp)
    exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)
  · unfold NoWrap at hn
    show Env.load _ 1 0 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_zero, f8_in hP.hin,
      roX hpre (Nat.le_of_lt hP.as.bs.lt) hP.as.bs.frame hpre.vNw hpre.oV.symm hpre.vK h1 (by omega)]

/-- **A read of `F` over `F64`.** -/
theorem sB3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P186 k m i j st) : Eventually (step1 Host.exe) (P182 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB3_some hj
  unfold b3Leaf at hok
  ok_split hok with s0 rg sp ax kp w0 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8)]
    (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB3 hpre hP 0
  refine walk_then hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 8 * j, 1128 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 8 * j) (1128 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax,
    ws_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    ws_succ (ws_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
  rw [hw1 _ (by omega), w0, e0]

/-- The second `row`'s call over `F64` from the last turn's leaf. -/
theorem row8Tail {k : Nat} (hrow8 : Spec (Labels.label row8L) WhirRow8.Pre WhirRow8.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st st1 : MachineState} {E : Env} (hA : AS m i st) (hxs : XS8 m i 8 st.data.dmem)
    (hfs : FS8 m i 7 st.data.dmem) (hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FR m 120 128 p ∨
      FR m 1176 1184 p)) (hw0 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1176) = f8 m i 7)
    (hpc : Stop.Ok E k st1 (.call row8L 201)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hr13 : st1.data.regs.get64 .r13 =
      st.data.regs.get64 .r13) (hdf : st1.data.df = st.data.df) (hk : Kept st.data.dmem st1.data.dmem)
    (hdi : st1.data.regs.get64 .rdi = lw m 16) (hsi : st1.data.regs.get64 .rsi = lw m 24)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) :
    Eventually (step1 Host.exe) (P201 k m i) st1 := by
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    hrbp hdf hk
  refine r8call hrow8 hpre hB1 hpc hsp hdi hsi hdx hcx fun st2 hpc2 hsp2 hax hdx2 hd2 hsv2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => FR m 120 128 p ∨ FR m 1176 1184 p) :=
    (hf1.trans (SameOutside.of_eq hd2 (fun _ => False))).mono fun p h => h.elim id fun h => h.elim
  refine ⟨hpc2, as_keep hpre hA hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    ((hsv2.1 .rbp rfl).trans hrbp) (hsv2.2.2.trans hdf) (hk.trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans hr13) hsp2,
    hax, hdx2, ws_keep hpre (by omega) hxs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega),
    ws_succ (ws_keep hpre (by omega) hfs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega))
      (by rw [hd2]; exact hw0)⟩

end

end

end X86.Pilot.NC33Model
