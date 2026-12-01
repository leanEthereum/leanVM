module

public import X86.Pilot.NC33F1

/-!
# `Lanes::fold`'s pool task, the `F128` arm: the loops to the second `row`

`x_at` number `j + 1` (`sX`), the last (`sXL`); `F`'s coefficient loop, one turn at a known index (`sA` to the read or
past the lane's end, `sB` the read), the last turn calling `row` for lane `2 m + 1` (`sAL`, `sBL`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

theorem shl4 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

theorem lit_add1 (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

section
variable [XHostV]

theorem xs_succ {m : MachineData} {i j : Nat} {d : DataMem} (h : XS m i j d)
    (h0 : word d (Fb m + BitVec.ofNat 64 (992 + 16 * j)) = (xE m i j).1)
    (h1 : word d (Fb m + BitVec.ofNat 64 (1000 + 16 * j)) = (xE m i j).2) : XS m i (j + 1) d := fun e he => by
  rcases Nat.lt_or_ge e j with h' | h'
  · exact h e h'
  · obtain rfl : e = j := by omega
    exact ⟨h0, h1⟩

omit [XHostV] in
theorem fs_succ {m : MachineData} {i j : Nat} {d : DataMem} (h : FS m i j d)
    (h0 : word d (Fb m + BitVec.ofNat 64 (1120 + 16 * j)) = (fE m i j).1)
    (h1 : word d (Fb m + BitVec.ofNat 64 (1128 + 16 * j)) = (fE m i j).2) : FS m i (j + 1) d := fun e he => by
  rcases Nat.lt_or_ge e j with h' | h'
  · exact h e h'
  · obtain rfl : e = j := by omega
    exact ⟨h0, h1⟩

omit [XHostV] in
theorem fE_oor {m : MachineData} {i j : Nat} (h : (fl m i).2.toNat ≤ cI m i + j) : fE m i j = (0, 0) := by
  unfold fE hAt2
  split
  · omega
  · rfl

omit [XHostV] in
theorem fE_in {m : MachineData} {i j : Nat} (h : cI m i + j < (fl m i).2.toNat) :
    fE m i j = (word m.dmem ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))),
      word m.dmem ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j) + 8))) := by
  unfold fE hAt2
  split
  · rfl
  · omega

omit [XHostV] in
theorem lim2 (a b c d : Nat) : ∀ p ∈ [((0 : Nat), a, b), (0, c, d)], p.1 = 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

omit [XHostV] in
theorem lim1 (a b : Nat) : ∀ p ∈ [((0 : Nat), a, b)], p.1 = 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  rfl

/-- The frame's environment with the state of a walk family's start. -/
theorem envJ {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hsp : rspOf st.data = Fb m + BitVec.ofNat 64 128) (ret : BitVec 64) {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun p : Reg64 × Sym => st.data.regs.get64 p.1 =
      p.2.eval (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret)) regs) :
    Match (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret)
      ((init [1280] ((.rsp, .ptr 0 128) :: regs)).withAlign 0 5) st.data := by
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret) (init [1280] ((.rsp, .ptr 0 128) :: regs))
      st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 128).symm, hr⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)

/-- **`x_at` number `j + 1`**: coefficient `j` stored. -/
theorem sX {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7) (st : MachineState) (hP : P56 k m i j st) :
    Eventually (stepX) (P56 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wX_some hj
  unfold xLeaf at hok
  ok_split hok with hstop hrg hdi hsi hdx hsp h14 h15 hkp h992 h1000 hww
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp (Host.addrOf (k + 56)).toBitVec
  have hm : Match E (SX j) st.data := envJ hpre hP.af.rsp _ ⟨hP.r14, hP.r15, trivial⟩
  refine walk_then hp hw hwf (by simp only [AllOf, hstop, Stop.RetOk, and_true]; rfl) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 16 * j, 1008 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m (992 + 16 * j) (1008 + 16 * j) p :=
    fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine xcall hxat hpre hB1 hP.af.nstk hpc1 hsp1 ((hm1.regs .rdi _ hdi).trans hP.rbx)
    ((hm1.regs .rsi _ hsi).trans hP.r12) (j := j + 1) ((hm1.regs .rdx _ hdx).trans (addJ_eval h13 _))
    fun st2 hpc2 hsp2 hax hdx2 hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 16 * j, 1008 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) ∨ FR m 0 120 p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
    · unfold FR at *; omega
  have hA2 : AF m i st2 := af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2
  have hfk : ∀ o, 120 ≤ o → o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st1.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf2 (by omega) fun p hp => by
    unfold FR at hp; omega
  refine ⟨hpc2, hA2, (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r12 rfl).trans ((hkr .r12 (by simp)).trans hP.r12), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h14),
    (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h15), hax, hdx2, xs_succ ?_ ?_ ?_⟩
  · exact xs_keep hpre (by omega) hP.xs (hf1.trans hf2) fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · unfold FR at *; omega
  · rw [hfk _ (by omega) (by omega), hw1 _ (by omega), h992]; exact hP.rax
  · rw [hfk _ (by omega) (by omega), hw1 _ (by omega), h1000]; exact hP.rdx

/-- At `F`'s coefficient loop's head, index `j`. -/
structure P65 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (fl m i).1
  r12 : st.data.regs.get64 .r12 = (fl m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i)
  xs : XS m i 8 st.data.dmem
  fs : FS m i j st.data.dmem

/-- At the read of `F`'s coefficient `c + j`, inside the lane. -/
structure P69 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (fl m i).1
  r12 : st.data.regs.get64 .r12 = (fl m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (cI m i + j)
  hin : cI m i + j < (fl m i).2.toNat
  xs : XS m i 8 st.data.dmem
  fs : FS m i j st.data.dmem

/-- **The last `x_at`'s value**, then `F`'s loop. -/
theorem sXL {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P56 k m i 7 st) : Eventually (stepX) (P65 k m i 0) st := by
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp 0
  have hm : Match E (SX 7) st.data := envJ hpre hP.af.rsp _ ⟨hP.r14, hP.r15, trivial⟩
  ok_split wXL_ok with hsp hkp hax hdi hcx h1104 h1112 hww hrg
  refine walk_then hp wXL hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1104, 1120)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) →
      FR m 1104 1120 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wXL.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ hax, hm1.regs .rdi _ hdi, ?_, xs_succ ?_ ?_ ?_,
    fun e he => absurd he (Nat.not_lt_zero _)⟩
  · rw [hm1.regs .rcx _ hcx]
    exact (hl 152 (by decide)).trans hP.af.w152
  · exact xs_keep hpre (by omega) hP.xs hf1 fun p hp => by have := hX1 p hp; unfold FR at *; omega
  · rw [hw1 _ (by omega), h1104]; exact hP.rax
  · rw [hw1 _ (by omega), h1112]; exact hP.rdx

end

end

end X86.Pilot.NC33Model
