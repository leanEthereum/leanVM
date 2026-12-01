module

public import X86.Pilot.NC37Sew

/-!
# `induce_basis`' tables task: `low`'s padding, then the second `tensor`

`w125` back from the first `tensor`: `L8 = (2^lo + 7) & !7`; equal to `2^lo`, straight to the second `tensor`; larger,
`spec_extend_with` (`sew`) and `w134` to it; smaller never (the truncation's store refuted); the bounds checks
`lo <= mu <= mu + 1` excluded (`s125`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

theorem mask8 : ∀ n < 59, BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ n)) (BitVec.ofNat 64 7))
    (BitVec.ofNat 64 2305843009213693944) = BitVec.ofNat 64 ((2 ^ n + 7) / 8 * 8) := by
  decide +kernel

section
variable [Labels] (E : Env)

theorem ev_cmp (op : CmpOp) (a b : Sym) : (SBool.cmp op .W64 a b).eval E = CmpOp.apply op .W64 (a.eval E) (b.eval E) :=
  rfl
theorem ev_not (a : SBool) : (SBool.not a).eval E = !a.eval E := rfl
theorem ev_and (a b : SBool) : (SBool.and a b).eval E = (a.eval E && b.eval E) := rfl
theorem ev_or (a b : SBool) : (SBool.or a b).eval E = (a.eval E || b.eval E) := rfl
theorem ev_bin (op : BinOp) (a b : Sym) : (Sym.bin op .W64 a b).eval E = BinOp.apply op .W64 (a.eval E) (b.eval E) :=
  rfl
theorem ev_lit (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl
theorem ev_load (r o : Nat) : (Sym.load r o 8).eval E = E.load r o 8 := rfl
theorem ev_reg (q : Reg64) : (Sym.reg q).eval E = E.regs q := rfl

end

section
variable [XHostV] [AllocModel]

/-- The environment of `w125` and `w134`: the frame, `&lo`'s and `&log_msg_cols`' cells. -/
abbrev E125 (m d : MachineData) (r : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 384), (loP m, 8), (muP m, 8)] (fun _ => 0) r

theorem e125 {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {tb : List (Nat × BitVec 64)}
    {d : MachineData} (hq : QS m i bl tb d) (h14 : reg d .r14 = B m + BitVec.ofNat 64 216) (r : BitVec 64)
    (hfw : ∀ q ∈ tb, q.1 + 8 ≤ 384) :
    (E125 m d r).WF ∧ (E125 m d r).load 1 0 8 = BitVec.ofNat 64 (lo m) ∧
      (E125 m d r).load 2 0 8 = BitVec.ofNat 64 (mu m) ∧ (∀ q ∈ tb, (E125 m d r).load 0 q.1 8 = q.2) ∧
      Match (E125 m d r) S134 d := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hq.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have lM := hpre.loR.map.of_kept hk
  have mM := hpre.muR.map.of_kept hk
  have a1 := hpre.loR.w
  have a2 := hpre.muR.w
  have a3 := hpre.ml
  unfold Apart at a1 a2 a3
  rw [g1] at a1 a2
  have hwf : (E125 m d r).WF := by
    env_with [⟨hFm, hFn⟩, ⟨lM, hpre.loR.nw⟩, ⟨mM, hpre.muR.nw⟩] [g0, g2, g3, a1, a2, a3]
  have hie := hq.ie
  have hl1 : (E125 m d r).load 1 0 8 = BitVec.ofNat 64 (lo m) := by
    rw [load_eq (r := 1) rfl lM (by decide), BitVec.add_zero]
    have h : word d.dmem (loP m) = word m.dmem (loP m) := by
      have := ro_word hpre (Nat.le_of_lt hie) hq.bs.fr hpre.loR (o := 0) (by decide)
      simpa only [add_ofNat_zero] using this
    rw [h]
    unfold lo
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl2 : (E125 m d r).load 2 0 8 = BitVec.ofNat 64 (mu m) := by
    rw [load_eq (r := 2) rfl mM (by decide), BitVec.add_zero]
    have h : word d.dmem (muP m) = word m.dmem (muP m) := by
      have := ro_word hpre (Nat.le_of_lt hie) hq.bs.fr hpre.muR (o := 0) (by decide)
      simpa only [add_ofNat_zero] using this
    rw [h]
    unfold mu
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl0 : ∀ q ∈ tb, (E125 m d r).load 0 q.1 8 = q.2 := fun q hq' => by
    rw [load_eq (r := 0) rfl hFm (hfw q hq')]
    exact hq.tw q hq'
  have hal0 : ((E125 m d r).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  refine ⟨hwf, hl1, hl2, hl0, ?_⟩
  have h0 : Match (E125 m d r) (init [384, 8, 8] [(.r12, .ptr 0 288), (.r14, .ptr 0 216), (.rsp, .ptr 0 16)]) d :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hq.r12.trans (eval_ptr rfl 288).symm, h14.trans (eval_ptr rfl 216).symm, hq.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
  refine ((h0.withAlign hal0).withAlias ?_).withAlias ?_
  · show (E125 m d r).load 0 32 8 = _
    rw [Env.base_eq (b := loP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
      load_eq (r := 0) rfl hFm (by decide)]
    exact hq.bs.fw (32, loP m) (by simp [NC37Model.fw])
  · show (E125 m d r).load 0 40 8 = _
    rw [Env.base_eq (b := muP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
      load_eq (r := 0) rfl hFm (by decide)]
    exact hq.bs.fw (40, muP m) (by simp [NC37Model.fw])

/-- The bounds checks `mu < lo` and `mu > mu + 1` never trap. -/
theorem chk_ult {E : Env} {m : MachineData} (hpre : Pre m) (h2 : E.load 2 0 8 = BitVec.ofNat 64 (mu m))
    (h1 : E.load 1 0 8 = BitVec.ofNat 64 (lo m)) (h : (SBool.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8)).eval E = true) :
    False := by
  have hm64 := hpre.mu64
  have hlm := hpre.lm
  rw [ev_cmp, ev_load, ev_load, h2, h1, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_only [hm64]), Nat.mod_eq_of_lt (by omega_only [hm64, hlm])] at h
  simp only [decide_eq_true_eq] at h
  omega

theorem chk_gt {E : Env} {m : MachineData} (hpre : Pre m) (h2 : E.load 2 0 8 = BitVec.ofNat 64 (mu m))
    (hb : E.regs .rbx = BitVec.ofNat 64 (mu m + 1))
    (h : (SBool.and (.not (.cmp .ult .W64 (.load 2 0 8) (.reg .rbx)))
      (.not (.cmp .eq .W64 (.load 2 0 8) (.reg .rbx)))).eval E = true) : False := by
  have hm64 := hpre.mu64
  rw [ev_and, ev_not, ev_not, ev_cmp, ev_cmp, ev_load, ev_reg, h2, hb, ultN, eqN, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hm64]), Nat.mod_eq_of_lt (by omega_only [hm64])] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-- What a walk writing only the call's return slot keeps of a `QS`. -/
theorem qs_slot {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)}
    {tb : List (Nat × BitVec 64)} {d : MachineData} (hq : QS m i bl tb d) {r : BitVec 64} {S : SState}
    {st' : MachineState} (hm1 : Match (E125 m d r) S st'.data) (hwf : (E125 m d r).WF)
    (hww : writesWithin S [(0, 8, 16)] = true) (htb : wordsAvoid tb 0 384 [(0, 8, 16)] = true) :
    Bs m i st'.data ∧ FB m i bl st'.data.dmem ∧ WordsAt st'.data.dmem (B m) tb ∧
      ∀ y ∈ bl, ∀ o, o + 8 ≤ y.2 →
        word st'.data.dmem (y.1 + BitVec.ofNat 64 o) = word d.dmem (y.1 + BitVec.ofNat 64 o) := by
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hf1 := hm1.sameOutside_within hwf hww
  have hX := fun (a : BitVec 64) (h : ∃ p ∈ ([(0, 8, 16)] : List (Nat × Nat × Nat)),
      ∃ b sz, (E125 m d r).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) =>
    wr_frame hpre (d := d) (vars := fun _ => 0) (ret := r) (R := [(B m, 384), (loP m, 8), (muP m, 8)]) rfl
      (by decide) h
  have hk1 : Kept d.dmem st'.data.dmem := hm1.kept hwf
  have hlv := live_nreg hf1 fun a h => (hX a h).2
  have hcf1 : CallFrame m (B m) (ws m) st'.data :=
    CallFrame.walk hq.bs.cf hm1 hwf hww (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hW : ∀ a, (∃ p ∈ ([(0, 8, 16)] : List (Nat × Nat × Nat)), ∃ b sz,
      (E125 m d r).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) → Wr m d.dmem i a :=
    fun a h => .inr (.inr (.inl (hX a h).1))
  refine ⟨hq.bs.gen hpre (Nat.le_of_lt hie) hcf1 (keptX_of hk1) hf1 hW (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1),
    hq.fb.gen hpre (Nat.le_of_lt hie) hk hf1 hW (fun x hx => (hq.fb.blk x hx).map.of_kept hk1) (fun x _ => hlv x.1),
    WordsAt.walk hq.tw hm1 hwf hww (r := 0) (sz := 384) rfl htb (by simp), fun y hy o ho => ?_⟩
  refine hq.fb.word hf1 hy (fun a ha hx => ?_) ho
  have := win_some hpre (by omega) (hX a hx).1.1
  rw [blk_none (hq.fb.blk y hy) ha] at this
  exact absurd this (by decide)

omit [AllocModel] in
theorem rsi_eval {E : Env} {p : BitVec 64} {l : Nat} (hp : E.regs .rbp = p) (hl : E.load 1 0 8 = BitVec.ofNat 64 l) :
    (Sym.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.load 1 0 8) (.lit 8))).eval E = p + BitVec.ofNat 64 (8 * l) := by
  rw [ev_bin, ev_bin, ev_reg, ev_load, ev_lit, hp, hl, mulN]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm]

theorem rdx_eval {E : Env} {m : MachineData} (hpre : Pre m) (h2 : E.load 2 0 8 = BitVec.ofNat 64 (mu m))
    (h1 : E.load 1 0 8 = BitVec.ofNat 64 (lo m)) :
    (Sym.bin .sub .W64 (.load 2 0 8) (.load 1 0 8)).eval E = BitVec.ofNat 64 (mu m - lo m) := by
  rw [ev_bin, ev_load, ev_load, h2, h1, subN hpre.lm]

/-- **From `spec_extend_with`'s return** to the second `tensor`'s. -/
theorem from134 {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} (st : MachineState)
    (hA : A134 k m i p cL pL st) : Eventually (stepX) (fun s => ∃ c2 p2, A152 k m i p cL pL c2 p2 s) st := by
  have hq := hA.q
  obtain ⟨hwf, hl1, hl2, -, hm⟩ := e125 hpre hq hA.r14 (Host.addrOf (k + 152)).toBitVec fun q hq' => by
    simp only [vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with (rfl | rfl) | rfl | rfl | rfl <;> (dsimp only; omega)
  refine walk_then hp w134 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w134_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
    o25 o26 o27 o28 o29 o30
  refine ⟨fun st1 hl => (chk_ult hpre hl2 hl1 hl.2.1.1).elim,
    fun st1 hl => (chk_gt hpre hl2 hA.rbx hl.2.1.1).elim, fun st1 hl => ?_⟩
  have hm1 : Match (E125 m st.data (Host.addrOf (k + 152)).toBitVec) w134.S2 st1.data := hl.1
  obtain ⟨hbs1, hfb1, htw1, hbw⟩ := qs_slot hpre hq hm1 hwf o29 (by simp [wordsAvoid, vecT])
  have hc := hA.le
  exact tensor2 htn hpre hl.2.2 hq.si hq.ie hbs1 hfb1 htw1 ((hm1.regs .rsp _ o25).trans (eval_ptr rfl 8))
    ((hm1.regs .rdi _ o24).trans (eval_ptr rfl 48)) ((hm1.regs .rsi _ o23).trans (rsi_eval hA.rbp hl1))
    ((hm1.regs .rdx _ o22).trans (rdx_eval hpre hl2 hl1))
    ((hm1.regs .r15 (.reg .r15) (keeps_reg o19 (by simp))).trans hA.r15)
    ((hm1.regs .rbp (.reg .rbp) (keeps_reg o19 (by simp))).trans hA.rbp) ((hm1.regs .r12 _ o26).trans (eval_ptr rfl
      288))
    (fun j hj => (hbw (p, 8 * (mu m + 1)) (by simp) (8 * j) (by dsimp only; omega_only [hj])).trans (hA.wh j hj))
    hA.c63 hA.le ((vals_keep fun j hj => hbw (pL, cL * 8) (by simp) (8 * j) (by
      have : 8 * (j + 1) ≤ 8 * L8 m := Nat.mul_le_mul_left _ hj
      dsimp only
      omega_only [this, hc])).trans hA.lv)

/-- **From the merge `138`** (`low` already `L8` long) to the second `tensor`'s return. -/
theorem from138 {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 138)) (hA : A134 k m i p cL pL ⟨st.data,
      Host.addrOf (k + 134)⟩) : Eventually (stepX) (fun s => ∃ c2 p2, A152 k m i p cL pL c2 p2 s) st := by
  have hq := hA.q
  obtain ⟨hwf, hl1, hl2, -, hm⟩ := e125 hpre hq hA.r14 (Host.addrOf (k + 152)).toBitVec fun q hq' => by
    simp only [vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with (rfl | rfl) | rfl | rfl | rfl <;> (dsimp only; omega)
  refine walk_then hp w138 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w138_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
    o25 o26 o27 o28 o29 o30
  refine ⟨fun st1 hl => (chk_ult hpre hl2 hl1 hl.2.1.1).elim,
    fun st1 hl => (chk_gt hpre hl2 hA.rbx hl.2.1.1).elim, fun st1 hl => ?_⟩
  have hm1 : Match (E125 m st.data (Host.addrOf (k + 152)).toBitVec) w138.S2 st1.data := hl.1
  obtain ⟨hbs1, hfb1, htw1, hbw⟩ := qs_slot hpre hq hm1 hwf o29 (by simp [wordsAvoid, vecT])
  have hc := hA.le
  exact tensor2 htn hpre hl.2.2 hq.si hq.ie hbs1 hfb1 htw1 ((hm1.regs .rsp _ o25).trans (eval_ptr rfl 8))
    ((hm1.regs .rdi _ o24).trans (eval_ptr rfl 48)) ((hm1.regs .rsi _ o23).trans (rsi_eval hA.rbp hl1))
    ((hm1.regs .rdx _ o22).trans (rdx_eval hpre hl2 hl1))
    ((hm1.regs .r15 (.reg .r15) (keeps_reg o19 (by simp))).trans hA.r15)
    ((hm1.regs .rbp (.reg .rbp) (keeps_reg o19 (by simp))).trans hA.rbp) ((hm1.regs .r12 _ o26).trans (eval_ptr rfl
      288))
    (fun j hj => (hbw (p, 8 * (mu m + 1)) (by simp) (8 * j) (by dsimp only; omega_only [hj])).trans (hA.wh j hj))
    hA.c63 hA.le ((vals_keep fun j hj => hbw (pL, cL * 8) (by simp) (8 * j) (by
      have : 8 * (j + 1) ≤ 8 * L8 m := Nat.mul_le_mul_left _ hj
      dsimp only
      omega_only [this, hc])).trans hA.lv)

/-- `low`'s rounded length against its length. -/
theorem mcond {E : Env} {m : MachineData} (hpre : Pre m) (h232 : E.load 0 232 8 = BitVec.ofNat 64 (2 ^ lo m)) :
    (SBool.cmp .ult .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944))
      (.load 0 232 8)).eval E = decide (L8 m < 2 ^ lo m) ∧
    (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944))
      (.load 0 232 8)).eval E = decide (L8 m = 2 ^ lo m) ∧
    (Sym.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944))
      (.load 0 232 8)).eval E = BitVec.ofNat 64 (L8 m - 2 ^ lo m) := by
  have hlo := hpre.lo59
  have h58 : 2 ^ lo m ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hL := L8_le m
  have hM : (Sym.bin .and .W64 (.bin .add .W64 (.load 0 232 8) (.lit 7)) (.lit 2305843009213693944)).eval E =
      BitVec.ofNat 64 (L8 m) := by
    rw [ev_bin, ev_bin, ev_load, ev_lit, ev_lit, h232]
    exact mask8 _ hlo
  refine ⟨?_, ?_, ?_⟩
  · rw [ev_cmp, hM, ev_load, h232, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [hL, h58]), Nat.mod_eq_of_lt (by omega_only [h58])]
  · rw [ev_cmp, hM, ev_load, h232, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [hL, h58]), Nat.mod_eq_of_lt (by omega_only [h58])]
  · rw [ev_bin, hM, ev_load, h232, subN hL.1]

/-- **`low`'s padding and the second `tensor`.** -/
theorem step125 {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    (hse : Spec (Labels.label sewL) SpecExtendWith2.Pre SpecExtendWith2.Post) {m : MachineData} (hpre : Pre m)
    {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} (st : MachineState) (hA : A125 k m i p cL pL st) :
    Eventually (stepX) (fun s => ∃ cL' pL' c2 p2, A152 k m i p cL' pL' c2 p2 s) st := by
  have hq := hA.q
  have hL := L8_le m
  have htb : ∀ q ∈ iw m i p ++ vecT 216 cL pL (2 ^ lo m), q.1 + 8 ≤ 384 := fun q hq' => by
    simp only [iw, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> (dsimp only; omega)
  have hsub : ∀ {d : DataMem}, WordsAt d (B m) (iw m i p ++ vecT 216 cL pL (2 ^ lo m)) →
      WordsAt d (B m) ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (2 ^ lo m)) :=
    fun h => X86.Cfg.WordsAt.sub h fun q hq' => by
      simp only [iw, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq' ⊢
      rcases hq' with (rfl | rfl) | rfl | rfl | rfl <;> simp
  have hm' : Match (E125 m st.data (Host.addrOf (k + 134)).toBitVec) S125 st.data :=
    (e125 hpre hq hA.r14 (Host.addrOf (k + 134)).toBitVec htb).2.2.2.2
  have hwf' := (e125 hpre hq hA.r14 (Host.addrOf (k + 134)).toBitVec htb).1
  have h232' := (e125 hpre hq hA.r14 (Host.addrOf (k + 134)).toBitVec htb).2.2.2.1 (232, BitVec.ofNat 64 (2 ^ lo m))
    (by simp [vecT])
  obtain ⟨cu, ce, cs⟩ := mcond hpre (E := E125 m st.data (Host.addrOf (k + 134)).toBitVec) h232'
  refine walk_then hp w125b hwf' ?_ hA.pc hm' ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w125b_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have c1 := hl.2.1.1
    have c2 := hl.2.1.2.1
    dsimp only at c1 c2
    rw [ev_not, cu] at c1
    rw [ev_or, cu, ce] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq] at c1 c2
    have hLe : L8 m = 2 ^ lo m := by omega
    have hm1 : Match (E125 m st.data (Host.addrOf (k + 134)).toBitVec) w125b.S0 st1.data := hl.1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf'
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun _ => False := by
      refine (hm1.sameOutside_within hwf' (lim := []) (by unfold writesWithin; rw [o5]; rfl)).mono
        fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_nreg hf1 fun _ h => h.elim
    have hc := hA.le
    have hbw : ∀ y ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)], ∀ o, o + 8 ≤ y.2 →
        word st1.data.dmem (y.1 + BitVec.ofNat 64 o) = word st.data.dmem (y.1 + BitVec.ofNat 64 o) :=
      fun y hy o ho => hq.fb.word hf1 hy (fun _ _ h => h) ho
    have hcf1 : CallFrame m (B m) (ws m) st1.data := hq.bs.cf.keep hf1 (fun _ _ _ _ h => h) hm1.df hk1
    refine Eventually.mono (from138 hp htn hpre st1 hl.2.2 ⟨rfl, ⟨hq.si, hq.ie,
      hq.bs.gen hpre (Nat.le_of_lt hq.ie) hcf1 (keptX_of hk1) hf1 (fun _ h => h.elim) (fun a _ => hlv a)
        (fun _ _ _ x _ => hlv x.1), (hm1.regs .rsp _ o2).trans (eval_ptr rfl 16), (hm1.regs .r12 _ o3).trans (eval_ptr
          rfl 288),
      hq.fb.gen hpre (Nat.le_of_lt hq.ie) hq.bs.cf.kept hf1 (fun _ h => h.elim)
        (fun x hx => (hq.fb.blk x hx).map.of_kept hk1) (fun x _ => hlv x.1),
      by rw [hLe]; exact hsub (hq.tw.keep hf1 fun _ _ _ _ h => h)⟩,
      (hm1.regs .rbx (.reg .rbx) (keeps_reg o1 (by simp))).trans hA.rbx,
      (hm1.regs .r15 (.reg .r15) (keeps_reg o1 (by simp))).trans hA.r15,
      (hm1.regs .rbp (.reg .rbp) (keeps_reg o1 (by simp))).trans hA.rbp, (hm1.regs .r14 _ o4).trans (eval_ptr rfl 216),
      hA.c63, by rw [hLe]; exact hc,
      fun j hj => (hbw (p, 8 * (mu m + 1)) (by simp) (8 * j) (by dsimp only; omega_only [hj])).trans (hA.wh j hj),
      ?_⟩) fun s ⟨c2, p2, h⟩ => ⟨cL, pL, c2, p2, h⟩
    have hv : vals st1.data.dmem pL (2 ^ lo m) = tens (whatL m i (lo m)) :=
      (vals_keep fun j hj => hbw (pL, cL * 8) (by simp) (8 * j) (by
        have : 8 * (j + 1) ≤ 8 * 2 ^ lo m := Nat.mul_le_mul_left _ hj
        dsimp only
        omega_only [this, hc])).trans hA.lv
    rw [show lowL m i = tens (whatL m i (lo m)) by simp [lowL, hLe], hLe]
    exact hv
  · exfalso
    have c1 := hl.2.1.1
    dsimp only at c1
    rw [ev_not, cu] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    omega
  · have c1 := hl.2.1.1
    dsimp only at c1
    rw [ev_or, cu, ce] at c1
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at c1
    have hgt : 2 ^ lo m < L8 m := by omega
    have hm1 : Match (E125 m st.data (Host.addrOf (k + 134)).toBitVec) w125b.S2 st1.data := hl.1
    obtain ⟨hbs1, hfb1, htw1, hbw⟩ := qs_slot hpre hq hm1 hwf' o14 (by simp [wordsAvoid, iw, vecT])
    have hc := hA.le
    refine Eventually.bind (sew hse hpre hl.2.2 hq.si hq.ie hbs1 hfb1 (hsub htw1)
      ((hm1.regs .rsp _ o10).trans (eval_ptr rfl 8)) ((hm1.regs .rdi _ o9).trans (eval_ptr rfl 216))
      ((hm1.regs .rsi _ o8).trans cs) hgt ((hm1.regs .rbx (.reg .rbx) (keeps_reg o7 (by simp))).trans hA.rbx)
      ((hm1.regs .r15 (.reg .r15) (keeps_reg o7 (by simp))).trans hA.r15)
      ((hm1.regs .rbp (.reg .rbp) (keeps_reg o7 (by simp))).trans hA.rbp)
      ((hm1.regs .r12 _ o11).trans (eval_ptr rfl 288)) ((hm1.regs .r14 _ o12).trans (eval_ptr rfl 216))
      (fun j hj => (hbw (p, 8 * (mu m + 1)) (by simp) (8 * j) (by dsimp only; omega_only [hj])).trans (hA.wh j hj))
      hA.c63 hc ((vals_keep fun j hj => hbw (pL, cL * 8) (by simp) (8 * j) (by
        have : 8 * (j + 1) ≤ 8 * 2 ^ lo m := Nat.mul_le_mul_left _ hj
        dsimp only
        omega_only [this, hc])).trans hA.lv)) fun s ⟨cL', pL', h⟩ =>
      (from134 hp htn hpre s h).mono fun s' ⟨c2, p2, h'⟩ => ⟨cL', pL', c2, p2, h'⟩

/-- **`S125P`**, from the callees' contracts. -/
theorem s125 {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    (hse : Spec (Labels.label sewL) SpecExtendWith2.Pre SpecExtendWith2.Post) : S125P k :=
  fun _ hpre _ _ _ _ st hA => step125 hp htn hse hpre st hA

end

end

end X86.Pilot.NC37Model
