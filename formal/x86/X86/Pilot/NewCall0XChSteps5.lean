module

public import X86.Pilot.NewCall0XChSteps4
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the `__rust_alloc` calls

`t321`: the digests' block (`16 n` bytes). `t342`: the inputs' block (`64 n` bytes), the running chains' header to
32 and 40.
-/

namespace X86.Pilot.NewCall0XChSteps5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush

@[expose] public section

variable [AllocModel] [XHost]

/-- `__rust_alloc`'s contract at its label. -/
abbrev RA : Prop := Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
  (MallocKit.NonNull RustAlloc.Post)

omit [AllocModel] [XHost] in
theorem ofNat_ne {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0 := fun e => by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact h0 this

/-- **The digests' block** (321 to 329). -/
theorem t321 {k : Nat} (hp : Placed code k) (hra : RA) : T321 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hY := hX.yh
  have hB := hY.yr.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 329)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hn0 : nR m i f ≠ 0 := fun h => hY.yr.ne (List.eq_nil_of_length_eq_zero h)
  have hn58 := nR_le m i f
  ok_split w321_ok with kp1 si1 di1 sp1 ra1 m561 ww1 rg1
  walk_open hp w321 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    have hne : st.data.regs.get64 .r12 ≠ 0 := by rw [hY.r12]; exact ofNat_ne hn0 (by omega)
    exact absurd hc1 (NewCall0XChKit2.and_self_ne hne)
  · have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsv : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h | h <;> simp [h])
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (16 * nR m i f) := by
      refine (reg_of hm1 di1).trans ?_
      show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4) = _
      rw [hY.r12, shlN _ (by decide)]
      congr 1
      omega
    refine ra_call hra hpre hB (lim := [(0, 8, 16), (0, 56, 64)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (n := 16 * nR m i f) (by omega) (by omega) hrdi (a := 1) (.inl rfl)
      (reg_of hm1 si1) hpc1 fun st2 hpc2 hB2 hcs hFB hnz hfa hlv hk2 hfr hfo' => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have c := chg_trans c1 (chg_alloc hpre hB (by omega) (s := stack + 32) (Nat.le_refl _) hfa hlv hk2 hfr)
    have hfo := fo_call hpre hB hk1 hfa (s := stack + 32)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16), (0, 56, 64)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hyk := yk_or (yk_walk (m := m) (lim := [(0, 8, 16), (0, 56, 64)]) (by decide)) (yk_out hfo)
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hY.yr.yb c hyk fun x hx => absurd hx (by simp)
    have hr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h <;> subst h <;> rfl)).trans (hsv q hq)
    have h32 := kf_word hpre c.sf (hkf (o := 32) (by decide))
    have h40 : word st2.data.dmem (SP m + BitVec.ofNat 64 40) = word st.data.dmem (SP m + BitVec.ofNat 64 40) := by
      rw [kf_word hpre hfo' (kf_out (fun q hq => hq.elim (fun h => .inl (by omega)) .inr) (by decide)), sp_r,
        hm1.word hwf (r := 0) (o := 16 + 40) (sz := 3392) (by rw [rg1]; rfl) rfl (by omega), m561]
      show st.data.regs.get64 .rbp = _
      rw [hX.rbp, sp_r]
    obtain ⟨hO15, hk15⟩ := c.ob hY.blk hb2 fun x hx => absurd hx (by simp)
    have hn16 : 0 < 16 * nR m i f := by omega
    refine .done _ ⟨hpc2, ⟨⟨yb_chg hpre hY.yr.yb hB2 hH2 c.sf hyk hY.yr.yb.lt,
      (kf_word hpre c.sf (hkf (by decide))).trans hY.yr.f48, ?_, hY.yr.ne,
      rb_chg c hY.yr.rb h32 h40 hb2 fun x hx => absurd hx (by simp)⟩, by rw [hr .r14 (by simp)]; exact hY.r14,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hY.ends, by rw [hr .r12 (by simp)]; exact hY.r12,
      by rw [hr .r15 (by simp)]; exact hO15, ?_, by rw [hr .r15 (by simp)]; exact dg_kb hk15 (by decide) hY.dg⟩,
      hnz, ob_new hY.yr.yb hFB hfa hk1 hb2, by rw [hr .r15 (by simp)]; exact ap_ob hFB hfa hk1 hY.blk, ?_⟩
    · rw [hr .r13 (by simp), hY.yr.r13]
      unfold pR
      rw [h32]
    · unfold pR cR
      rw [hr .r15 (by simp), h32, h40]
      exact hY.sepR
    · unfold pR cR
      rw [h32, h40]
      exact ap_ob hFB hfa hk1 hY.yr.rb.blk

/-- The running chains' block from their vector's header. -/
theorem rb_of_rv {m : MachineData} {i : Nat} {d0 d d' : DataMem} {L : List (BitVec 64 × Nat)}
    {Y : BitVec 64 → Prop} {es : List Nat} (h : RV m i d0 d es) (hc : Chg d0 d d' L Y)
    (hb : HB m i d' = HB m i d)
    (hL : ∀ x ∈ L, Apart (ptrAt d (SP m + BitVec.ofNat 64 2240)) (capAt d (SP m + BitVec.ofNat 64 2240) * 8)
      x.1 x.2)
    (h32 : word d' (SP m + BitVec.ofNat 64 32) = ptrAt d (SP m + BitVec.ofNat 64 2240))
    (h40 : word d' (SP m + BitVec.ofNat 64 40) = word d (SP m + BitVec.ofNat 64 2240)) : RB m i d0 d' es := by
  obtain ⟨hO, hk⟩ := hc.ob h.blk hb hL
  have hle := h.va.le
  rw [h.len] at hle
  have hcap := h.va.capOk
  unfold capAt at hle hcap hk hO
  refine ⟨by rw [h40]; exact hle, by rw [h40]; exact h.pos, by rw [h40]; exact hcap, by rw [h32, h40]; exact hO,
    by rw [h32]; exact u64s_kb hk (by omega) h.els⟩

/-- **The inputs' block** (342 to 355). -/
theorem t342 {k : Nat} (hp : Placed code k) (hra : RA) : T342 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 355)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hn0 : nR m i f ≠ 0 := fun h => hX.ne (List.eq_nil_of_length_eq_zero h)
  have hn58 := nR_le m i f
  have h64 : BinOp.apply .shl .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 6) =
      BitVec.ofNat 64 (64 * nR m i f) := by
    rw [hX.r15, shlN _ (by decide)]
    congr 1
    show (run m i f).length * 2 ^ 6 = 64 * (run m i f).length
    omega
  have hx : E.regs .r15 <<< shiftCount .W64 6#64 = BitVec.ofNat 64 (64 * nR m i f) := by
    have := h64
    simp only [BinOp.apply, low_W64, ext_W64] at this
    exact this
  ok_split w342_ok with kp2 ax2 di2 bp2 si2 sp2 ra2 m482 m562 ww2 rg2
  walk_open hp w342 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    rw [hx, BitVec.and_self, BitVec.msb_eq_decide, BitVec.toNat_ofNat] at hc1
    simp only [show Width.W64.bits = 64 from rfl, decide_eq_true_eq] at hc1
    rw [Nat.mod_eq_of_lt (by omega)] at hc1
    have : (2 : Nat) ^ (64 - 1) = 9223372036854775808 := rfl
    omega
  · walk_conds at hc1
    have h0 := hc1.1
    rw [hx, BitVec.and_self] at h0
    exact absurd h0 (ofNat_ne (by omega) (by omega))
  · have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsv : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp2 hq
    refine ra_call hra hpre hB (lim := [(0, 8, 16), (0, 48, 64)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) (n := 64 * nR m i f) (by omega) (by omega)
      ((reg_of hm1 di2).trans h64) (a := 1) (.inl rfl) (reg_of hm1 si2) hpc1
      fun st2 hpc2 hB2 hcs hFB hnz hfa hlv hk2 hfr hfo' => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have c := chg_trans c1 (chg_alloc hpre hB (by omega) (s := stack + 32) (Nat.le_refl _) hfa hlv hk2 hfr)
    have hfo := fo_call hpre hB hk1 hfa (s := stack + 32)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16), (0, 48, 64)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hyk := yk_or (yk_walk (m := m) (lim := [(0, 8, 16), (0, 48, 64)]) (by decide)) (yk_out hfo)
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hX.yb c hyk fun x hx => absurd hx (by simp)
    have hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h <;> subst h <;> rfl)).trans (hsv q hq)
    have ho : KF m (fun q => q.toNat < (R m).toNat + 8 ∨ (R m).toNat + 3392 ≤ q.toNat) 32 16 :=
      kf_out (fun q hq => hq.elim (fun h => .inl (by omega)) .inr) (by decide)
    have h32 : word st2.data.dmem (SP m + BitVec.ofNat 64 32) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
      rw [kf_word hpre hfo' (kf_sub ho (by decide) (by decide)), sp_r,
        hm1.word hwf (r := 0) (o := 16 + 32) (sz := 3392) (by rw [rg2]; rfl) rfl (by omega), m482]
      show E.load 0 2264 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 2248]
      unfold ptrAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h40 : word st2.data.dmem (SP m + BitVec.ofNat 64 40) = word st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
      rw [kf_word hpre hfo' (kf_sub ho (by decide) (by decide)), sp_r,
        hm1.word hwf (r := 0) (o := 16 + 40) (sz := 3392) (by rw [rg2]; rfl) rfl (by omega), m562]
      show E.load 0 2256 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 2240]
    refine .done _ ⟨hpc2, yb_chg hpre hX.yb hB2 hH2 c.sf hyk hX.yb.lt,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
      (kf_word hpre c.sf (hkf (by decide))).trans hX.f48, (hr .rbx (by simp)).trans hX.rbx,
      by rw [hr .r14 (by simp)]; exact hX.r14, (hr .r15 (by simp)).trans hX.r15, (hr .r12 (by simp)).trans hX.r12,
      (hcs .rbp rfl).trans ((reg_of hm1 bp2).trans h64), hX.ne,
      rb_of_rv hX.rv c hb2 (fun x hx => absurd hx (by simp)) h32 h40, hnz, ob_new hX.yb hFB hfa hk1 hb2, ?_⟩
    rw [h32, h40]
    exact ap_ob hFB hfa hk1 hX.rv.blk

end

end X86.Pilot.NewCall0XChSteps5
