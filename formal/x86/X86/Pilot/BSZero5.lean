module

public import X86.Pilot.BSZero4

/-!
# `deferred::bytecode_sums`: the zero point's copy, a turn

`z177`: walk `w177`, element `t` written (table word `t`, then zero); before the last, to the next head (`turn`);
after it, the result stored to `out` and the return (`exit`, `Done`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem ws_av2 (m : MachineData) : wordsAvoid (ws m) 0 240 [(2, 0, 16)] = true := rfl

/-- The turn's registers and loads, as the walk's environment gives them. -/
structure T177 (k D : Nat) (m : MachineData) (p : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  a : A177 k D m p t st
  hm : Match (Env.ofMachine st.data (R177 m p t) (fun _ => 0) 0) S177 st.data
  l1 : (Env.ofMachine st.data (R177 m p t) (fun _ => 0) 0).load 1 0 8 = tw m t

/-- **A turn before the last**: to the next head. -/
theorem turn {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (Env.ofMachine st.data (R177 m p t) (fun _ => 0) 0) w177.S0 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 177)) (ht1 : t + 1 < 1024) : A177 k D m p (t + 1) st1 := by
  have hwf := wf177 hpre h.a (fun _ => 0) 0
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hF := h.a.bk.fresh
  have hFn := hF.1
  have hFg := hF.2.2.2
  have b0 := base_nw (self := ‹AllocModel›)
  have hlt := h.a.lt
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  unfold NoWrap at hFn b0
  unfold Apart at hFg
  have pB := fresh_apart hF (by decide) hBm (by decide) hBn
  unfold Apart at pB
  rw [hB] at pB
  have e2 : (p + BitVec.ofNat 64 (16 * t)).toNat = p.toNat + 16 * t := toNat_add_ofNat _ _ (by omega_only [hFn, hlt])
  ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
    b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
  have hf : SameOutside st.data.dmem st1.data.dmem (fun q => p.toNat + 16 * t ≤ q.toNat ∧
      q.toNat < p.toNat + 16 * t + 16) :=
    (hm1.sameOutside_within hwf b0ww).mono fun q ⟨x, hx, b, sz, hb, hq1, hq2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      have hb' : some (p + BitVec.ofNat 64 (16 * t), 16) = some (b, sz) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      rw [e2] at hq1 hq2
      exact ⟨hq1, hq2⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at hx
    omega_only [hx, hFg, hi, hlt]
  have hfw : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ p.toNat + 16 * t ∨
      p.toNat + 16 * t + 16 ≤ a.toNat) → word st1.data.dmem a = word st.data.dmem a := fun a ha hx =>
    keepW hf ha fun q hq => by omega_only [hq.1, hq.2, hx]
  have hw2 : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
      (loadSym w177.S0.mem 2 o 8).eval (Env.ofMachine st.data (R177 m p t) (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf (r := 2) (sz := 16) (by rw [b0rg]; rfl) rfl ho
  have hfB : ∀ o, o + 8 ≤ 240 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hfw _
    (by rw [fa0 hpre (by omega_only [ho])]; omega_only [h0, h1, ho, hk0])
    (by rw [fa0 hpre (by omega_only [ho])]; omega_only [pB, ho, hlt])
  refine ⟨hpc1, ⟨(reg_of hm1 b0sp).trans (eval_ptr rfl 16), ?_, ?_, fun q hq => (hl q).trans (h.a.zf.lv q hq),
      (reg_all hm1 b0kp (by simp)).trans h.a.zf.r12, (reg_all hm1 b0kp (by simp)).trans h.a.zf.r13,
      (reg_all hm1 b0kp (by simp)).trans h.a.zf.r15⟩,
    ⟨h.a.bk.ne, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk1, hF.2.2.2⟩, (hl p).trans h.a.bk.lv⟩,
    ⟨(hfB 16 (by decide)).trans h.a.hd.1, (hfB 24 (by decide)).trans h.a.hd.2.1,
      (hfB 32 (by decide)).trans h.a.hd.2.2⟩, ht1, ?_, (reg_all hm1 b0kp (by simp)).trans h.a.rax,
    (reg_all hm1 b0kp (by simp)).trans h.a.rcx, ?_, (reg_of hm1 b0r14).trans (eval_ptr rfl 16), h.a.z⟩
  · refine X86.CallFrame.walk h.a.zf.cf hm1 hwf b0ww (r := 0) (sz := 240) rfl (ws_av2 m) fun q hq hq0 b sz' hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    have hb' : some (p + BitVec.ofNat 64 (16 * t), 16) = some (b, sz') := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    unfold Apart
    rw [e2, hB]
    omega_only [pB, hlt]
  · refine (h.a.zf.fr.trans hf).mono fun q hq => ?_
    rcases hq with hq | ⟨hq1, hq2⟩
    · exact hq
    · exact .inr (.inr (fresh_none hF (by omega_only [hq1]) (by omega_only [hq2, hlt])))
  · intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have e3 : (p + BitVec.ofNat 64 (16 * s)).toNat = p.toNat + 16 * s :=
        toNat_add_ofNat _ _ (by omega_only [hFn, hs, hlt])
      have e4 : (p + BitVec.ofNat 64 (16 * s + 8)).toNat = p.toNat + 16 * s + 8 :=
        toNat_add_ofNat _ _ (by omega_only [hFn, hs, hlt])
      rw [hfw _ (by omega_only [e3, hFn, hs, hlt]) (by omega_only [e3, hs]),
        hfw _ (by omega_only [e4, hFn, hs, hlt]) (by omega_only [e4, hs])]
      exact h.a.els s hs
    · refine ⟨?_, ?_⟩
      · have := hw2 0 (by decide)
        rw [BitVec.add_zero] at this
        rw [this, b0l0]
        exact h.l1
      · have := hw2 8 (by decide)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
        rw [this, b0l8]
        rfl
  · rw [reg_of hm1 b0dx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx) = _
    rw [h.a.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

end

end X86.Pilot.BS
