module

public import X86.Pilot.BSNz221a

/-!
# `deferred::bytecode_sums`: the element's store

The walk `w221` (element `t` from the frame's 112..128 to `r + 16 t`, region 1): to the next element (`L217`), or
after the last to 229 and `free(a)` by `l229` (`A235`): `nz221`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- The result loop's counter: `32 (1024 - t) - 32`. -/
theorem sub32 {t : Nat} (ht : t < 1024) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BitVec.ofNat 64 (32 * (1024 - t))) =
      BitVec.ofNat 64 (32 * (1024 - (t + 1))) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 18446744073709551584 + 32 * (1024 - t) = 32 * (1024 - (t + 1)) + 2 ^ 64 by omega, Nat.add_mod_right]

variable [XHost] [AllocModel]

/-- **The element's store**: to `L217` at `t + 1`, or `A235`. -/
theorem nz221 {k D : Nat} : Nz221 k D := fun hh m hpre w a r t st h => by
  obtain ⟨hp, hc⟩ := hh
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.tf.rf.nf.cf.kept
  have hlt := h.lt
  have hrb := h.tf.rb.bk
  have hrn := hrb.fresh.1
  have rB := fresh_apart hrb.fresh (by decide) hBm (by decide) hBn
  unfold NoWrap at hrn
  unfold Apart at rB
  have e := toNat_add_ofNat r (16 * t) (by omega_only [hrn, hlt])
  obtain ⟨r1m, r1n⟩ := part_ok hrb.fresh.2.2.1 hrb.fresh.1 (Kept.refl _) (b := r + BitVec.ofNat 64 (16 * t)) (n := 16)
    (by omega_only [e]) (by omega_only [e, hlt])
  have hRB : Apart (r + BitVec.ofNat 64 (16 * t)) 16 (B m) 240 := by unfold Apart; rw [e]; omega_only [rB, hlt]
  let E := Env.ofMachine st.data [(B m, 240), (r + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨r1m, r1n⟩, trivial⟩ (List.pairwise_pair.mpr hRB.symm)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.tf.rf.nf.rsp
  have hm : Match E S221 st.data := by
    match_with using [S221] [hrsp, h.tf.r13] [hal]
    all_goals (show st.data.regs.get64 .rbx = _
               rw [h.rbx, Env.base_eq (b := r + BitVec.ofNat 64 (16 * t)) (n := 16) rfl,
                 show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr2 _ rfl])
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  have hcnd : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
      (st.data.regs.get64 .r12)) (BitVec.ofNat 64 0))) = decide (t + 1 < 1024) := by
    rw [h.r12, sub32 hlt, eqN, lt64 (by omega_only [hlt]), lt64 (n := 0) (by decide)]
    rcases Nat.lt_or_ge (t + 1) 1024 with h' | h'
    · rw [decide_eq_true h', decide_eq_false (by omega_only [h'] : ¬(32 * (1024 - (t + 1)) = 0))]; rfl
    · rw [decide_eq_false (by omega_only [h'] : ¬(t + 1 < 1024)),
        decide_eq_true (by omega_only [h'] : 32 * (1024 - (t + 1)) = 0)]; rfl
  have hel : ∀ j < 2, E.load 0 (112 + 8 * j) 8 = sumW m t j := fun j hj =>
    (hl (112 + 8 * j) (by omega_only [hj])).trans (h.el j hj)
  -- Both leaves: the element written, the rest as it was.
  have post : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → writesWithin S [(1, 0, 16)] = true →
      S.regions = [240, 16] → S.reg .rsp = some (.ptr 0 16) → loadSym S.mem 1 0 8 = .load 0 112 8 →
      loadSym S.mem 1 8 8 = .load 0 120 8 →
      RFix D m w a st1.data ∧ RBlk m w a r st1.data.dmem ∧ ResV m r st1.data.dmem (t + 1) ∧
        ∀ o, o + 8 ≤ 240 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
          word st.data.dmem (B m + BitVec.ofNat 64 o) := by
    intro S st1 hm1 hww hrg hsp ho0 ho8
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (r + BitVec.ofNat 64 (16 * t)) 16) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨x, hx, b, sz, hb, hq1, hq2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        have hb' : some (r + BitVec.ofNat 64 (16 * t), 16) = some (b, sz) := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rw [inRange_iff (by omega_only [e, hlt, hrn])]
        exact ⟨hq1, hq2⟩
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk h.tf.rf.nf.cf hm1 hwf hww (r := 0) (sz := 240) rfl rfl fun q hq hne b sz' hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        have hb' : some (r + BitVec.ofNat 64 (16 * t), 16) = some (b, sz') := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hRB
    have hwr : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (r + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
        (loadSym S.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 16) (by rw [hrg]; rfl) rfl ho
    have w0 := hwr 0 (by decide)
    rw [BitVec.add_zero, ho0] at w0
    have w8 := hwr 8 (by decide)
    rw [addr2 _ rfl, ho8] at w8
    exact after221 hpre h.tf.rf h.tf.rb h.res hlt hf1 (hm1.kept hwf) ((reg_of hm1 hsp).trans (eval_ptr rfl 16)) hcf1
      (w0.trans (hel 0 (by decide))) (w8.trans (hel 1 (by decide)))
  ok_split w221_ok with a0kp a0bx a0si a0sp a0r12 a0r13 a0o8 a0o0 a0ww a0rg c1kp c1bx c1si c1sp c1r12 c1r13 c1r14
    c1o8 c1o0 c1ww c1rg
  -- `walk_open` without its refutation pass (its discharger logs on this walk's counter).
  refine walk_then hp w221 hwf ?_ h.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · have hc' : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
        (st.data.regs.get64 .r12)) (BitVec.ofNat 64 0))) = true := hc1.1
    rw [hcnd] at hc'
    have ht1 : t + 1 < 1024 := of_decide_eq_true hc'
    obtain ⟨hrf1, hrb1, hres1, hfw1⟩ := post _ _ hm1 a0ww a0rg a0sp a0o0 a0o8
    refine .done _ (.inl ⟨hpc1, ⟨hrf1, hrb1, ⟨(hfw1 16 (by decide)).trans h.tf.hd.1,
      (hfw1 24 (by decide)).trans h.tf.hd.2.1, (hfw1 32 (by decide)).trans h.tf.hd.2.2⟩,
      (hfw1 56 (by decide)).trans h.tf.s56, (hfw1 64 (by decide)).trans h.tf.s64,
      (reg_all hm1 a0kp (by simp)).trans h.tf.rbp, (reg_of hm1 a0r13).trans (eval_ptr rfl 112),
      (reg_all hm1 a0kp (by simp)).trans h.tf.r15⟩, ht1, hres1, (reg_of hm1 a0si).trans h.r14, ?_, ?_⟩)
    · rw [reg_of hm1 a0bx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rbx) = _
      rw [h.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      try omega
    · rw [reg_of hm1 a0r12]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (st.data.regs.get64 .r12) = _
      rw [h.r12, sub32 hlt]
  · have hc' : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
        (st.data.regs.get64 .r12)) (BitVec.ofNat 64 0))) = false := hc1.1
    rw [hcnd] at hc'
    have ht1 : t = 1023 := by have := of_decide_eq_false hc'; omega_only [this, hlt]
    obtain ⟨hrf1, hrb1, hres1, hfw1⟩ := post _ _ hm1 c1ww c1rg c1sp c1o0 c1o8
    have hres' : ResV m r st1.data.dmem 1024 := by rw [ht1] at hres1; exact hres1
    exact Eventually.mono (l229 ⟨hp, hc⟩ hpre ⟨hpc1, hrf1, hrb1, hres', (hfw1 16 (by decide)).trans h.tf.hd.1,
      (reg_of hm1 c1bx).trans ((hl 64 (by decide)).trans h.tf.s64),
      (reg_of hm1 c1r14).trans ((hl 56 (by decide)).trans h.tf.s56),
      (reg_all hm1 c1kp (by simp)).trans h.tf.r15, (reg_all hm1 c1kp (by simp)).trans h.tf.rbp⟩) fun _ h' => .inr h'

end

end X86.Pilot.BS
