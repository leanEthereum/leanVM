module

public import X86.Pilot.BSNz123a

/-!
# `deferred::bytecode_sums`: a slot's XOR

The walk `w123` (slot `t` of the accumulator, region 1 at `a + 32 t`, XOR'd with slot `t` of block `b`'s, region 2 at
`sp b + 32 t`): to the next slot (`I123`), or after the last to 133 and `free(sp b)` by `l133` (`A137`): `nz123`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- The XOR loop's step: `32 + 32 t`. -/
theorem add32 (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (32 * t)) = BitVec.ofNat 64 (32 * (t + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem addrA (x : BitVec 64) {a b c : Nat} (h : a + b = c) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- The accumulator past block `b`. -/
theorem accP_succ (m : MachineData) (b t j : Nat) : accP m (b + 1) t j = accP m b t j ^^^ slotB m b t j := rfl

variable [XHost] [AllocModel]

/-- **A slot's XOR**: to `I123` at `t + 1`, or `A137`. -/
theorem nz123 {k D : Nat} : Nz123 k D := fun hh m hpre w bb sp a b t st h => by
  obtain ⟨hp, hc⟩ := hh
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.xf.nf.cf.kept
  have hlt := h.lt
  have ht := h.tl
  have hab := h.acc.bk
  have hsb := h.sl.bk b (Nat.le_refl _) hlt
  have han := hab.fresh.1
  have hsn := hsb.fresh.1
  have aB := fresh_apart hab.fresh (by decide) hBm (by decide) hBn
  have sB := fresh_apart hsb.fresh (by decide) hBm (by decide) hBn
  have aS := h.acc.apS b (Nat.le_refl _) hlt
  have aal := h.acc.al
  unfold NoWrap at han hsn
  unfold Apart at aB sB aS
  have ea := toNat_add_ofNat a (32 * t) (by omega_only [han, ht])
  have es := toNat_add_ofNat (sp b) (32 * t) (by omega_only [hsn, ht])
  obtain ⟨r1m, r1n⟩ := part_ok hab.fresh.2.2.1 hab.fresh.1 (Kept.refl _) (b := a + BitVec.ofNat 64 (32 * t))
    (n := 32) (by omega_only [ea]) (by omega_only [ea, ht])
  obtain ⟨r2m, r2n⟩ := part_ok hsb.fresh.2.2.1 hsb.fresh.1 (Kept.refl _) (b := sp b + BitVec.ofNat 64 (32 * t))
    (n := 32) (by omega_only [es]) (by omega_only [es, ht])
  have h01 : Apart (B m) 240 (a + BitVec.ofNat 64 (32 * t)) 32 := by unfold Apart; rw [ea]; omega_only [aB, ht]
  have h02 : Apart (B m) 240 (sp b + BitVec.ofNat 64 (32 * t)) 32 := by unfold Apart; rw [es]; omega_only [sB, ht]
  have h12 : Apart (a + BitVec.ofNat 64 (32 * t)) 32 (sp b + BitVec.ofNat 64 (32 * t)) 32 := by
    unfold Apart; rw [ea, es]; omega_only [aS, ht]
  let E := Env.ofMachine st.data [(B m, 240), (a + BitVec.ofNat 64 (32 * t), 32),
    (sp b + BitVec.ofNat 64 (32 * t), 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨r1m, r1n⟩, ⟨r2m, r2n⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun x hx => (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      all_goals first | exact h01 | exact h02), List.pairwise_pair.mpr h12⟩)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.xf.nf.rsp
  have hm : Match E S123 st.data := by
    match_with using [S123] [hrsp, h.xf.rbx] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rdx) = E.base 1 + BitVec.ofInt 64 0
      rw [h.xf.r15, h.rdx, Env.base_eq (b := a + BitVec.ofNat 64 (32 * t)) (n := 32) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [Env.base_eq (b := a + BitVec.ofNat 64 (32 * t)) (n := 32) rfl, ea]
      omega_only [aal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx) = E.base 2 + BitVec.ofInt 64 0
      rw [h.rdi, h.rdx, Env.base_eq (b := sp b + BitVec.ofNat 64 (32 * t)) (n := 32) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
  have hcnd : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rdx)))) = decide (t + 1 < 1024) := by
    rw [h.rcx, h.rdx, add32 t, eqN, lt64 (by decide), lt64 (by omega_only [ht])]
    rcases Nat.lt_or_ge (t + 1) 1024 with h' | h'
    · rw [decide_eq_true h', decide_eq_false (by omega_only [h'] : ¬(32768 = 32 * (t + 1)))]; rfl
    · rw [decide_eq_false (by omega_only [h'] : ¬(t + 1 < 1024)),
        decide_eq_true (by omega_only [h', ht] : 32768 = 32 * (t + 1))]; rfl
  ok_split w123_ok with c0kp c0bx c0dx c0sp c0o24 c0o16 c0o8 c0o0 c0ww c0rg
  -- The walk's state, either leaf: slot `t` past block `b`, the rest as it was.
  have post : ∀ st1 : MachineState, Match E w123.S0 st1.data →
      XFix D m w bb a st1.data ∧ Slots m w bb sp st1.data.dmem b ∧ AccB m w bb sp a st1.data.dmem b ∧
        AccV a st1.data.dmem (fun t' j => if t' < t + 1 then accP m (b + 1) t' j else accP m b t' j) := by
    intro st1 hm1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (a + BitVec.ofNat 64 (32 * t)) 32) :=
      (hm1.sameOutside_within hwf c0ww).mono fun q ⟨x, hx, b', sz, hb, hq1, hq2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        have hb' : some (a + BitVec.ofNat 64 (32 * t), 32) = some (b', sz) := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rw [inRange_iff r1n]
        exact ⟨hq1, hq2⟩
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk h.xf.nf.cf hm1 hwf c0ww (r := 0) (sz := 240) rfl rfl fun q hq hne b' sz' hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        have hb' : some (a + BitVec.ofNat 64 (32 * t), 32) = some (b', sz') := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact h01.symm
    obtain ⟨hxf1, hsl1, hacc1, hrest⟩ := after123 hpre h.xf ht h.sl h.acc hf1 (hm1.kept hwf)
      ((reg_of hm1 c0sp).trans (eval_ptr rfl 16)) hcf1 ((reg_all hm1 c0kp (by simp)).trans h.xf.rbp)
      ((reg_all hm1 c0kp (by simp)).trans h.xf.r12) ((reg_all hm1 c0kp (by simp)).trans h.xf.r13)
      ((reg_all hm1 c0kp (by simp)).trans h.xf.r15) ((reg_of hm1 c0bx).trans (eval_ptr rfl 96))
    have v : ∀ o o0 q : Nat, q < 2 → o = o0 + 8 * q → o + 8 ≤ 32 →
        loadSym w123.S0.mem 1 o 8 = .vlane (.un .low .W128 (.bin .xor .W128
          (.lanes4 (.load 1 o0 8) (.load 1 (o0 + 8) 8) (.lit 0) (.lit 0))
          (.lanes4 (.load 2 o0 8) (.load 2 (o0 + 8) 8) (.lit 0) (.lit 0)))) q →
        word st1.data.dmem (a + BitVec.ofNat 64 (32 * t + o)) = E.load 1 o 8 ^^^ E.load 2 o 8 := by
      intro o o0 q hq ho hle hs
      rw [← addrA _ rfl, hm1.word hwf (r := 1) (sz := 32) (by rw [c0rg]; rfl) rfl hle, hs, xorLane E _ _ _ _ hq]
      subst ho
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rfl
    have hv : ∀ j < 4, word st1.data.dmem (a + BitVec.ofNat 64 (32 * t + 8 * j)) = accP m (b + 1) t j := by
      intro j hj
      have hl1 : E.load 1 (8 * j) 8 = accP m b t j := by
        rw [load_eq (b := a + BitVec.ofNat 64 (32 * t)) (n := 32) rfl r1m (by omega_only [hj]), addrA _ rfl,
          h.av t ht j hj]
        simp
      have hl2 : E.load 2 (8 * j) 8 = slotB m b t j := by
        rw [load_eq (b := sp b + BitVec.ofNat 64 (32 * t)) (n := 32) rfl r2m (by omega_only [hj]), addrA _ rfl]
        exact h.sl.val b (Nat.le_refl _) hlt t ht j hj
      rw [accP_succ, ← hl1, ← hl2]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact v 0 0 0 (by decide) rfl (by decide) c0o0
      · exact v 8 0 1 (by decide) rfl (by decide) c0o8
      · exact v 16 16 0 (by decide) rfl (by decide) c0o16
      · exact v 24 16 1 (by decide) rfl (by decide) c0o24
    refine ⟨hxf1, hsl1, hacc1, fun t' ht' j hj => ?_⟩
    rcases Nat.lt_trichotomy t' t with h' | h' | h'
    · rw [hrest t' ht' (by omega) j hj, h.av t' ht' j hj]
      simp only [h', show t' < t + 1 by omega, ite_true]
    · subst h'
      rw [hv j hj]
      simp
    · rw [hrest t' ht' (by omega) j hj, h.av t' ht' j hj]
      simp only [show ¬(t' < t) by omega, show ¬(t' < t + 1) by omega, ite_false]
  refine walk_then hp w123 hwf ?_ h.pc hm ?_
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
  · have hc' : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rdx)))) = true := hc1.1
    rw [hcnd] at hc'
    have ht1 : t + 1 < 1024 := of_decide_eq_true hc'
    obtain ⟨hxf1, hsl1, hacc1, hav1⟩ := post st1 hm1
    refine .done _ (.inl ⟨hpc1, hxf1, hlt, ht1, hsl1, hacc1, hav1, (reg_all hm1 c0kp (by simp)).trans h.r14,
      (reg_all hm1 c0kp (by simp)).trans h.rax, (reg_all hm1 c0kp (by simp)).trans h.rcx, ?_,
      (reg_all hm1 c0kp (by simp)).trans h.rdi⟩)
    rw [reg_of hm1 c0dx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rdx) = _
    rw [h.rdx, add32]
  · have hc' : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rdx)))) = false := hc1.1
    rw [hcnd] at hc'
    have ht1 : t + 1 = 1024 := by have := of_decide_eq_false hc'; omega_only [this, ht]
    obtain ⟨hxf1, hsl1, hacc1, hav1⟩ := post st1 hm1
    exact Eventually.mono (l133 ⟨hp, hc⟩ hpre ⟨hpc1, hxf1, hlt, hsl1, hacc1, fun t' ht' j hj => by
      rw [hav1 t' ht' j hj, ht1]; simp only [ht', ite_true],
      (reg_all hm1 c0kp (by simp)).trans h.r14, (reg_all hm1 c0kp (by simp)).trans h.rax,
      (reg_all hm1 c0kp (by simp)).trans h.rdi⟩) fun _ h' => .inr h'

end

end X86.Pilot.BS
