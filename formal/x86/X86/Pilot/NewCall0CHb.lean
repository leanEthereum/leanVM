module

public import X86.Pilot.NewCall0CHs
public import X86.Pilot.NewCall0CKit2
public import X86.Pilot.NewCall0CGr

/-!
# `New_call`: the replay's state past the sizes

`HB`: what the cuts from `skip_scalars(2)` to the bus keep: RBP one, R12 `log_bytecode`, the checks passed (`sizes`
some, `stack_log` 16 to 30), the rows' and the heights' blocks with their words, the frame's `stack_log`,
`heights[5]`, `log_memory` and rate. `HB.keep`: through a change in the stack window missing frame 32 to 104. The
replay's prefix (`rp1` to `rp4`: the root's `skip_scalars(2)`, `grind_check(15)`, `skip_samples(stack_log)`,
`next_scalar`); a failed step fails the replay (`rpl_rp4`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit

@[expose] public section

variable [AllocModel]

/-! ## The replay's prefix -/

/-- `stack_log`. -/
def slOf (m : MachineData) (i : Nat) : Nat := max 16 (lc (wsum (cIn m i) 6))

/-- After the announced scalars, `skip_scalars(2)`, `grind_check(15)`, `skip_samples(stack_log)`, `next_scalar`. -/
def rp0 (m : MachineData) (i : Nat) : WS := (annS m i 8, 8, 0)
def rp1 (m : MachineData) (i : Nat) : Option WS := skS (cIn m i).z 2 (rp0 m i)
def rp2 (m : MachineData) (i : Nat) : Option WS := (rp1 m i).bind (gr (cIn m i).z 15)
def rp3 (m : MachineData) (i : Nat) : Option WS := (rp2 m i).map fun x => (skip (slOf m i) x.1, x.2)
def rp4 (m : MachineData) (i : Nat) : Option WS := (rp3 m i).bind (ns (cIn m i).z)

omit [AllocModel] in
theorem rp2_none {m : MachineData} {i : Nat} (h : rp1 m i = none) : rp2 m i = none := by
  simp only [rp2, h, Option.bind_none]

omit [AllocModel] in
theorem rp3_none {m : MachineData} {i : Nat} (h : rp2 m i = none) : rp3 m i = none := by
  simp only [rp3, h, Option.map_none]

omit [AllocModel] in
theorem rp4_none {m : MachineData} {i : Nat} (h : rp3 m i = none) : rp4 m i = none := by
  simp only [rp4, h, Option.bind_none]

section
variable [XHostV]

omit [AllocModel] in
/-- **A failed prefix fails the replay**, every check before it passed. -/
theorem rpl_rp4 {m : MachineData} {i : Nat} (hL : 8 ≤ (cIn m i).z.L) (hz : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0)
    (hr : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4) (hp : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl =
      (cIn m i).bl)
    (hlm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30) (hck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30)
    (hlb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34) (hsl : lc (wsum (cIn m i) 6) ≤ 30)
    (h : rp4 m i = none) : rpl (cIn m i) (s0 m i) = none := by
  have e : nsN (cIn m i).z 8 (s0 m i, 0, 0) = some (rp0 m i) := nsN_absN _ _ 0 8 0 (by omega)
  have hz' : ∀ k ∈ List.range 8, RVKc.c1 (cIn m i).z k = 0 := fun k hk => hz k (List.mem_range.mp hk)
  have hn : 16 ≤ max 16 (lc (wsum (cIn m i) 6)) ∧ max 16 (lc (wsum (cIn m i) 6)) ≤ 30 := by omega
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, eq_true hz', eq_true hr, not_true_eq_false, ↓reduceIte,
    sizes_some hp hlm hck hlb, hn]
  unfold rp4 rp3 rp2 rp1 slOf at h
  revert h
  cases skS (cIn m i).z 2 (rp0 m i) with
  | none => intro _; rfl
  | some x1 =>
    simp only [Option.bind_some]
    cases gr (cIn m i).z 15 x1 with
    | none => intro _; rfl
    | some x2 =>
      simp only [Option.bind_some, Option.map_some]
      intro h
      rw [h]
      rfl

end

/-! ## The state past the sizes -/

section
variable [XHostV]

/-- **What the cuts past the sizes keep**. -/
structure HB (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl - 4)
  l8 : 8 ≤ (cIn m i).z.L
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  lb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34
  ck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  sl : lc (wsum (cIn m i) 6) ≤ 30
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  hw : ∀ k < 6, word st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * k)) =
    BitVec.ofNat 64 (hsM (cIn m i).z k)
  w48 : word st.data.dmem (R m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (slOf m i)
  w96 : word st.data.dmem (R m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (hsM (cIn m i).z 5)
  w64 : word st.data.dmem (R m + BitVec.ofNat 64 64) = RVKc.c0 (cIn m i).z 0
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

end

variable [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- **A byte of a block fresh since the head** is outside the stack window. -/
theorem fresh_win (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {p q : BitVec 64} {n : Nat}
    (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : InRange p n q) :
    q.toNat + 60000 < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  refine Classical.byContradiction fun hc => ?_
  have hz : InRange (Z m) (stack + KS + 8) q := by
    rw [inRange_iff g4]
    omega
  have := STKAt.mapped_in (hpre.kMap.of_kept hB.k0) hz
  rw [fresh_at hf hq] at this
  exact absurd this (by decide)

omit [XHostV] in
/-- **`HB` through a change** in the stack window away from frame 32 to 104, the same RBX, RBP, R12. -/
theorem HB.keep (hpre : Pre m) {st st' : MachineState} (h : HB m i d0 st) (hB : CB m i d0 st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 32 ∨
      (R m).toNat + 104 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392)
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HB m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p hF o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => ?_
    have hin : InRange p 48 q := by rw [inRange_iff hnw]; omega
    have := fresh_win hpre hB hF.fresh hin
    have := hY q hq
    omega
  have kw : ∀ o, 32 ≤ o → o + 8 ≤ 104 →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      rw [r_off hpre (by omega)]
      omega
  have h32 := kw 32 (by decide) (by decide)
  refine ⟨hbp.trans h.rbp, h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact h.blk.keep hk (congrFun hlv _), by rw [h32]; exact h.hb.keep hk (congrFun hlv _),
    by rw [hbx, h32]; exact h.ap, fun k hk => ?_, (kw 48 (by decide) (by decide)).trans h.w48,
    (kw 96 (by decide) (by decide)).trans h.w96, (kw 64 (by decide) (by decide)).trans h.w64,
    (kw 72 (by decide) (by decide)).trans h.w72, (kw 40 (by decide) (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb (8 * k) (by omega)]
    exact h.hw k hk

omit [AllocModel] [XHostV] in
theorem nsW_hb {q : BitVec 64} (h : NsW m q) : (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 32 ∨
    (R m).toNat + 104 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 := by
  unfold NsW at h
  omega

omit [AllocModel] [XHostV] in
theorem skW_hb {q : BitVec 64} (h : SkW m q) : (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 32 ∨
    (R m).toNat + 104 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 := by
  unfold SkW at h
  omega

end

end X86.Pilot.NewCall0CCuts
