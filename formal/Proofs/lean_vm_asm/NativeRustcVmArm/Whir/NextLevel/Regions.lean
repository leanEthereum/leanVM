module

public import NativeRustcVmArm.Whir.NextLevel.Calls
public import NativeRustcVmArm.Whir.NextLevel.Keep

/-!
# `next_level`: the areas as numbers

A callee's stack (`stack_nat`), a frame range (`loc_nat`), the `TState` (`t_nat`), the `WhirW`
(`p_nat`), the decoded area (`a_nat`) as ranges of numbers. What changes apart from them keeps the
query buffer (`qbuf_keep`), the `TState` (`ts_keep`), words of the decoded area (`words_keep`).
-/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {q : BitVec 64}

theorem stack_nat (h : NextLevelPre a s level w m0) {st : MachineData} (hf : NFr m0 st)
    {N' : Nat} (hle : 272 + N' ≤ nextLevelStack) (hq : InRange (stackBelow st N') N' q) :
    m0.regs.SP.toNat - 3248 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat - 272 := by
  have hN0 : 3248 ≤ m0.regs.SP.toNat := (ctx h).hN
  have hN : 272 + N' ≤ m0.regs.SP.toNat := Nat.le_trans hle (ctx h).hN
  rw [stackBelow_eq hf.sp hN] at hq
  have hnw : (base m0 (272 + N')).toNat + N' ≤ 2 ^ 64 := by
    rw [base_toNat hN]; have := m0.regs.SP.toNat_lt; omega
  rw [Sym.inRange_iff hnw, base_toNat hN] at hq
  rw [stack_eq] at hle
  omega

theorem loc_nat (h : NextLevelPre a s level w m0) {o n : Nat} (hon : o + n ≤ 272)
    (hq : InRange (loc m0 o) n q) :
    m0.regs.SP.toNat - 272 + o ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat - 272 + o + n := by
  have hl := loc_toNat (m0 := m0) (o := o) (hN8 h) (by omega)
  rw [Sym.inRange_iff (by rw [hl]; have := m0.regs.SP.toNat_lt; omega), hl] at hq
  omega

theorem t_nat (h : NextLevelPre a s level w m0) (hq : InRange (tA m0) tstateBytes q) :
    (tA m0).toNat ≤ q.toNat ∧ q.toNat < (tA m0).toNat + 728 :=
  inr (input h).ts.footprint.1.2 hq

theorem p_nat (h : NextLevelPre a s level w m0) {n : Nat} (hn : n ≤ whirBytes)
    (hq : InRange (pA m0) n q) : (pA m0).toNat ≤ q.toNat ∧ q.toNat < (pA m0).toNat + n :=
  inr (Nat.le_trans (Nat.add_le_add_left hn _) (whirOut h).1.2.1) hq

theorem a_nat (h : NextLevelPre a s level w m0) (hq : InRange a.addr (a.size) q) :
    a.addr.toNat ≤ q.toNat ∧ q.toNat < a.addr.toNat + a.size :=
  inr (input h).ts.footprint.2.1.2 hq

theorem frame_nat (h : NextLevelPre a s level w m0)
    (hq : InRange (base m0 272) 272 q) :
    m0.regs.SP.toNat - 272 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat := by
  have hb := base_toNat (m0 := m0) (F := 272) (hN8 h)
  have := inr (by rw [hb]; have := m0.regs.SP.toNat_lt; omega) hq
  rw [hb] at this
  have := hN8 h
  omega

theorem sponge_t (h : NextLevelPre a s level w m0) (hq : InRange (tA m0) spongeBytes q) :
    InRange (tA m0) tstateBytes q := by
  have hw : (tA m0).toNat + tstateBytes ≤ 2 ^ 64 := (input h).ts.footprint.1.2
  have hn : spongeBytes ≤ tstateBytes := by native_decide
  have ht := inr (n := spongeBytes) (Nat.le_trans (Nat.add_le_add_left hn _) hw) hq
  exact (Sym.inRange_iff hw).2 ⟨ht.1, Nat.lt_of_lt_of_le ht.2 (Nat.add_le_add_left hn _)⟩

/-- **The `TState` kept** by a change apart from it and the decoded area. -/
theorem ts_keep (h : NextLevelPre a s level w m0) {d d' : Mem 64} {R : BitVec 64 → Prop}
    (hk : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ q, R q → (q.toNat < (tA m0).toNat ∨ (tA m0).toNat + 728 ≤ q.toNat) ∧
      (q.toNat < a.addr.toNat ∨ a.addr.toNat + a.size ≤ q.toNat))
    {s' : TState} (hts : TStateAt d (tA m0) a s') : TStateAt d' (tA m0) a s' :=
  hts.frame hk (fun q hq ↦ ⟨nin (input h).ts.footprint.1.2 (hR q hq).1, nin (input h).ts.footprint.2.1.2 (hR q hq).2⟩) hs

/-- **Words of the decoded area kept** by a change apart from it. -/
theorem words_keep (h : NextLevelPre a s level w m0) {d d' : Mem 64}
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → q.toNat < a.addr.toNat ∨ a.addr.toNat + a.size ≤ q.toNat)
    {x : BitVec 64} {ws : List UInt64}
    (hx : a.addr.toNat ≤ x.toNat ∧ x.toNat + 8 * ws.length ≤ a.addr.toNat + a.size)
    (hb : NativeRustcVm.WordsAt d x ws) : NativeRustcVm.WordsAt d' x ws := by
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hr ↦ ?_
  rw [NativeRustcVm.length_wordsBytes] at hi
  have e : (x + BitVec.ofNat 64 i).toNat = x.toNat + i :=
    NativeRustcVm.toNat_add_ofNat (by
      have ha : a.addr.toNat + a.size ≤ 2 ^ 64 := (input h).ts.footprint.2.1.2
      omega)
  have := hR _ hr
  rw [e] at this
  omega

/-- The available glue slot is contained in the workspace. -/
theorem slot_bound (h : NextLevelPre a s level w m0) :
    760 + 2576 * w.glued.size + 2576 ≤ whirBytes := by
  have hg : w.glued.size < 5 := (input h).glued
  change _ ≤ 35344
  omega

theorem g_nat (h : NextLevelPre a s level w m0) :
    (gA m0 w).toNat = (pA m0).toNat + (760 + 2576 * w.glued.size) := by
  have hw : (pA m0).toNat + whirBytes ≤ 2 ^ 64 := (whirOut h).1.2.1
  have hb := slot_bound h
  change 760 + 2576 * w.glued.size + 2576 ≤ whirBytes at hb
  change (pA m0 + BitVec.ofNat 64 (760 + 2576 * w.glued.size)).toNat = _
  exact NativeRustcVm.toNat_add_ofNat (by omega)

theorem g_out (h : NextLevelPre a s level w m0) :
    WhirOut m0 (tA m0) a (gA m0 w) 2576 nextLevelStack :=
  whirOut_sub (whirOut h) (slot_bound h)

theorem g_in (h : NextLevelPre a s level w m0) (hq : InRange (gA m0 w) 2576 q) :
    InRange (pA m0) whirBytes q :=
  NativeRustcVm.InRange.of_sub hq (whirOut h).1.2.1 (slot_bound h)

theorem workspace_not_frame (h : NextLevelPre a s level w m0) (hq : InRange (pA m0) whirBytes q) :
    ¬InRange (base m0 272) 272 q := (ctx h).frame_outs q (Or.inr hq)

theorem workspace_not_t (h : NextLevelPre a s level w m0) (hq : InRange (pA m0) whirBytes q) :
    ¬InRange (tA m0) tstateBytes q :=
  NativeRustcVm.Apart.not_inRange (whirOut h).1.2.2.1 (whirOut h).1.2.1 (input h).ts.footprint.1.2 hq

theorem workspace_not_callee (h : NextLevelPre a s level w m0) {st : MachineData} (hf : NFr m0 st)
    {N' : Nat} (hle : 272 + N' ≤ nextLevelStack) (hq : InRange (pA m0) whirBytes q) :
    ¬InRange (stackBelow st N') N' q := by
  have ho := (ctx h).outOk hf hle (whirOut h).1
  exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.1 ho.2.1
    (base_noWrap ((ctx h).stackOk hf hle).2.1) hq

/-- The represented state uses no byte of the fresh slot. -/
theorem state_keep (h : NextLevelPre a s level w m0) {d d' : Mem 64} {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hw : WhirStateAt d (pA m0) w)
    (hR : ∀ q, R q → InRange (pA m0) (760 + 2576 * w.glued.size) q →
      InRange (gA m0 w) 2576 q) : WhirStateAt d' (pA m0) w := by
  have hb := slot_bound h
  have hp : (pA m0).toNat + whirBytes ≤ 2 ^ 64 := (whirOut h).1.2.1
  have hg : (gA m0 w).toNat + 2576 ≤ 2 ^ 64 := (g_out h).1.2.1
  refine state_prefix hw fun j hj _ ↦ hs _ fun hx ↦ ?_
  have hn : (pA m0).toNat + (760 + 2576 * w.glued.size) ≤ 2 ^ 64 := by omega
  have hgx := (inr hg (hR _ hx (NativeRustcVm.inRange_add hj (by omega)))).1
  rw [g_nat h, show off (pA m0) j = (pA m0) + BitVec.ofNat 64 j from rfl,
    NativeRustcVm.toNat_add_ofNat (by omega)] at hgx
  omega

end

end

end NativeRustcVmArm.Whir.NextLevel
