module

public import NativeRustcVmArm.Tables.TableSumcheck.Defs

/-!
# `table_sumcheck`: one swap of the reverse

`b6` exchanges the cubic elements ending at X10 (region 0) and X9 (region 1), with all
other bytes unchanged. The left pointer advances by 24, the right retreats by 24, and the count decrements.
-/

namespace NativeRustcVmArm.Tables.TableSumcheck

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableSumcheck
open NativeRustcVm (ewOf wordOf)

public section

variable [Kraken.Labels] {m m' : MachineData} {p q : BitVec 64}

/-- The swap's environment. -/
abbrev envS (m : MachineData) (p q : BitVec 64) : Env := Env.ofMachine m [(p, 24), (q, 24)]

omit [Kraken.Labels] in
theorem loadSym_b6_0 (o : Nat) (ho : o = 0 ∨ o = 8 ∨ o = 16) :
    loadSym (Bus.after b6 revS).mem 0 o 8 = .load 1 o 8 := by
  rw [ok_b6.2.1]; rcases ho with rfl | rfl | rfl <;> decide

omit [Kraken.Labels] in
theorem loadSym_b6_1 (o : Nat) (ho : o = 0 ∨ o = 8 ∨ o = 16) :
    loadSym (Bus.after b6 revS).mem 1 o 8 = .load 0 o 8 := by
  rw [ok_b6.2.1]; rcases ho with rfl | rfl | rfl <;> decide

omit [Kraken.Labels] in
/-- The swap's environment, well formed. -/
theorem wf_swap (hp : NativeRustcVm.Mapped m.dmem p 24 ∧ NoWrap p 24)
    (hq : NativeRustcVm.Mapped m.dmem q 24 ∧ NoWrap q 24) (hpq : Apart p 24 q 24) :
    (envS m p q).WF :=
  Env.wf_of ⟨hp, hq, trivial⟩ (List.Pairwise.cons (by simpa using hpq) (List.pairwise_singleton _ _))

/-- The swap's start. -/
theorem match_swap (h10 : (m.regs.getXReg .X10).toBitVec = p + BitVec.ofNat 64 16)
    (h9 : (m.regs.getXReg .X9).toBitVec = q + BitVec.ofNat 64 16) : Match (envS m p q) revS m :=
  match_ofMachine (sregions := [(24, false), (24, false)]) (regions := [(p, 24), (q, 24)])
    ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
    ⟨by simp [Sym.eval, h10], by simp [Sym.eval, h9], trivial⟩ trivial trivial trivial

omit [Kraken.Labels] in
/-- Where the swap wrote: the two elements. -/
theorem written_swap {a : BitVec 64} (hwf : (envS m p q).WF)
    (h : Written (envS m p q) (Bus.after b6 revS) a) : InRange p 24 a ∨ InRange q 24 a := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  rw [ok_b6.2.1] at hw
  have hn0 := hwf.noWrap 0 p 24 rfl
  have hn1 := hwf.noWrap 1 q 24 rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [envS, Env.ofMachine_regions] at hb
  all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  all_goals obtain ⟨rfl, rfl⟩ := hb
  all_goals first
    | exact .inl ((Sym.inRange_iff hn0).mpr (by simp only at h1 h2; omega))
    | exact .inr ((Sym.inRange_iff hn1).mpr (by simp only at h1 h2; omega))

/-- A byte outside both elements: kept. -/
theorem swap_other (hm : Match (envS m p q) (Bus.after b6 revS) m') (hwf : (envS m p q).WF)
    {a : BitVec 64} (ha : ¬InRange p 24 a) (hb : ¬InRange q 24 a) :
    m'.dmem.get? a = m.dmem.get? a :=
  hm.get?_mem0 hwf fun h ↦ (written_swap hwf h).elim ha hb

theorem wordOf_swap (hm : Match (envS m p q) (Bus.after b6 revS) m') (hwf : (envS m p q).WF)
    {r : Nat} {b b' : BitVec 64} (hb : (envS m p q).regions[r]? = some (b, 24))
    (hb' : (envS m p q).base (1 - r) = b') {o : Nat} (ho : o = 0 ∨ o = 8 ∨ o = 16)
    (hl : loadSym (Bus.after b6 revS).mem r o 8 = .load (1 - r) o 8) :
    wordOf m'.dmem (b + BitVec.ofNat 64 o) = wordOf m.dmem (b' + BitVec.ofNat 64 o) := by
  apply UInt64.toBitVec_inj.mp
  rw [match_wordOf hm hwf hb (by omega), hl]
  show (envS m p q).load (1 - r) o 8 = _
  rw [load8, hb']
  rfl

/-- The former right element now in the left slot. -/
theorem swap_left (hm : Match (envS m p q) (Bus.after b6 revS) m') (hwf : (envS m p q).WF) :
    ewOf m'.dmem p = ewOf m.dmem q := by
  have h o ho := wordOf_swap (r := 0) (b := p) (b' := q) hm hwf rfl rfl (o := o) ho
    (loadSym_b6_0 o ho)
  have h0 := h 0 (.inl rfl)
  rw [NativeRustcVm.addr_add_zero, NativeRustcVm.addr_add_zero] at h0
  unfold ewOf
  rw [h0]
  exact congrArg₂ _ (h 8 (.inr (.inl rfl))) (h 16 (.inr (.inr rfl)))

/-- The former left element now in the right slot. -/
theorem swap_right (hm : Match (envS m p q) (Bus.after b6 revS) m') (hwf : (envS m p q).WF) :
    ewOf m'.dmem q = ewOf m.dmem p := by
  have h o ho := wordOf_swap (r := 1) (b := q) (b' := p) hm hwf rfl rfl (o := o) ho
    (loadSym_b6_1 o ho)
  have h0 := h 0 (.inl rfl)
  rw [NativeRustcVm.addr_add_zero, NativeRustcVm.addr_add_zero] at h0
  unfold ewOf
  rw [h0]
  exact congrArg₂ _ (h 8 (.inr (.inl rfl))) (h 16 (.inr (.inr rfl)))

end

end NativeRustcVmArm.Tables.TableSumcheck
