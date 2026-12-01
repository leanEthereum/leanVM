module

public import X86.Pilot.GetOrInsertFin

/-!
# `cpu::hints::WordMap::get_or_insert`'s return

From `slot`'s return at the key's slot `jj` (`wE`): an empty slot gets the entry and `len + 1` (`finIns`), a full one
gives its value (`finFound`); then `fin` from `AtFin`, `slot`'s contract between.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg
open X86.Pilot.WordMapSlot (stops probe hashOf)

@[expose] public section

/-- The key's slot. -/
def jj (m : MachineData) : Nat := j1 (tOf m) (nOf m) (lenOf m) (keyOf m)

section
variable [AllocModel]

theorem jj_lt {m : MachineData} (hpre : Pre m) : jj m < nnOf m := by
  obtain ⟨n2, npow, n63, -⟩ := nnOf_ok hpre
  exact slotT_lt (n := nnOf m) npow (by omega) (by omega)

/-- The frame, mapped where the old table is not. -/
theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hk : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (m.dmem.get? q).isSome → (d.get? q).isSome) :
    Mapped d (G m) 176 := fun i hi => by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hm0 := (stk hpre (Kept.refl _) (b := G m) (n := 176) (by omega) (by omega)).1 i hi
  refine hk _ (notP hpre (.inl ⟨?_, ?_⟩)) hm0 <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

/-- The header, mapped where the old table is not. -/
theorem mapH {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hk : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (m.dmem.get? q).isSome → (d.get? q).isSome) :
    Mapped d (selfOf m) 32 := fun i hi => by
  have hnw := hpre.hNw
  unfold NoWrap at hnw
  refine hk _ (notP hpre (.inr ⟨?_, ?_⟩)) (hpre.hMap i hi) <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

variable [XHostV]

omit [XHostV] in
theorem EE_wf {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) {j : Nat} (hj : j < nnOf m) : (EE m Q j d).WF := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qw := hA.qW
  have qh := hA.qh
  have qnw := hA.nw
  have hw := hpre.hW
  have hnw := hpre.hNw
  unfold Apart at qw qh hw
  unfold NoWrap at qnw hnw
  have hqj : (Q + BitVec.ofNat 64 (24 * j)).toNat = Q.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have m0 : Mapped d.dmem (G m) 176 := hd ▸ mapG hpre hA.kept
  have m1 : Mapped d.dmem (Q + BitVec.ofNat 64 (24 * j)) 24 := hd ▸ hA.map.shift (by omega)
  have m2 : Mapped d.dmem (selfOf m) 32 := hd ▸ mapH hpre hA.kept
  env_auto

theorem EE_match {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg d0 r) (hax : reg d .rax = BitVec.ofNat 64 (jj m))
    (hsp : rspOf d = G m + BitVec.ofNat 64 16) : Match (EE m Q (jj m) d) SE d := by
  have hj := jj_lt hpre
  obtain ⟨n2, npow, n63, -⟩ := nnOf_ok hpre
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have h12 : reg d .r12 = Q := (hcs .r12 rfl).trans hA.r12
  have h14 : reg d .r14 = selfOf m := (hcs .r14 rfl).trans hA.r14
  have qnw := hA.nw
  unfold NoWrap at qnw
  have hqj : (Q + BitVec.ofNat 64 (24 * jj m)).toNat = Q.toNat + 24 * jj m := toNat_add_ofNat _ _ (by omega)
  unfold SE
  refine Match.withAlias ?_ ?_
  · match_auto [hsp, h14]
  · show BinOp.apply .add .W64 (reg d .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg d .rax)
      (BinOp.apply .mul .W64 (reg d .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := Q + BitVec.ofNat 64 (24 * jj m)) (n := 24) rfl, h12, hax]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega

omit [AllocModel] [XHostV] in
/-- A tag byte's test, the tag 0 or 1. -/
theorem tagByte [Labels] {E : Env} {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (ht : word d a = 0 ∨ word d a = 1) (hl : E.load 1 0 1 = wordN d a 1) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).eval E = b) : (b = true ↔ word d a = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval] at h
  rw [hl] at h
  subst h
  rcases ht with h0 | h1
  · rw [wordN1_tag hm (v := 0) (by decide) h0, h0]
    decide
  · rw [wordN1_tag hm (v := 1) (by decide) h1, h1]
    decide

/-- **The return's common facts**: the return address, RSP, the callee-saved registers popped. -/
theorem finExit {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) {S : SState} {st' : MachineState} (hm' : Match (EE m Q (jj m) d) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 176)) (hpop : popsOk S 0 pops = true)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 168 8).eval (EE m Q (jj m) d))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st'.data.regs.get64 q = m.regs.get64 q := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have hm0 : Mapped d.dmem (G m) 176 := hd ▸ mapG hpre hA.kept
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws m → word d.dmem (G m + BitVec.ofNat 64 o) = v :=
    fun hp => hd ▸ hA.words _ hp
  refine ⟨exit_ret (r := 0) rfl hm0 (o := 168) (by decide) (hw (by simp [ws])) hpc',
    exit_rsp hm' rfl hrsp (k := 176) ?_, exit_saved hm' rfl hm0 hpop (fun p hp => ?_) (fun q hq hq' => ?_)⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, gg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hw (by simp [ws])⟩
  · exfalso
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq' (by simp [pops])

end

end

end X86.Pilot.GetOrInsert
