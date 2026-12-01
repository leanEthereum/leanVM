module

public import X86.Pilot.GetOrInsertEndFree
public import X86.Pilot.GetOrInsertNoGrow

/-!
# Pilot: `cpu::hints::WordMap::get_or_insert`

The entry (`wA`): no rehash, `noGrow` then `fin`; a rehash, `toAlloc`, `fromAlloc`, `zLoop`, `rLoop`, `end93`; a
table past `magic`, a trap the precondition excludes. The contract takes `slot`'s (`WordMapSlot.spec`), `__rust_alloc`'s
with a nonnull result and libc's `free`.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

/-- The rehash test `2 (len + 1) ≤ n`. -/
theorem grow_test [Labels] {E : Env} {m : MachineData} (h16 : E.load 1 16 8 = nW m) (h24 : E.load 1 24 8 = lenW m)
    (hl : lenOf m < 2 ^ 62) {b : Bool}
    (h : (SBool.or (SBool.cmp .ult .W64 (.bin .add .W64 (.bin .mul .W64 (.load 1 24 8) (.lit 2)) (.lit 2))
      (.load 1 16 8)) (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .mul .W64 (.load 1 24 8) (.lit 2)) (.lit 2))
      (.load 1 16 8))).eval E = b) : (b = true ↔ ¬grOf m) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h16, h24, Bool.or_eq_true,
    beq_iff_eq, BitVec.ult, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
  unfold grOf grows nOf lenOf at *
  omega

/-- The size test `n ≤ magic`. -/
theorem magic_test [Labels] {E : Env} {m : MachineData} (h16 : E.load 1 16 8 = nW m) {b : Bool}
    (h : (SBool.or (SBool.cmp .ult .W64 (.load 1 16 8) (.lit 192153584101141162))
      (SBool.cmp .eq .W64 (.load 1 16 8) (.lit 192153584101141162))).eval E = b) : (b = true ↔ nOf m ≤ magic) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h16, Bool.or_eq_true, beq_iff_eq, BitVec.ult,
    decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
  unfold nOf magic
  omega

section
variable [AllocModel] [XHostV]

/-- **After the rehash**, at 93: the old block freed if `cap ≠ 0`, the final `slot`, the return. -/
theorem end93 {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) {Q : BitVec 64}
    {st : MachineState} (hR : RC m Q (nOf m) st.data) (hpc : st.pc = Host.addrOf (k + 93)) :
    Eventually (stepX) (Ret m) st := by
  have N := nq_of hpre hR.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hwf := ER_wf hpre hR.cf.kept (ret := (Host.addrOf (k + 98)).toBitVec)
  have hm := ER_match hpre hR.rsp (ret := (Host.addrOf (k + 98)).toBitVec)
  ok_split w93_ok with c1 c2 c3 c4 d1 d2 d3 d4 d5
  have hm0 := (stk hpre hR.cf.kept (b := G m) (n := 176) (by omega) (by omega)).1
  have hcap : (ER m st.data (Host.addrOf (k + 98)).toBitVec).load 0 56 8 = nW m := by
    rw [load_eq (r := 0) rfl hm0 (by decide), hR.w56]
    exact hpre.cap
  have hcz : ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 56 8) (.lit 0)).eval (ER m st.data
      (Host.addrOf (k + 98)).toBitVec) = b → (b = true ↔ nOf m = 0) := fun b h => by
    subst h
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hcap, beq_iff_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.zero_mod]
    rfl
  walk_leaves hp w93 hwf hpc hm []
  · have hn := (hcz _ hc.1).mp rfl
    exact end99 hp hsl hpre hR hn (Match.dmem_eq hm' hwf c3) hm'.df ((reg_all hm' c2 (by simp)).trans hR.rsi)
      ((reg_of hm' c1).trans (eval_ptr rfl 16)) hpc'
  · have hn := hcz _ hc.1
    simp only [Bool.false_eq_true, false_iff] at hn
    exact endFree hp hsl hfr hpre hR hn hm' hpc'

/-- **The contract**: placed anywhere, `get_or_insert` returns the model's value with the model's table. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfr : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hwf := EA_wf (k := k) hpre
  have hm := EA_match (k := k) hpre
  have h16 : (EA k m).load 1 16 8 = nW m := EA_load hpre (o := 16) (by decide)
  have h24 : (EA k m).load 1 24 8 = lenW m := EA_load hpre (o := 24) (by decide)
  walk_leaves hp wA hwf rfl hm []
  · have hng := (grow_test h16 h24 hpre.lenB hc.1).mp rfl
    exact fin hp hsl hpre (noGrow hpre hm' hng) hpc'
  · have hg := grow_test h16 h24 hpre.lenB hc.2.1
    simp only [Bool.false_eq_true, false_iff] at hg
    replace hg : grOf m := by unfold grOf at hg ⊢; exact Decidable.of_not_not hg
    refine X86.Eventually.bind (toAlloc hp hra hpre hm' hpc' hg) fun st2 ⟨hpc2, Q, hA⟩ => ?_
    refine X86.Eventually.bind (fromAlloc hp hpre hA hpc2) fun st3 hZ => ?_
    refine X86.Eventually.bind (zLoop hp hpre hZ) fun st4 ⟨hpc4, hR⟩ => ?_
    exact X86.Eventually.bind (rLoop hp hsl hpre hR hpc4) fun st5 ⟨hpc5, hR5⟩ => end93 hp hsl hfr hpre hR5 hpc5
  · exfalso
    have h := magic_test h16 hc.1
    simp only [Bool.false_eq_true, false_iff] at h
    exact h hpre.big

end

end

end X86.Pilot.GetOrInsert
