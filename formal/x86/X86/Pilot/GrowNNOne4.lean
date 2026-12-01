module

public import X86.Pilot.GrowNNInlineKit
public import X86.Code.F.Grow_one_73dce839
public import X86.Code.F.Finish_grow_b9964e29
public meta import X86.Code.F.Grow_one_73dce839
public meta import X86.Pilot.GrowNNInlineKit
public meta import X86.Sym

/-!
# Pilot: `RawVec<u8>::grow_one`

`grow_amortized` inlined (`GrowNNInlineKit`): the new capacity `max(8, 2 * cap)`, then `finish_grow` for bytes
(`FinishGrow1`), `ud2` on `Err`, else the header written. The walks: from the entry to the call, back from it.
-/

namespace X86.Pilot.GrowNNOne4

open X86.Sym X86.Code.F.Grow_one_73dce839 X86.Alloc X86.AllocModel X86.Pilot.GrowNNInline

@[expose] public section

/-- `cap + cap`. -/
def twoS : Sym := .bin .add .W64 (.load 0 0 8) (.load 0 0 8)
/-- The new capacity: `cap + cap` unless below 9, else 8. -/
def ncS : Sym := .ite (.not (.cmp .ult .W64 twoS (.lit 9))) twoS (.lit 8)

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 14 SB

theorem wA_ok : callOk ncS wA.S0 = true := by decide +kernel
theorem wB_ok : backOk wB.S1 = true := by decide +kernel

/-- The new capacity. -/
def nc (m : MachineData) : Nat := max 8 (2 * capOf m)

theorem add_self (x : BitVec 64) : BinOp.apply .add .W64 x x = BitVec.ofNat 64 (2 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.two_mul]

theorem nc_arith (c : Nat) (hc : c < 2 ^ 63) :
    (if (!decide ((BitVec.ofNat 64 (2 * c)).toNat < (BitVec.ofNat 64 9).toNat)) = true then BitVec.ofNat 64 (2 * c)
      else BitVec.ofNat 64 8) = BitVec.ofNat 64 (max 8 (2 * c)) := by
  have e : (BitVec.ofNat 64 (2 * c)).toNat = 2 * c := by rw [BitVec.toNat_ofNat]; omega
  rw [e, show (BitVec.ofNat 64 9).toNat = 9 from rfl]
  by_cases h : 2 * c < 9
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    congr 1
    omega

theorem nc_eval [Labels] {E : Env} {x : BitVec 64} (hl : (Sym.load 0 0 8).eval E = x) (hx : x.toNat < 2 ^ 63) :
    ncS.eval E = BitVec.ofNat 64 (max 8 (2 * x.toNat)) := by
  have ht : twoS.eval E = BitVec.ofNat 64 (2 * x.toNat) := by
    show BinOp.apply .add .W64 ((Sym.load 0 0 8).eval E) ((Sym.load 0 0 8).eval E) = _
    rw [hl, add_self]
  show (if (!(CmpOp.apply .ult .W64 (twoS.eval E) (BitVec.ofNat 64 9))) = true then twoS.eval E
    else BitVec.ofNat 64 8) = _
  rw [ht, GrowAmortized.ult_eq]
  exact nc_arith _ hx

section
variable [XHostV] [AllocModel]

/-- **The contract**, `finish_grow`'s from libc calls that succeed: placed anywhere, `grow_one` for bytes grows the
vector to `max(8, 2 * cap)` when that layout is valid (`Pre`'s `fit`). -/
theorem spec {k : Nat} (hp : Placed code k)
    (hfg : Spec (Labels.label X86.Code.F.Finish_grow_b9964e29.sym) (FinishGrow1.Pre 1) (FinishGrow1.Post 1 1)) :
    Spec (Host.addrOf k) (Pre 1 1 nc) (Post 1 1 nc) := by
  intro m hpre
  have hc : capOf m < 2 ^ 63 := by have := hpre.capOk; omega
  have hnc : nc m < 2 ^ 64 := by have := hpre.fit; unfold nc at *; omega
  have hnz : nc m ≠ 0 := by unfold nc; omega
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) (Host.addrOf (k + 14)).toBitVec
  refine walk_then hp wA hwf (by walk_ret) rfl (matchA m _) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hl0 := load_eq (m := m) (R := [(selfOf m, 16), (B m, 56)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 14)).toBitVec) (r := 0) (off := 0) rfl hpre.sMap (by decide)
  rw [BitVec.add_zero] at hl0
  have hA := atCall hpre wA_ok hnc (nc_eval hl0 hc) hm1
  exact call_leaf hpc1 hfg (fgPre hpre hnz hA) fun st2 hpc2 hsp2 hQ => fromB hp wB wB_ok hpre hA hQ hsp2 hpc2

end

end

end X86.Pilot.GrowNNOne4
