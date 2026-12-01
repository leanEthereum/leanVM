module

public import X86.Pilot.GrowNNInlineKit
public import X86.Code.F.Reserve_do_reserve_and_handle_75e774ef
public import X86.Code.F.Finish_grow_52237265
public meta import X86.Code.F.Reserve_do_reserve_and_handle_75e774ef
public meta import X86.Pilot.GrowNNInlineKit
public meta import X86.Sym

/-!
# Pilot: `RawVecInner::reserve::do_reserve_and_handle` for 16-byte elements aligned to 8

`do_reserve_and_handle(self, len, additional)`, `grow_amortized` inlined (`GrowNNInlineKit`): `ud2` when
`len + additional` overflows, else the new capacity `max(4, max(2 * cap, len + additional))`, then `finish_grow` for
16-byte elements (`FinishGrow3`), `ud2` on `Err`, else the header written. The walks: from the entry to the call,
back from it.
-/

namespace X86.Pilot.GrowNNReserveH

open X86.Sym X86.Code.F.Reserve_do_reserve_and_handle_75e774ef X86.Alloc X86.AllocModel X86.Pilot.GrowNNInline

@[expose] public section

/-- `cap + cap`. -/
def twoS : Sym := .bin .add .W64 (.load 0 0 8) (.load 0 0 8)
/-- `additional + len`. -/
def sumS : Sym := .bin .add .W64 (.reg .rdx) (.reg .rsi)
/-- The larger. -/
def tS : Sym := .ite (.and (.not (.cmp .ult .W64 twoS sumS)) (.not (.cmp .eq .W64 twoS sumS))) twoS sumS
/-- The new capacity: the larger unless below 5, else 4. -/
def ncS : Sym := .ite (.not (.cmp .ult .W64 tS (.lit 5))) tS (.lit 4)

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 19 SB

theorem wA_ok : callOk ncS wA.S1 = true := by decide +kernel
theorem wB_ok : backOk wB.S1 = true := by decide +kernel

/-- `len + additional`. -/
def reqOf (m : MachineData) : Nat := (reg m .rdx).toNat + (reg m .rsi).toNat
/-- The new capacity. -/
def nc (m : MachineData) : Nat := max 4 (max (2 * capOf m) (reqOf m))

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = BitVec.ofNat 64 (x.toNat + y.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem tS_eval [Labels] {E : Env} {x : BitVec 64} (hl : (Sym.load 0 0 8).eval E = x) (hx : x.toNat < 2 ^ 63)
    (hs : (E.regs .rdx).toNat + (E.regs .rsi).toNat < 2 ^ 64) :
    tS.eval E = BitVec.ofNat 64 (max (2 * x.toNat) ((E.regs .rdx).toNat + (E.regs .rsi).toNat)) := by
  have ha : twoS.eval E = BitVec.ofNat 64 (2 * x.toNat) := by
    show BinOp.apply .add .W64 ((Sym.load 0 0 8).eval E) ((Sym.load 0 0 8).eval E) = _
    rw [hl, add_eq, Nat.two_mul]
  have hb : sumS.eval E = BitVec.ofNat 64 ((E.regs .rdx).toNat + (E.regs .rsi).toNat) := add_eq _ _
  rw [tS, GrowAmortized.max_eval, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 * x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs]
  by_cases h : (E.regs .rdx).toNat + (E.regs .rsi).toNat < 2 * x.toNat
  · simp only [h, ↓reduceIte]
    congr 1
    omega
  · simp only [h, ↓reduceIte]
    congr 1
    omega

theorem nc_arith (t : Nat) (ht : t < 2 ^ 64) :
    (if (!decide ((BitVec.ofNat 64 t).toNat < (BitVec.ofNat 64 5).toNat)) = true then BitVec.ofNat 64 t
      else BitVec.ofNat 64 4) = BitVec.ofNat 64 (max 4 t) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, show (BitVec.ofNat 64 5).toNat = 5 from rfl]
  by_cases h : t < 5
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    congr 1
    omega

theorem nc_eval [Labels] {E : Env} {x : BitVec 64} (hl : (Sym.load 0 0 8).eval E = x) (hx : x.toNat < 2 ^ 63)
    (hs : (E.regs .rdx).toNat + (E.regs .rsi).toNat < 2 ^ 64) :
    ncS.eval E = BitVec.ofNat 64 (max 4 (max (2 * x.toNat) ((E.regs .rdx).toNat + (E.regs .rsi).toNat))) := by
  show (if (!(CmpOp.apply .ult .W64 (tS.eval E) (BitVec.ofNat 64 5))) = true then tS.eval E
    else BitVec.ofNat 64 4) = _
  rw [tS_eval hl hx hs, GrowAmortized.ult_eq]
  exact nc_arith _ (by omega)

section
variable [AllocModel]

/-- `Pre`, and `len + additional` not overflowing (the other trap). -/
structure PreR (m : MachineData) : Prop where
  pre : Pre 16 8 nc m
  req : reqOf m < 2 ^ 64

end

section
variable [XHostV] [AllocModel]

/-- **The contract**, `finish_grow`'s from libc calls that succeed: placed anywhere, `do_reserve_and_handle` for
16-byte elements grows the vector to `max(4, max(2 * cap, len + additional))` when that does not overflow and its
layout is valid. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hfg : Spec (Labels.label X86.Code.F.Finish_grow_52237265.sym) (FinishGrow1.Pre 16) (FinishGrow1.Post 16 8)) :
    Spec (Host.addrOf k) PreR (Post 16 8 nc) := by
  intro m ⟨hpre, hreq⟩
  have hc : capOf m < 2 ^ 63 := by have := hpre.capOk; omega
  have hnc : nc m < 2 ^ 64 := by have := hpre.fit; unfold nc at *; omega
  have hnz : nc m ≠ 0 := by unfold nc; omega
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  refine walk_then hp wA hwf (by walk_ret) rfl (matchA m _) ⟨fun st0 ⟨_, hc0, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have h1 : (SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) = true := hc0.1
    have h2 : GrowAmortized.ncC.eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) = true :=
      GrowAmortized.ncC_eval.mpr (by unfold GrowAmortized.lenOf GrowAmortized.addOf; unfold reqOf at hreq; omega)
    have h3 : GrowAmortized.ncC.eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) =
        !(SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval
          (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) := rfl
    rw [h3, h1] at h2
    exact absurd h2 (by decide)
  have hl0 := load_eq (m := m) (R := [(selfOf m, 16), (B m, 56)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 19)).toBitVec) (r := 0) (off := 0) rfl hpre.sMap (by decide)
  rw [BitVec.add_zero] at hl0
  have hA := atCall hpre wA_ok hnc (nc_eval hl0 hc hreq) hm1
  exact call_leaf hpc1 hfg (fgPre hpre hnz hA) fun st2 hpc2 hsp2 hQ => fromB hp wB wB_ok hpre hA hQ hsp2 hpc2

end

end

end X86.Pilot.GrowNNReserveH
