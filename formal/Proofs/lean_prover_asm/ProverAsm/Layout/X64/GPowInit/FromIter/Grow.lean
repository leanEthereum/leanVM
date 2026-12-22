module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Loop
public import ProverAsm.Runtime.X64.Reserve

/-!
# `spec_from_iter`: the slot, the `Vec` grown

At `h` (`h_step`): with room in the `Vec`, the slot after its terms (`t`); else `isa`'s `do_reserve_and_handle`
(`RawVec.ReserveSpecFor`, `reserve_isa_spec`), whose return is `rv`, and from there (`rv_step`) the slot in the new
block.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base base17 usize_leaf)
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive stackRegion)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts h.i h.S

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, BitVec.toNat_mul, Nat.mul_comm]

/-- The slot after `i` terms, from the pointer (ghost `p`) and the length (33). -/
def slotOf (p : Nat) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 (.var 33) (.lit 8))

/-- The edge from `h` to `t`: the slot. -/
def σHT : List (Nat × Sym) := [(39, slotS)]

/-- The edge from `rv` to `t`: the new capacity and pointer, the slot. -/
def σRT : List (Nat × Sym) := [(35, .var 38), (36, .var 37), (39, slotOf 38)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The slot as `t`'s born region**, in the `Vec`'s block after its `i` terms, `i` below the capacity. -/
theorem fresh_slot (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st)
    (h0 : A.rs[0]? = some (17, 104)) (h1 : A.rs[1]? = some (5, 24)) (h2 : A.rs[2]? = some (19, 8))
    (h19 : g 19 = ps) {g' : Nat → BitVec 64} (e17 : g' 17 = g 17) (e5 : g' 5 = g 5) (e19 : g' 19 = g 19)
    {σ : RtState} {d : MachineData} {b : BitVec 64} {cap i : Nat} (hnb : NewBlk σ0 m0 σ d b (8 * cap))
    (hi : i < cap) (e39 : g' 39 = b + BitVec.ofNat 64 (8 * i)) : Fresh2 m0 d (Out σ0 S m0) t g' 3 := by
  have hB := hpre.base
  have hslot := hnb.sub (o := 8 * i) (n' := 8) (by omega) (by decide)
  rw [← e39] at hslot
  refine ProverAsm.Bus.X64.Coarsen.fresh_newBlk (B := t) rfl (by decide) (by decide) rfl hslot
    fun r2 hr2 b2 n2 hb2 => ?_
  have hb2' : (A.regions g)[r2]? = some (b2, n2) := by
    rw [Cut.regions_get] at hb2 ⊢
    match r2, hr2 with
    | 0, _ => rw [h0]; simpa [t, rs3, e17] using hb2
    | 1, _ => rw [h1]; simpa [t, rs3, e5] using hb2
    | 2, _ => rw [h2]; simpa [t, rs3, e19] using hb2
  refine ⟨?_, fun j hj => ent_of hB hS (rs3_ok hpre hS hA h0 h1 h2 h19 hr2 hb2' j hj)⟩
  rw [Cut.regions_get] at hb2'
  match r2, hr2 with
  | 0, _ => rw [h0] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega
  | 1, _ => rw [h1] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega
  | 2, _ => rw [h2] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega

/-- The slot's address. -/
theorem eval_slot {env : Env} {p : Nat} : (slotOf p).eval env = env.vars p + BitVec.ofNat 64 (8 * (env.vars 33).toNat) := by
  show BinOp.apply .add .W64 (env.vars p) (BinOp.apply .mul .W64 (env.vars 33) (BitVec.ofNat 64 8)) = _
  rw [ProverAsm.Bus.X64.Coarsen.add64, mul8]

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
