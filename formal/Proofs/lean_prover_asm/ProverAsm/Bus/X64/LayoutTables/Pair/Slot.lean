module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair

/-!
# `pair`: the slots

At `j1` (`j2`) `push` (`pull`) has room for one more element: the 24 bytes after its elements, at the
pointer plus `24 · len` as the code computes it (`slotAt`), are a new region of `t1` (`t2`), born
(`j1_step`, `j2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FlushesPair

set_option Elab.async false

@[expose] public section

/-- The slot's address: the pointer plus `24 · len`. -/
theorem slotAt_eval [Kraken.Labels] (env : Env) (p l : Nat) :
    (slotAt p l).eval env = env.vars p + BitVec.ofNat 64 (24 * (env.vars l).toNat) := by
  simp only [slotAt, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_mul, BitVec.mul_assoc,
    ← BitVec.mul_add, BitVec.mul_comm]
  rfl

set_option linter.deprecated false in
/-- A cut's first `p` regions among `fixedRs`. -/
theorem rs_take_fixed {c : Cut2} {p : Nat} (h : (c.rs.take p).all (fun q => fixedRs.contains q) = true) {r : Nat}
    (hr : r < p) {q : Nat × Nat} (hq : c.rs[r]? = some q) : q ∈ fixedRs := by
  have : (c.rs.take p)[r]? = some q := by rw [List.getElem?_take, if_pos hr]; exact hq
  simpa using List.all_eq_true.mp h q (List.mem_of_getElem? this)

sym_walk wJ1 := run code (jumpTable code) cuts j1.i j1.S

sym_walk wJ2 := run code (jumpTable code) cuts j2.i j2.S

/-- `push`'s slot, ghost 23. -/
def σT1 : List (Nat × Sym) := [(23, slotAt 21 22)]

/-- `pull`'s slot, ghost 27. -/
def σT2 : List (Nat × Sym) := [(27, slotAt 25 26)]

/-- **The edge from `j1` to `t1`.** -/
theorem j1_edge : edgeOk2 σT1 j1 t1 4 wJ1.S0 [] = true := by decide +kernel

/-- **The edge from `j2` to `t2`.** -/
theorem j2_edge : edgeOk2 σT2 j2 t2 3 wJ2.S0 [] = true := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {m0 : MachineData}

/-- **From `j1` to `t1`**: `push`'s slot born. -/
theorem j1_step (hp : Placed code k) (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) j1 (PJ1 rt σ0 bP bL lP lL m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) t1 (PT1 rt σ0 bP bL lP lL m0) g' st') st := by
  obtain ⟨hdf, h22, hlt, h26, hle, hheap⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let g' := gOf σT1 (j1.envAt k g st.data)
  have hfx : Fixed m0 48 g' := hA.fixed.of_low fun j hj => by
    simp only [g', gOf, fixed_sv (σ := σT1) (by decide) hj]; rfl
  have h23 : g' 23 = g 21 + BitVec.ofNat 64 (24 * lP) := by
    show (slotAt 21 22).eval (j1.envAt k g st.data) = _
    rw [slotAt_eval, ← h22]
    rfl
  have hheap' := heap_leaf hpre hS hA hm (lim := []) (by decide +kernel) (by decide) hheap
  obtain ⟨σ, -, -, hP, -⟩ := id hheap'
  have hxl : (NativeRustcX64.bytesOf m0.dmem bP.ptr (24 * lP)).length = 24 * lP := by
    simp [NativeRustcX64.bytesOf]
  refine .done _ ⟨g', hA.next (B := t1) hm hpc j1_edge
    (slot_fresh hpre hS (B := t1) (p := 4) (by decide) (by decide) hfx
      (fun r hr q hq => rs_take_fixed (c := t1) (p := 4) (by decide) hr hq) hP (by rw [hxl]; show _ ≤ 24 * (g 20).toNat; omega)
      (by rw [hxl]; show some (g' 23, 24) = _; rw [h23]; rfl))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨hm.df.trans hdf, h22, hlt, h26, hle, hheap'⟩, h23⟩⟩
  simp only [t1, List.mem_singleton] at hq
  subst hq
  show (slotAt 21 22).eval _ = (t1.envAt k g' st'.data).base 4 + BitVec.ofInt 64 0
  rw [Env.base_eq (show (t1.envAt k g' st'.data).regions[4]? = some (g' 23, 24) from rfl), slotAt_eval,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h23, ← h22]
  rfl

/-- **From `j2` to `t2`**: `pull`'s slot born. -/
theorem j2_step (hp : Placed code k) (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) j2 (PJ2 rt σ0 bP bL lP lL m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) t2 (PT2 rt σ0 bP bL lP lL m0) g' st') st := by
  obtain ⟨hdf, h22, hlt, h26, hle, hheap⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let g' := gOf σT2 (j2.envAt k g st.data)
  have hfx : Fixed m0 48 g' := hA.fixed.of_low fun j hj => by
    simp only [g', gOf, fixed_sv (σ := σT2) (by decide) hj]; rfl
  have h27 : g' 27 = g 25 + BitVec.ofNat 64 (24 * lL) := by
    show (slotAt 25 26).eval (j2.envAt k g st.data) = _
    rw [slotAt_eval, ← h26]
    rfl
  have hheap' := heap_leaf hpre hS hA hm (lim := []) (by decide +kernel) (by decide) hheap
  obtain ⟨σ, -, -, -, hL⟩ := id hheap'
  have hxl : (NativeRustcX64.bytesOf m0.dmem bL.ptr (24 * lL)).length = 24 * lL := by
    simp [NativeRustcX64.bytesOf]
  refine .done _ ⟨g', hA.next (B := t2) hm hpc j2_edge
    (slot_fresh hpre hS (B := t2) (p := 3) (by decide) (by decide) hfx
      (fun r hr q hq => rs_take_fixed (c := t2) (p := 3) (by decide) hr hq) hL (by rw [hxl]; show _ ≤ 24 * (g 24).toNat; omega)
      (by rw [hxl]; show some (g' 27, 24) = _; rw [h27]; rfl))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨hm.df.trans hdf, h22, hlt, h26, hle, hheap'⟩, h27⟩⟩
  simp only [t2, List.mem_singleton] at hq
  subst hq
  show (slotAt 25 26).eval _ = (t2.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
  rw [Env.base_eq (show (t2.envAt k g' st'.data).regions[3]? = some (g' 27, 24) from rfl), slotAt_eval,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h27, ← h26]
  rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
