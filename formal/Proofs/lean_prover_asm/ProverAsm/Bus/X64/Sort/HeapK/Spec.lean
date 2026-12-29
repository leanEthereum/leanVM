module

public import ProverAsm.Bus.X64.Sort.HeapK.Turn
public import ProverAsm.Bus.X64.Sort.Stop
public import ProverAsm.Contract.Sort.Unstable

/-!
# `heapsort`'s contract, for every monomorph of the shape

`cut_step`: from each cut (`node`, `fact`) the code reaches the return or a cut of smaller measure `μ`.
`heapsort_nostop`: from the entry (`entry_step`), by `Cfg.spec2`, the code meets `UnstableSpec` from one element on and
never stops, the slice ending `heapsort le xs` (`Model.Sort.Heap`), a sorted permutation (`heapsort_perm`,
`heapsort_sorted`); `heapsort_spec` is the contract with the stop. The empty slice is left out: from `0` the loop's
counter wraps and the code runs `2^64` turns.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {At : DataMem → BitVec 64 → α → Prop}
  {le : α → α → Prop} [DecidableRel le] {rt : Runtime} {S : Nat} {xs : List α} {k : Nat}

/-- **Each cut's step.** -/
theorem cut_step {C : Code s At le} {σ : RtState} {m0 : MachineData} (h : Hyp C rt S σ xs m0 k) (n : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtH s k S xs m0 (node s n) (fact s rt σ At le xs m0 n) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k n g st) st := by
  match n, hA with
  | 0, hA => exact top_step h hA
  | 1, hA => exact sw_step h hA
  | 2, hA => exact sw0_step h hA
  | 3, hA => exact sf_step h hA
  | 4, hA => exact sf2_step h hA
  | _ + 5, hA => exact c7_step h hA

/-- **A `heapsort` of the shape meets its contract without a stop** from one element on, with the frame's `F` bytes of
stack. -/
theorem heapsort_nostop (C : Code s At le) (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0))
    (hS : s.F ≤ S) (hloc : Local At s.sz) (hmap : ElemMapped At s.sz) (hmov : Moves At s.sz)
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ {a b c}, le a b → le b c → le a c) {n1 : Nat} :
    UnstableS NoStop C.l rt S At s.sz 1 n1 le := by
  intro σ xs m0 hP
  have h : Hyp C rt S σ xs m0 k := ⟨hp, hP.1, hS, hloc, hmap, hmov, heapsort_sorted htot htrans xs⟩
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step h) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 (node s) (fun _ => Hs m0 s.sz xs.length) (fact s rt σ At le xs m0) μ
    (fun n g st hA => cut_step h n g st hA) (j := 0) hA

/-- **A `heapsort` of the shape meets its contract** from one element on, with the frame's `F` bytes of stack. -/
theorem heapsort_spec (C : Code s At le) (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0))
    (hS : s.F ≤ S) (hloc : Local At s.sz) (hmap : ElemMapped At s.sz) (hmov : Moves At s.sz)
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ {a b c}, le a b → le b c → le a c) {n1 : Nat} :
    UnstableSpec C.l rt S At s.sz 1 n1 le :=
  fun σ xs => (heapsort_nostop C hp hl hS hloc hmap hmov htot htrans σ xs).any

end

end

end ProverAsm.Bus.X64.Sort.HeapK
