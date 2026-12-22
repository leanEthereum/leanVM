module

public import ProverAsm.Runtime.LibcWitness.Realloc
public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Heavy
public import Bridge.Elf.X64.BinaryBridge
public import NativeRustcX64.Callees
public meta import Bridge.Elf.X64.BinaryBridge
public meta import Elf.X64.Frame
public meta import ProverAsm.Runtime.LibcWitness.Code
public meta import Bridge.NativeRustcX64.Code.Common.Memcpy
public meta import Bridge.NativeRustcX64.Code.Common.Memset
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The witness host

`host`: the `Host` that `mkX64Host` builds from `spec`, the witness's C library (`libc`), rustc's
`memcpy` and `memset`, and `TOPOLOGY` and `POOL` as read-only sections, at `lay`. No instruction
of it writes the vector registers or the direction flag (`host_dfKept`).
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- A host whose program writes neither the vector registers nor the direction flag keeps the
direction flag. -/
theorem dfKept_of_all [h : Host] (hall : h.prog.all noZmmsDf = true) : DfKept := by
  have e : stripZmmsDfHost h = h := by
    obtain ⟨prog, layout, had⟩ := h
    change prog.all noZmmsDf = true at hall
    have hp : stripProg zmmsDfKeep ⟨prog, layout, had⟩ = prog := by
      apply List.ext_getElem?
      intro i
      rw [stripProg, List.getElem?_map, @Host.exe_getElem? ⟨prog, layout, had⟩ i]
      cases hd : prog[i]? with
      | none => rfl
      | some d =>
        have hno : noZmmsDf d = true := List.all_eq_true.mp hall d (List.mem_of_getElem? hd)
        simp [stripWith, zmmsDfKeep, hno]
    have hl : ∀ q (_ : q = prog), HEq (stripLayout ⟨prog, layout, had⟩ q) layout := by
      intro q hq
      subst hq
      cases layout
      rfl
    have mk : ∀ {p p' : Program} {l : Kraken.Layout p} {l' : Kraken.Layout p'} {a a'},
        p = p' → HEq l l' → (Host.mk p l a : Host) = Host.mk p' l' a' := by
      intro p p' l l' a a' hpp hll
      subst hpp
      cases hll
      rfl
    exact mk hp (hl _ hp)
  exact e ▸ dfKept_stripZmmsDf h

/-- The sizes of a function's directives that the layout sizes, from `addr`: every instruction 4
bytes, an alignment to `n` the padding to the next multiple of `n` (`n` bytes where `addr` is one
already, since a layout size is positive). -/
def witnessSizes (addr : Nat) : List Directive → List Nat
  | [] => []
  | .instr _ :: ds => 4 :: witnessSizes (addr + 4) ds
  | .align n _ :: ds =>
    let p := if (n - addr % n) % n = 0 then n else (n - addr % n) % n
    p :: witnessSizes (addr + p) ds
  | _ :: ds => witnessSizes addr ds

/-- The witness's functions and sections. -/
def spec : X64ElfSpec where
  codeFns := [("libc", libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code)]
  rodataSecs := [(topologyLabel, List.replicate 24 0), (poolLabel, List.replicate 16 0),
    (globalPanicCountLabel, List.replicate 8 0)]
  gotSyms := []
  hiddenSyms := []

/-- A layout of `spec`: every instruction 4 bytes (`witnessSizes`), the functions at multiples of
`0x100000`, `TOPOLOGY` at `topoW`, `POOL` at `poolW` and `GLOBAL_PANIC_COUNT` at `panicW`; the GOT
slots of `runtimeSyms`, in their order, 8 bytes apart from `gotW`. -/
def lay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000]
  instrSizes := (spec.codeFns.zip [0x100000, 0x200000, 0x300000]).map fun (f, a) ↦
    witnessSizes a f.2
  rodataAddrs := [0x8000, 0x8800, 0x9800]
  gotAddrs := runtimeSyms.zipIdx.map fun (l, j) ↦ (l, gotW.toNat + 8 * j)

theorem lay_structuralOk : lay.structuralOk spec = true := by heavy_decide

/-- **The witness host.** -/
instance host : Host := mkX64Host spec lay lay_structuralOk

theorem host_all : host.prog.all noZmmsDf = true := by heavy_decide

theorem host_dfKept : DfKept := dfKept_of_all host_all

theorem host_libc : ∃ k, Placed libc k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)

theorem host_memcpy : ∃ k, Placed Common.Memcpy.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)

theorem host_memset : ∃ k, Placed Common.Memset.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)

theorem host_topo : addrOf topologyLabel = topoW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 0 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_pool : addrOf poolLabel = poolW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 1 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_panic : addrOf globalPanicCountLabel = panicW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 2 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `gotW + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms,
    gotAddr l = gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec =
      gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by heavy_decide
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by heavy_decide
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

end ProverAsm.Runtime.LibcWitness

end
