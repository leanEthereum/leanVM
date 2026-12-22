module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcX64.Wrapper.Code.Bool
public meta import Bridge.NativeRustcX64.Wrapper.Code.Bool

/-!
# A cut proof of a GOT-indirect call: the wrapper `sphincs_verify_bool`

`sphincs_verify_bool` of the pinned x86-64 assembly (`wrapper-x86_64.s`): `push %rax` (alignment),
`call *sphincs_verify@GOTPCREL(%rip)`, `cmpq $1, %rax; sete %al`, `pop %rcx`, `ret`. The call goes
through the GOT slot of `sphincs_verify`, as the prover's calls of `malloc`, `memcpy` and `memset`
do.

The entry cut is `Cut2.entryGot`: the frame (region 0: the call's return slot, the pushed `rax`,
the return address) and the GOT slot (region 1, a read-only label region at `sphincs_verify@GOTPCREL`
holding the word `.label sphincs_verify`). The walk needs nothing else: its call leaf is
`Stop.call "sphincs_verify"`, and `At2.call` takes the callee's `Spec (label! "sphincs_verify")`
as for a direct call. The loader's hypothesis is `GotAt` of `Bridge.Elf.X64.Spec.Got`; the callee's
footprint, the 64 bytes below the frame, is apart from the slot because `GotAt` puts the slot apart
from the stack.

- `wEntry`, `wPost`: the walks, their leaves checked by the kernel;
- `wrapper_bool_spec`: given the callee's contract (RAX an abstract function `sq` of RDI), the
  loader's `GotAt`, and a stack, the wrapper returns with the low byte of RAX 1 iff `sq rdi = 1`.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Got

open NativeRustcX64.Wrapper.Bool

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The callee. -/
abbrev callee : Label := "sphincs_verify"

/-- The entry: the 16-byte frame below the return address and the GOT slot of `callee`; the call
returns to directive 3. -/
def entry : Cut2 := Cut2.entryGot 16 [] [callee] 3

/-- The callee-saved registers besides the ones the wrapper does not touch, as at the entry. -/
def keep : List (Reg64 × Sym) := [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- After the call: RAX the callee's result (ghost 20); the slot still holds the callee. -/
def post : Cut2 where
  i := 3
  rs := [(17, 24), (18, 8)]
  regs := ([(.rsp, .ptr 0 8), (.rax, .var 20)] : List (Reg64 × Sym)) ++ keep
  words := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 0⟩, ⟨1, 0, 8, .label callee⟩]
  dirty := [(0, 0, 16)]
  labels := [(gotLabel callee, 1)]
  ro := [1]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-! ## The facts -/

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section
variable [Host] {k : Nat} {m0 : MachineData} {sq : BitVec 64 → BitVec 64}

/-- The callee's footprint, outer memory: the 64 bytes below the frame. -/
def Out (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 64) 64 a

/-- The callee's contract: RAX `sq` of RDI, the callee-saved registers and mapped bytes kept, memory
outside the 64 bytes below RSP as it was. -/
def KPost (sq : BitVec 64 → BitVec 64) (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 64) 64) ∧
    m'.regs.get64 .rax = sq (m.regs.get64 .rdi)

/-- After the call: ghost 20 is the callee's result. -/
def Pc (sq : BitVec 64 → BitVec 64) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => g 20 = sq (m0.regs.get64 .rdi)

/-- The exit: the return address, RSP past it, the callee-saved registers and mapped bytes kept,
memory as it was but the frame's 16 bytes, the window below and what was not data memory; the low
byte of RAX is 1 iff `sq` of RDI is 1. -/
def Done (sq : BitVec 64 → BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem
      (fun a => InRange (rspOf m0 - BitVec.ofNat 64 16) 16 a ∨ Out m0 a ∨ Unm m0 a) ∧
    BitVec.setWidth 8 (st.data.regs.get64 .rax) =
      if sq (m0.regs.get64 .rdi) = 1#64 then 1#8 else 0#8

/-- The loader's slot and the stack, as `toNat` facts. -/
theorem layout (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    80 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ NoWrap (gotAddr callee) 8 ∧
      ((gotAddr callee).toNat + 8 ≤ (rspOf m0).toNat - 80 ∨
        (rspOf m0).toNat + 8 ≤ (gotAddr callee).toNat) := by
  obtain ⟨h1, h2, -⟩ := hstack
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 callee (by simp)
  have hlo : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := by bv_omega
  unfold Apart at hap
  rw [hlo] at hap
  exact ⟨h1, h2, hnw, by omega⟩

/-- The regions of the entry cut. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 24) ∨ (r = 1 ∧ b = g 18 ∧ n = 8) := by
  match r, h with
  | 0, h =>
    have : (some (g 17, 24) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inl ⟨rfl, this.1.symm, this.2.symm⟩
  | 1, h =>
    have : (some (g 18, 8) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inr ⟨rfl, this.1.symm, this.2.symm⟩
  | r + 2, h => exact absurd h (by simp [Cut.envAt, Cut.env, Cut.regions, entry, Cut2.entryGot,
      Cut2.entry, Cut.entry, gotLabs])

/-- The entry's ghosts for the frame's base and the slot's. -/
theorem entry_ghosts (m0 : MachineData) :
    entryG m0 16 (gotLabs [callee]) 17 = rspOf m0 - BitVec.ofNat 64 16 ∧
      entryG m0 16 (gotLabs [callee]) 18 = gotAddr callee := by
  refine ⟨?_, ?_⟩
  · rw [entryG_low (by decide)]
    rfl
  · unfold entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl

/-- **The entry's regions are well formed**: the frame and the slot, from the stack and `GotAt`. -/
theorem wf_entry (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).WFRo := by
  obtain ⟨hr1, hr2, hnw, hap⟩ := layout hgot hstack
  obtain ⟨g17, g18⟩ := entry_ghosts (m0 := m0)
  have hb : (rspOf m0 - BitVec.ofNat 64 16).toNat = (rspOf m0).toNat - 16 := by bv_omega
  have hlo : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := by bv_omega
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hr hne h h' => ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]; omega
    · rw [g18]; exact hnw
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]
      have := (hstack.2.2.shift (o := 64) (n' := 24) (by omega)) i hi
      rwa [show rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 64 = rspOf m0 - BitVec.ofNat 64 16
        by bv_omega] at this
    · rw [g18]
      exact GotAt.mapped hgot (by simp) i hi
  · have hr0 : r = 0 := by
      rcases entry_regions h with ⟨h0, -⟩ | ⟨h1, -⟩
      · exact h0
      · exact absurd (by simp [entry, Cut2.entryGot, Cut2.entry, Cut.env, Cut.envAt, gotRo] : 1 ∈
          (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).roRegions) (by rw [h1] at hr; exact hr)
    subst hr0
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩
    · rcases entry_regions h' with ⟨h0, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h0.symm hne
      · rw [g17, g18]
        omega
    · exact absurd h1 (by omega)

/-- The slot's word at the entry, from `GotAt` alone: what `At2.entry2` asks of the cut's words. -/
theorem entry_words (hgot : GotAt m0 80 [] [callee]) :
    ∀ w ∈ entry.words.drop 1, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0)) i) :=
  entryGot_words (rest := []) (syms := [callee]) (ret := 3)
    (fun _ hl _ hi => hgot.byte hl hi)

end

end

end NativeRustcX64.Sym.Cfg.Test.Got
