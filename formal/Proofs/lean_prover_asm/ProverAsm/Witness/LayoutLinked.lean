module

public import Bridge.Elf.ElfWitness
public import ProverAsm.Bus.X64.LayoutTables.Linked
import ProverAsm.Heavy

/-!
# `LayoutLinked`, from the checked sections of the linked file

`layoutOf_spec` has the premise `LayoutLinked`: facts about the addresses of three read-only objects.
`layoutLinked_of_secs` gives it from a checked layout of the linked file (`flatSecsOk`). The check gives that each
section ends strictly below `2 ^ 64`. That two sections are not at the address `0` is a premise.

`LinkOk` and `FileAt` do not give it: no clause of the two excludes an object at the address `0`, or one that ends at
`2 ^ 64`.
-/

namespace ProverAsm.Witness.LayoutLinked

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Bus.X64.LayoutTables (LayoutLinked inPrefixLabel)

public section

/-- **Each section of a checked layout ends strictly below `2 ^ 64`.** -/
theorem flatSecsOk_lt {Instr Const : Type} {l : Sizes} : ∀ {secs : List (FlatSec Instr Const)} {k : Nat},
    flatSecsOk l secs k = true → ∀ s ∈ secs, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _, _, hs => absurd hs List.not_mem_nil
  | [s], _, h, s', hs => by
    obtain rfl := List.mem_singleton.mp hs
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | s1 :: s2 :: rest, _, h, s', hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · have := flatSecsOk_lt h.2 s2 List.mem_cons_self
      omega
    · exact flatSecsOk_lt h.2 s' hs

/-- **`LayoutLinked` from a checked layout**: `p`, `q` and `v` are the sections of the prefix `"in"`, of `KECCAK_HEAD`
and of `String`'s `fmt::Write` table. Open premises: the labels are at the sections, `p` and `q` are not at the address
`0`, and `q` and `v` have their bytes. -/
theorem layoutLinked_of_secs [Kraken.Labels] {Instr Const : Type} {l : Sizes} {secs : List (FlatSec Instr Const)}
    {k : Nat} (h : flatSecsOk l secs k = true) {p q v : FlatSec Instr Const} (hp : p ∈ secs) (hq : q ∈ secs)
    (hv : v ∈ secs) (ep : Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr)
    (eq : Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr)
    (ev : Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr) (p0 : 0 < p.vaddr) (q0 : 0 < q.vaddr)
    (qn : 288 ≤ q.byteLen) (vn : 32 ≤ v.byteLen) : LayoutLinked := by
  have h1 := flatSecsOk_lt h p hp
  have h2 := flatSecsOk_lt h q hq
  have h3 := flatSecsOk_lt h v hv
  have key : ∀ {x : Nat}, x < 2 ^ 64 → (Int64.ofNat x).toBitVec.toNat = x := fun {x} hx ↦ by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  have ne : ∀ {x : Nat}, 0 < x → x < 2 ^ 64 → (Int64.ofNat x).toBitVec ≠ 0 := fun h0 hx he ↦ by
    have := key hx
    rw [he] at this
    exact absurd this (Nat.ne_of_lt h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ep]
    exact ne p0 (by omega)
  · rw [eq]
    exact ne q0 (by omega)
  · rw [eq, key (by omega)]
    omega
  · unfold NoWrap addrOf
    rw [ev, key (by omega)]
    omega

end

#guard_axioms layoutLinked_of_secs

end ProverAsm.Witness.LayoutLinked
