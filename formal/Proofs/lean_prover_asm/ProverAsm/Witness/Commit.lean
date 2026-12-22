module

public import Bridge.ProverAsm.Statement.Commit.X64
public import XmssAsm.Witness.Mem
public import NativeRustc.Bytes

/-!
# The commitment's table has a memory

`nttAt_exists`: for every `dim ≤ 63` a memory holds the table of `standard(dim)` (`NttAt`), so the hypothesis that
the contracts of `twiddle`, `run_layers`, `transform`, `rows` take of the table, and the result `standard` and
`commit_keeping` promise, are not vacuous. That the contracts' values are the models' is
`ProverAsm.Contract.Commit.Equiv`.
-/

public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash XmssAsm.Witness
open ProverAsm.Statement.Commit

/-! ## The table of `standard(dim)` has a memory -/

private theorem length_flatMap_toBytes : ∀ xs : List K, (xs.flatMap K.toBytes).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_toBytes xs, K.toBytes,
      NativeRustc.length_wordBytes, List.length_cons]
    omega

private theorem length_flatMap_le {α : Type} (f : Nat → List α) (c : Nat) :
    ∀ l : List Nat, (∀ i ∈ l, (f i).length ≤ c) → (l.flatMap f).length ≤ c * l.length
  | [], _ => by simp
  | i :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_flatMap_le f c l fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    have := h i List.mem_cons_self
    rw [Nat.mul_succ]
    omega

private theorem length_nttEvals_le (dim : Nat) : (nttEvals dim).length ≤ dim * dim := by
  have := length_flatMap_le (evalRow dim) dim (List.range dim) fun i _ ↦ by simp [evalRow]
  simpa [nttEvals] using this

private theorem length_nttTables (dim : Nat) : (nttTables dim).length = 768 * dim := by
  have h : ∀ l : List Nat, (l.flatMap (nttTable dim)).length = 768 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [nttTable]
      omega
  simpa [nttTables] using h (List.range dim)

private def p : BitVec 64 := 0x1000
private def tb : BitVec 64 := 0x100000
private def ev : BitVec 64 := 0x1000000

/-- The memory: the header's six words, the tables at `tb`, the evaluations at `ev`. -/
private def mem (dim : Nat) : DataMem :=
  let e := nttEvals dim
  let d1 := storeBytes {} p (wordBytes e.length.toUInt64)
  let d2 := storeBytes d1 (off p 8) (wordBytes ev.toNat.toUInt64)
  let d3 := storeBytes d2 (off p 16) (wordBytes e.length.toUInt64)
  let d4 := storeBytes d3 (off p 24) (wordBytes dim.toUInt64)
  let d5 := storeBytes d4 (off (off p 24) 8) (wordBytes tb.toNat.toUInt64)
  let d6 := storeBytes d5 (off (off p 24) 16) (wordBytes dim.toUInt64)
  let d7 := storeBytes d6 tb ((nttTables dim).flatMap K.toBytes)
  storeBytes d7 ev (e.flatMap K.toBytes)

/-- **The table of `standard(dim)` has a memory**: `NttAt` holds of `mem dim`. -/
theorem nttAt_exists (dim : Nat) (hdim : dim ≤ 63) : ∃ (d : DataMem) (q e t : BitVec 64), NttAt d q e t dim := by
  have hw : ∀ w : UInt64, (wordBytes w).length = 8 := NativeRustc.length_wordBytes
  have he := length_nttEvals_le dim
  have ht := length_nttTables dim
  have hel : ((nttEvals dim).flatMap K.toBytes).length = 8 * (nttEvals dim).length :=
    length_flatMap_toBytes _
  have htl : ((nttTables dim).flatMap K.toBytes).length = 8 * (nttTables dim).length :=
    length_flatMap_toBytes _
  have hdd : dim * dim ≤ 63 * 63 := Nat.mul_le_mul hdim hdim
  have a0 : p.toNat = 0x1000 := rfl
  have a1 : (off p 8).toNat = 0x1008 := rfl
  have a2 : (off p 16).toNat = 0x1010 := rfl
  have a3 : (off p 24).toNat = 0x1018 := rfl
  have a4 : (off (off p 24) 8).toNat = 0x1020 := rfl
  have a5 : (off (off p 24) 16).toNat = 0x1028 := rfl
  have a6 : tb.toNat = 0x100000 := rfl
  have a7 : ev.toNat = 0x1000000 := rfl
  have hw1 := hw (nttEvals dim).length.toUInt64
  have hw2 := hw ev.toNat.toUInt64
  have hw3 := hw dim.toUInt64
  have hw4 := hw tb.toNat.toUInt64
  refine ⟨mem dim, p, ev, tb, ⟨⟨(nttEvals dim).length, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩,
    le_refl _, by omega, by decide, by decide⟩, by show ev.toNat + _ ≤ _; rw [a7]; omega, ?_⟩,
    ⟨dim, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, le_refl _, by omega, by decide, by decide⟩,
    by show tb.toNat + _ ≤ _; rw [a6]; omega, ?_⟩
  · iterate 7 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 6 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 5 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 4 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 3 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 2 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)

end ProverAsm.Witness.Commit

end
