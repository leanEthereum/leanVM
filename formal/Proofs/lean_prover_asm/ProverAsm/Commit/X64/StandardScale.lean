module

public import ProverAsm.Commit.X64.StandardScaleExec
public import ProverX64V3Clmul.Field.Inv.Contract

/-!
# `standard`'s scaling

From the rows written (`AtB41`) to the tables' `malloc` (`AtB47`): each row times its first entry's inverse,
`evW dim i`, in place (`Scaled`). Per row (`ScHead i`, `b42`) the code calls `F64::inv` on the row's first
(`InvPost`), then multiplies each word of the row (`ScIn i t`, `b45`) by the inverse.

`F64::inv` reads `gf2_64::FROBENIUS`: `FrobEntry` is the table at the entry, off the stack, none of the runtime's
and apart from the result, which the statement's next round adds to `StandardPre`; it holds along the run
(`frob_along`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverAsm.FieldE
open ProverX64V3Clmul.Field.Inv

@[expose] public section

section
variable [Kraken.Labels]

/-- **`FROBENIUS` at the entry**: its tables, data memory off the stack, none of the runtime's, apart from the
result. -/
def FrobEntry (σ0 : RtState) (S : Nat) (m0 : MachineData) : Prop :=
  FrobeniusAt m0.dmem (addrOf frobLabel) ∧ BufAt m0 S (addrOf frobLabel) 6144 ∧
    (∀ i < 6144, ¬ σ0.own (addrOf frobLabel + BitVec.ofNat 64 i)) ∧
    Apart (reg m0 .rdi) nttBytes (addrOf frobLabel) 6144

end

/-- Entry `u` of row `j` after rows below `i` and the first `t` entries of row `i` are scaled. -/
def scW (dim i t j u : Nat) : BitVec 64 :=
  if j < i ∨ (j = i ∧ u < t) then (evW dim j).getD u 0 else (rawW dim j).getD u 0

/-- **The vector, scaled up to row `i`'s entry `t`**: entry `u` of row `j` at word `aOf dim j + u` of `P`. -/
def Scaled (d : DataMem) (P : BitVec 64) (dim i t : Nat) : Prop :=
  ∀ j u, j < dim → u < dim - j → W d (P + BitVec.ofNat 64 (8 * (aOf dim j + u))) (scW dim i t j u)

/-- The frame words along the scaling. -/
def sclOffs : List Nat := [8, 32, 40, 200, 440, 448, 456]

/-- Their values: the basis, the field's `27` (16 bytes), the result's address, the vector's capacity, pointer and
length. -/
def sclVals (dim : Nat) (B P out : BitVec 64) : List (BitVec 64) :=
  [B, BitVec.ofNat 64 27, 0#64, out, BitVec.ofNat 64 (nOf dim), P, BitVec.ofNat 64 (nOf dim)]

section
variable [Kraken.Labels] [Host]
variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P : BitVec 64)

/-- **At a row's scaling** (`b42`): rows below `i` scaled. -/
structure ScHead (i : Nat) (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b42Offset)
  sl : Slots st.data.dmem m0 sclOffs (sclVals dim B P (reg m0 .rdi))
  sc : Scaled st.data.dmem P dim i 0
  lt : i < dim
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  rdx : reg st.data .rdx = BitVec.ofNat 64 dim
  rcx : reg st.data .rcx = P + BitVec.ofNat 64 (8 * aOf dim i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * (dim - i))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nOf dim - aOf dim i)

/-- **In a row's scaling** (`b45`): its first `t` entries scaled, the inverse in XMM0, `27` in XMM4, the lookup in
XMM5. -/
structure ScIn (i t : Nat) (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b45Offset)
  sl : Slots st.data.dmem m0 sclOffs (sclVals dim B P (reg m0 .rdi))
  sc : Scaled st.data.dmem P dim i t
  lt : i < dim
  tlt : t < dim - i
  rax : reg st.data .rax = BitVec.ofNat 64 (8 * t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (i + 1)
  rcx : reg st.data .rcx = P + BitVec.ofNat 64 (8 * aOf dim (i + 1))
  rdx : reg st.data .rdx = P + BitVec.ofNat 64 (8 * aOf dim i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * (dim - i))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nOf dim - aOf dim (i + 1))
  mm0 : lane64 (st.data.zmms.get512 .mm0) 0 = inv64 ((rawW dim i).getD 0 0)
  mm4 : lane64 (st.data.zmms.get512 .mm4) 0 = BitVec.ofNat 64 27 ∧ lane64 (st.data.zmms.get512 .mm4) 1 = BitVec.ofNat 64 0
  mm5 : lane64 (st.data.zmms.get512 .mm5) 0 = BitVec.ofNat 64 lutLo ∧
    lane64 (st.data.zmms.get512 .mm5) 1 = BitVec.ofNat 64 lutHi

/-- **The rows scaled** (`b47`, the tables' `malloc`). -/
structure AtB47 (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b47Offset)
  sl : Slots st.data.dmem m0 sclOffs (sclVals dim B P (reg m0 .rdi))
  sc : Scaled st.data.dmem P dim dim 0
  rdx : reg st.data .rdx = BitVec.ofNat 64 dim

end

end

/-! ## The scaled words -/

public section

theorem evW_getD {dim i t : Nat} (ht : t < dim - i) :
    (evW dim i).getD t 0 = mul64 ((rawW dim i).getD t 0) (inv64 ((rawW dim i).getD 0 0)) := by
  have hl := length_rawW dim i
  simp only [evW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show t < (rawW dim i).length
    by omega), Option.map_some, Option.getD_some, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (show 0 < (rawW dim i).length by omega)]

/-- Two entries of the vector at the same word are the same entry. -/
theorem aOf_inj {dim j u i t : Nat} (hu : u < dim - j) (hi : i < dim) (ht : t < dim - i)
    (h : aOf dim j + u = aOf dim i + t) : j = i ∧ u = t := by
  rcases Nat.lt_trichotomy j i with hji | rfl | hji
  · have := aOf_mono dim (show j + 1 ≤ i by omega)
    rw [aOf_succ] at this
    omega
  · omega
  · have := aOf_mono dim (show i + 1 ≤ j by omega)
    rw [aOf_succ] at this
    omega

theorem Scaled.of_rows {d : DataMem} {P : BitVec 64} {dim : Nat} (h : Rows d P dim dim 0) : Scaled d P dim 0 0 :=
  fun j u hj hu => by
    rw [scW, ite_eq_right (by omega)]
    exact h j u (.inl ⟨hj, hu⟩)

theorem Scaled.keep {d d' : DataMem} {P : BitVec 64} {dim i t : Nat} (h : Scaled d P dim i t) (hd : dim < 64)
    (hw : ∀ n < nOf dim, ∀ x, W d (P + BitVec.ofNat 64 (8 * n)) x → W d' (P + BitVec.ofNat 64 (8 * n)) x) :
    Scaled d' P dim i t := fun j u hj hu => hw _ (aOf_lt hd hj hu) _ (h j u hj hu)

theorem Scaled.raw {d : DataMem} {P : BitVec 64} {dim i t : Nat} (h : Scaled d P dim i t) (hi : i < dim) {u : Nat}
    (hu : t ≤ u) (hu' : u < dim - i) : W d (P + BitVec.ofNat 64 (8 * (aOf dim i + u))) ((rawW dim i).getD u 0) := by
  have := h i u hi hu'
  rwa [scW, ite_eq_right (by omega)] at this

/-- **Entry `t` of row `i` scaled.** -/
theorem Scaled.write {d d' : DataMem} {P : BitVec 64} {dim i t : Nat} (h : Scaled d P dim i t) (hi : i < dim)
    (ht : t < dim - i)
    (hw : ∀ j u, j < dim → u < dim - j → aOf dim j + u ≠ aOf dim i + t → ∀ x,
      W d (P + BitVec.ofNat 64 (8 * (aOf dim j + u))) x → W d' (P + BitVec.ofNat 64 (8 * (aOf dim j + u))) x)
    (hn : W d' (P + BitVec.ofNat 64 (8 * (aOf dim i + t))) ((evW dim i).getD t 0)) : Scaled d' P dim i (t + 1) := by
  intro j u hj hu
  by_cases he : aOf dim j + u = aOf dim i + t
  · obtain ⟨rfl, rfl⟩ := aOf_inj hu hi ht he
    simpa [scW] using hn
  · have := hw j u hj hu he _ (h j u hj hu)
    have hne : ¬ (j = i ∧ u = t) := fun ⟨h1, h2⟩ => he (by rw [h1, h2])
    have : scW dim i (t + 1) j u = scW dim i t j u := by
      simp only [scW]
      congr 1
      apply propext
      omega
    rwa [this]

/-- A row scaled is the next row's start. -/
theorem Scaled.next {d : DataMem} {P : BitVec 64} {dim i : Nat} (h : Scaled d P dim i (dim - i)) :
    Scaled d P dim (i + 1) 0 := fun j u hj hu => by
  have := h j u hj hu
  have e : scW dim (i + 1) 0 j u = scW dim i (dim - i) j u := by
    simp only [scW]
    congr 1
    apply propext
    omega
  rwa [e]

end

end ProverAsm.Commit.X64.Standard
