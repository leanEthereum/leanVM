module

public import ProverAsm.Witness.BusEntry
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Heavy

/-!
# The `chunks_mut` jobs' invariants hold

One memory `dmC` on which the invariant of `ChunksJobSpec` holds for each of the two jobs, with the
hypotheses of its contract, so neither `FoldScalarJobSpec` nor `NextLevelJobSpec` is vacuous:

- `foldScalar_inv`: `fold_scalar`'s job (`fsY`) of one task, a window of one row (`R = 1`) of a layer
  of eight scalars (two stored rows, one full pair), the identity one run `[0, 1)`, the challenge
  `0`; its chain `w0 → a → b → p → e`, `b + 8 → c → R`;
- `nextLevel_inv`: `next_level`'s job (`nlY`) of one task, one product of the level of four scalars;
  its chain `w0 → a → h → cp`, `h + 8 → 4`.

Each word the trampolines read is a region of its own; the closures' inputs (`inF`, `inN`) are
their environments' regions, their bytes alone (`reads` through `hold_of`); the destinations are
zeroed and 8-aligned. The labels and the constants are `ProverAsm.Witness.BusEntry`'s: the memory is
its `dmE` with the jobs' regions written over (`storeAll`), apart from the constants (`rodataIn`).
-/

@[expose] public section

namespace ProverAsm.Witness.ProductsChunks

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Products
open ProverAsm.Witness.Commit ProverAsm.Witness.BusEntry XmssAsm.Witness ProverAsm.Model.Gkr

/-! ## `fold_scalar`'s job -/

abbrev dataF : BitVec 64 := 0x500000
abbrev w0F : BitVec 64 := 0x500100
abbrev aF : BitVec 64 := 0x500200
abbrev vF : BitVec 64 := 0x500300
abbrev bF : BitVec 64 := 0x500400
abbrev pF : BitVec 64 := 0x500500
abbrev cF : BitVec 64 := 0x500600
abbrev eF : BitVec 64 := 0x500700
abbrev fF : BitVec 64 := 0x500800
abbrev crF : BitVec 64 := 0x500900
abbrev prF : BitVec 64 := 0x500A00
abbrev vvF : BitVec 64 := 0x500B00
abbrev vpF : BitVec 64 := 0x500C00
abbrev xF : BitVec 64 := 0x500E00
abbrev dstF : BitVec 64 := 0x501000

/-- The job: four scalars (one row) a chunk, four in all. -/
def fsY : ChunksView where
  data := dataF
  w0 := w0F
  v := vF
  dst := dstF
  width := 4
  len := 4
  chain := [(w0F, aF.toNat), (aF, bF.toNat), (bF, pF.toNat), (off bF 8, cF.toNat), (cF, 1), (pF, eF.toNat)]

/-- The identity's one run, the rows, the challenge. -/
def identityF : List (Nat × Nat) := [(0, 1)]
def valuesF : Array E := Array.replicate 8 0
def rF : E := 0

/-- The window's environment: its two words, the fold's two, the identity's `Vec` and runs, the
rows' `Vec` and buffer, the challenge. -/
def inF : List Ent := [
  (eF, 16, w crF.toNat ++ w fF.toNat), (fF, 16, w vvF.toNat ++ w xF.toNat),
  (crF, 24, hdr 1 prF identityF.length), (prF, 16, w 0 ++ w 1),
  (vvF, 24, hdr 8 vpF valuesF.toList.length), (vpF, 192, es valuesF.toList), (xF, 24, rF.toBytes)]

/-! ## `next_level`'s job -/

abbrev dataN : BitVec 64 := 0x510000
abbrev w0N : BitVec 64 := 0x510100
abbrev aN : BitVec 64 := 0x510200
abbrev vN : BitVec 64 := 0x510300
abbrev hN : BitVec 64 := 0x510400
abbrev cpN : BitVec 64 := 0x510500
abbrev dstN : BitVec 64 := 0x511000

/-- The level: four scalars. -/
def curN : List E := List.replicate 4 0

/-- The job: chunks of `512` products, one in all. -/
def nlY : ChunksView where
  data := dataN
  w0 := w0N
  v := vN
  dst := dstN
  width := 512
  len := 1
  chain := [(w0N, aN.toNat), (aN, hN.toNat), (hN, cpN.toNat), (off hN 8, curN.length)]

/-- The level's buffer. -/
def inN : List Ent := [(cpN, 96, es curN)]

/-! ## The memory -/

/-- Each word a trampoline reads, a region. -/
def wordEnts (y : ChunksView) : List Ent := y.words.map fun x ↦ (x.1, 8, w x.2)

def entsC : List Ent :=
  wordEnts fsY ++ inF ++ [(dstF, 96, z 96)] ++ wordEnts nlY ++ inN ++ [(dstN, 24, z 24)]

theorem layOkC : LayOk (entsC.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem entsC_len : ∀ e ∈ entsC, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory: `BusEntry`'s, the jobs' regions written over it. -/
@[irreducible] def dmC : DataMem := storeAll dmE entsC

theorem hold {e : Ent} (he : e ∈ entsC) : HoldsAt dmC e.1 e.2.2 := by
  unfold dmC; exact holdsAt_storeAll entsC dmE entsC_len layOkC e he

/-- The inputs: the regions `ins`. -/
def inputsOf (ins : List Ent) (p : BitVec 64) : Prop := InRegions (ins.map fun e ↦ (e.1, e.2.1)) p

/-- A byte of an input region is an input. -/
theorem inputs_of {ins : List Ent} {e : Ent} (he : e ∈ ins) (hno : e.1.toNat + e.2.1 ≤ 2 ^ 64)
    {j : Nat} (hj : j < e.2.1) : inputsOf ins (e.1 + BitVec.ofNat 64 j) := by
  refine ⟨(e.1, e.2.1), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- An input region is within the inputs. -/
theorem within_of {ins : List Ent} {e : Ent} (he : e ∈ ins) (hno : e.1.toNat + e.2.1 ≤ 2 ^ 64) {n : Nat}
    (hn : n ≤ e.2.1) : Within (inputsOf ins) e.1 n := fun _ hi ↦ inputs_of he hno (by omega)

/-- **A memory agreeing with `dmC` on an input region holds it.** -/
theorem hold_of {ins : List Ent} (hsub : ∀ e ∈ ins, e ∈ entsC) {d : DataMem}
    (hd : ∀ p, inputsOf ins p → d.get? p = dmC.get? p) {e : Ent} (he : e ∈ ins) :
    HoldsAt d e.1 e.2.2 := fun j hj ↦ by
  have hl := entsC_len e (hsub e he)
  have hno := layOkC.1 (e.1, e.2.1) (List.mem_map.mpr ⟨e, hsub e he, rfl⟩)
  rw [hd _ (inputs_of he hno (by omega))]
  exact hold (hsub e he) j hj

theorem usize_w {d : DataMem} {a : BitVec 64} {n : Nat} {rest : List UInt8} (h : HoldsAt d a (w n ++ rest))
    (hn : n < 2 ^ 64) : UsizeAt d a n ∧ HoldsAt d (off a 8) rest := by
  obtain ⟨h1, h2⟩ := holdsAt_append h
  rw [length_w] at h2
  exact ⟨usizeAt_of h1 hn, h2⟩

/-- A trampoline's words in place, apart from its destination. -/
theorem inv_of {y : ChunksView} (hsub : ∀ e ∈ wordEnts y, e ∈ entsC)
    (hw : ∀ x ∈ y.words, x.2 < 2 ^ 64 ∧ x.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ y.Dst (x.1 + BitVec.ofNat 64 i))
    (hdst : (y.dst, 24 * y.len, z (24 * y.len)) ∈ entsC) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64)
    (hpos : 0 < y.width) (hw0 : NoWrap y.w0 16) (hv : NoWrap y.v 24) : y.Inv dmC :=
  ⟨fun x hx ↦ ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt
      (usizeAt_of (hold (hsub _ (List.mem_map.mpr ⟨x, hx, rfl⟩))) (hw x hx).1), (hw x hx).2⟩,
    mapped_of (hold hdst) _ (by simp), hnw, hpos, hw0, hv⟩

/-- **The constants in place**: `BusEntry`'s, apart from the jobs' regions. -/
theorem rodataIn : RodataIn dmC := by
  have hT := tablesAtE sP rfl productsRodata (by unfold Apart; decide +kernel)
  have hap : ∀ t ∈ productsRodata, ∀ e ∈ entsC, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 ∧
      ((Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ e.1.toNat ∨
        e.1.toNat + e.2.1 ≤ (Kraken.label! t.1).toBitVec.toNat) := by decide +kernel
  intro t ht
  obtain ⟨hb, ⟨-, hnw, -⟩, hal⟩ := hT t ht
  refine ⟨?_, hnw, hal⟩
  unfold dmC
  exact holdsAt_storeAll_keep entsC dmE _ _ hb hnw (hap t ht)

/-- The destination apart from the inputs and the constants. -/
theorem dst_apart {y : ChunksView} {ins : List Ent}
    (h : RegionsApart ((ins.map fun e ↦ (e.1, e.2.1)) ++ tableRegions productsRodata) [(y.dst, 24 * y.len)]) :
    ∀ p, inputsOf ins p ∨ RodataBytes p → ¬ y.Dst p := by
  rintro p hp hd
  refine h p ?_ ⟨_, List.mem_singleton_self _, hd⟩
  rcases hp with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
  · exact ⟨r, List.mem_append_left _ hr, h⟩
  · exact ⟨r, List.mem_append_right _ hr, h⟩

/-! ## `fold_scalar`'s invariant -/

theorem inF_sub : ∀ e ∈ inF, e ∈ entsC := by decide +kernel

theorem inF_no : ∀ e ∈ inF, e.1.toNat + e.2.1 ≤ 2 ^ 64 := by decide +kernel

/-- The window's environment, from its regions' bytes alone. -/
theorem envF {d : DataMem} (hI : ∀ e ∈ inF, HoldsAt d e.1 e.2.2) :
    FoldWindowEnvAt (inputsOf inF) d eF identityF valuesF rF := by
  obtain ⟨he1, he2⟩ := usize_w (hI (eF, 16, w crF.toNat ++ w fF.toNat) (by decide)) (by decide)
  obtain ⟨hf1, hf2⟩ := usize_w (hI (fF, 16, w vvF.toNat ++ w xF.toNat) (by decide)) (by decide)
  have hc := vecAt_of (hI (crF, 24, hdr 1 prF identityF.length) (by decide)) (by decide)
  have hv := vecAt_of (hI (vvF, 24, hdr 8 vpF valuesF.toList.length) (by decide +kernel)) (by decide +kernel)
  obtain ⟨hp1, hp2⟩ := usize_w (hI (prF, 16, w 0 ++ w 1) (by decide)) (by decide)
  have hvp := hI (vpF, 192, es valuesF.toList) (by decide +kernel)
  have hx := hI (xF, 24, rF.toBytes) (by decide)
  have wi : ∀ {e : Ent}, e ∈ inF → ∀ {n : Nat}, n ≤ e.2.1 → Within (inputsOf inF) e.1 n :=
    fun he _ hn ↦ within_of he (inF_no _ he) hn
  refine ⟨crF, fF, vvF, xF, he1, usizeAt_of he2 (by decide), hf1, usizeAt_of hf2 (by decide),
    ⟨prF, hc.1, ⟨by unfold NoWrap; decide, fun i hi ↦ ?_⟩, wi (e := (crF, 24, hdr 1 prF identityF.length)) (by decide +kernel) (by decide),
      wi (e := (prF, 16, w 0 ++ w 1)) (by decide +kernel) (by decide)⟩,
    ⟨vpF, ⟨hv.1, by unfold NoWrap; decide, hvp⟩, wi (e := (vvF, 24, hdr 8 vpF valuesF.toList.length)) (by decide +kernel) (by decide),
      wi (e := (vpF, 192, es valuesF.toList)) (by decide +kernel) (by decide)⟩,
    hx, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold NoWrap; decide, by unfold NoWrap; decide, wi (e := (eF, 16, w crF.toNat ++ w fF.toNat)) (by decide +kernel) (by decide),
    wi (e := (fF, 16, w vvF.toNat ++ w xF.toNat)) (by decide +kernel) (by decide), wi (e := (xF, 24, rF.toBytes)) (by decide +kernel) (by decide)⟩
  obtain rfl : i = 0 := by simp only [identityF, List.length_singleton] at hi; omega
  exact ⟨by rw [show off prF (16 * 0) = prF by decide]; exact hp1,
    by rw [show off prF (16 * 0 + 8) = off prF 8 by decide, show identityF[0].2 = 1 from rfl]
       exact usizeAt_of hp2 (by decide)⟩

/-- **`fold_scalar`'s job's invariant holds** on `dmC`, with every hypothesis of
`FoldScalarJobSpec` (`R = 1`, one full row, `e` the window's environment), on one task. -/
theorem foldScalar_inv :
    fsY.chain = [(fsY.w0, aF.toNat), (aF, bF.toNat), (bF, pF.toNat), (off bF 8, cF.toNat), (cF, 1),
      (pF, eF.toNat)] ∧ NoWrap bF 16 ∧ fsY.width = 4 * 1 ∧ fsY.len = 4 * 1 ∧ fsY.dst.toNat % 8 = 0 ∧
    Sorted identityF ∧ 2 * 1 ≤ valuesF.size / 4 ∧ 24 * valuesF.size < 2 ^ 63 ∧ fsY.tasks = 1 ∧
    (fsY.Inv dmC ∧ RodataIn dmC ∧
      Reads (inputsOf inF) (fun d ↦ FoldWindowEnvAt (inputsOf inF) d eF identityF valuesF rF) dmC ∧
      ∀ p, inputsOf inF p ∨ RodataBytes p → ¬ fsY.Dst p) := by
  refine ⟨rfl, by unfold NoWrap; decide, rfl, rfl, by decide, ⟨by simp [identityF], by simp [identityF]⟩, by decide, by decide,
    by decide, ⟨inv_of (by decide +kernel) (by unfold ChunksView.Dst InRange; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by unfold NoWrap; decide)
      (by unfold NoWrap; decide), rodataIn,
      fun d hd ↦ envF fun e he ↦ hold_of inF_sub hd he, dst_apart (regionsApart_of _ _ (by decide +kernel))⟩⟩

/-! ## `next_level`'s invariant -/

theorem inN_sub : ∀ e ∈ inN, e ∈ entsC := by decide +kernel

/-- **`next_level`'s job's invariant holds** on `dmC`, with every hypothesis of `NextLevelJobSpec`,
on one task. -/
theorem nextLevel_inv :
    nlY.chain = [(nlY.w0, aN.toNat), (aN, hN.toNat), (hN, cpN.toNat), (off hN 8, curN.length)] ∧
    NoWrap hN 16 ∧ (∀ p, inputsOf inN p → ¬ RodataBytes p) ∧ nlY.width = 512 ∧ nlY.dst.toNat % 8 = 0 ∧ 4 * nlY.len ≤ curN.length ∧ 24 * curN.length < 2 ^ 63 ∧
    nlY.tasks = 1 ∧
    (nlY.Inv dmC ∧ RodataIn dmC ∧ Reads (inputsOf inN) (fun d ↦ EsAt d cpN curN) dmC ∧
      ∀ p, inputsOf inN p ∨ RodataBytes p → ¬ nlY.Dst p) := by
  refine ⟨rfl, by unfold NoWrap; decide,
    fun p hp hr ↦ regionsApart_of (tableRegions productsRodata) (inN.map fun (e : Ent) ↦ (e.1, e.2.1))
      (by decide +kernel) p hr (by exact hp), rfl, by decide, by decide,
    by decide, by decide, ⟨inv_of (by decide +kernel) (by unfold ChunksView.Dst InRange; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by unfold NoWrap; decide)
      (by unfold NoWrap; decide), rodataIn,
      fun d hd ↦ ⟨by unfold NoWrap; decide, hold_of inN_sub hd (e := (cpN, 96, es curN)) (by decide)⟩,
      dst_apart (regionsApart_of _ _ (by decide +kernel))⟩⟩

#guard_axioms foldScalar_inv
#guard_axioms nextLevel_inv

end ProverAsm.Witness.ProductsChunks

end
