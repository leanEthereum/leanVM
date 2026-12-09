/-
  LeanVM.Guest.B1.Sig.SphincsHonestK

  `SphK` split into its data and its tokens.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsKeccak

/-!
# `SphK`, data and tokens

`SphKD`: the fields of `SphK` that read no token value (the claim's words, `H_msg`'s cells, the QP
cells, the base cell, the FORS windows and high halves, each FORS tree's root at its window, the
root the top tree's two nodes write), the top nodes over the value `lv` of the state the token
`.t 2` names (`spTop9V`, `spTop10V`); `SphKT`: its token fields, with that state's value. `SphKD`
reads the names `sphKNames` only (`SphKD.congr`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The top nodes over a value -/

/-- The top tree's first node's state over the value `lv` and the sibling `v0` at height `9`. -/
def spTop9V (P : Sphincs.PublicParameter) (h : ℕ) (lv : List UInt8) (v0 : Vector UInt8 18) : KeccakState :=
  kstate (spPrefix P (spTopAddr 9 (h / 2 % 2))) (spOrder (h % 2 == 0) lv v0.toList)

/-- The top tree's root row's state over the value `lv`, at height `10`. -/
def spTop10V (P : Sphincs.PublicParameter) (h : ℕ) (lv : List UInt8) (v0 v1 : Vector UInt8 18) :
    KeccakState :=
  kstate (spPrefix P (spTopAddr 10 0)) (spOrder (h / 2 % 2 == 0) (outputValue (spTop9V P h lv v0)) v1.toList)

theorem spTop9_eq (P : Sphincs.PublicParameter) (h : ℕ) (Sl : KeccakState) (v0 : Vector UInt8 18) :
    spTop9 P h Sl v0 = spTop9V P h (outputValue Sl) v0 := rfl

theorem spTop10_eq (P : Sphincs.PublicParameter) (h : ℕ) (Sl : KeccakState) (v0 v1 : Vector UInt8 18) :
    spTop10 P h Sl v0 v1 = spTop10V P h (outputValue Sl) v0 v1 := rfl

/-! ## Data and tokens -/

/-- **`SphK`'s data**: its fields that read no token value, the top nodes over `lv`. -/
structure SphKD (ρ : SphName → E) (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (secs : ℕ → Vector UInt8 18) (fsib : ℕ → ℕ → Vector UInt8 18) (lv : List UInt8)
    (v0 v1 : Vector UInt8 18) : Prop where
  claim : ρ (.sk 0) = firstOutputCell (freshOut ρ spClaimMsgs spW01Flags) ∧
    ρ (.sk 1) = secondOutputCell false (freshOut ρ spClaimMsgs spW01Flags)
  hmsg : ρ (.d0 0) = firstOutputCell (freshOut ρ (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρ (.d0 1) = secondOutputCell false (freshOut ρ (spHmsgMsgs (.v (.c 7))) spW01Flags) ∧
    ρ .d1 = firstOutputCell (freshOut ρ (spHmsgMsgs (.add (.v (.c 7)) (nc (2 ^ 40)))) spW0Flags)
  qp0 : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0
  c0 : (ρ (.c 0)).limb 0 = 0
  base : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) + 2 ^ 32 * Sphincs.AddressType.forsTree.word +
    idx.val % 2 ^ 8) 0
  fh : ∀ ch < spTrees, ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0
  fwLt : ∀ i < 2 * spTrees, spFw ρ i < spArms
  forsRoot : ∀ ch (hch : ch < spTrees), spRootWindow ρ ch =
    outputValue (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) (secs ch) (fsib ch) spHeight)
  qp2 : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2
  top10 : streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = outputValue (spTop10V P (spTopH ρ) lv v0 v1)

/-- **`SphK`'s tokens**: each FORS tree's, the FORS key's, the state `Sl` the token `.t 2` names, of
value `lv`, the top tree's first node's. -/
structure SphKT (rd : Reader) (ρ : SphName → E) (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (secs : ℕ → Vector UInt8 18) (fsib : ℕ → ℕ → Vector UInt8 18) (Sl : KeccakState) (lv : List UInt8)
    (v0 : Vector UInt8 18) : Prop where
  forsTok : ∀ ch (hch : ch < spTrees), ∀ z < spHeight, rd.TokenOf (ρ (.ftk ch (z + 2)))
    (spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) (secs ch) (fsib ch) z)
  keyTok : ∀ b < 5, rd.TokenOf (ρ (.fk (b + 2))) (spKeyState ρ b)
  tIn : rd.TokenOf (ρ (.t 2)) Sl
  slVal : outputValue Sl = lv
  top9 : rd.TokenOf (ρ (.tt (spTopH ρ) 2)) (spTop9 P (spTopH ρ) Sl v0)

variable {ρ ρ' : SphName → E} {P : Sphincs.PublicParameter} {idx : Sphincs.Index}
  {secs : ℕ → Vector UInt8 18} {fsib : ℕ → ℕ → Vector UInt8 18} {lv : List UInt8} {v0 v1 : Vector UInt8 18}

theorem SphK.of_parts {rd : Reader} {Sl : KeccakState} (hd : SphKD ρ P idx secs fsib lv v0 v1)
    (ht : SphKT rd ρ P idx secs fsib Sl lv v0) : SphK rd ρ P idx secs fsib Sl v0 v1 :=
  ⟨hd.claim, hd.hmsg, hd.qp0, hd.c0, hd.base, hd.fh, hd.fwLt, ht.forsTok, hd.forsRoot, ht.keyTok, hd.qp2, ht.tIn,
    ht.top9, by rw [spTop10_eq, ht.slVal]; exact hd.top10⟩

/-- **`main_loop3`'s `KECCAK`s are exact** from `SphK`'s data and tokens. -/
theorem main_loop3_keccakExactD {rd rdm : Reader} {σ : Val} {es : List Ev} {vs : List V} {Sl : KeccakState}
    (hw : walk σ (fn% «main_loop3»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hd : SphKD (sphMap.rho σ) P idx secs fsib lv v0 v1) (ht : SphKT rd (sphMap.rho σ) P idx secs fsib Sl lv v0) :
    KeccakExactAt coreProgram rd fn_idx% «main_loop3» σ :=
  main_loop3_keccakExact hw hes (.of_parts hd ht)

/-! ## The names the data reads -/

/-- The names `SphKD` reads: the claim's cells and words, `H_msg`'s cells and inputs, the index's
pieces, the top window, the FORS windows and high halves, the roots' stream. -/
def sphKNames : List SphName :=
  (List.range 8).map .c ++ [.sk 0, .sk 1, .d0 0, .d0 1, .d1, .r0, .d1c] ++ (List.range 5).map .hx ++ [.win 3] ++
    (List.range (2 * spTrees)).map .fw ++ (List.range spTrees).map .fh ++ (List.range spRoots).map .root

/-- `freshOut` reads its message terms' words only. -/
theorem freshOut_congr {ms : List (Tm SphName)} {f : KeccakFlags} (h : ∀ t ∈ ms, t.eval ρ' = t.eval ρ) :
    freshOut ρ' ms f = freshOut ρ ms f := by
  unfold freshOut
  rw [List.map_congr_left h]

/-- **`SphKD` reads `sphKNames` only.** -/
theorem SphKD.congr (h : ∀ x ∈ sphKNames, ρ' x = ρ x) (hd : SphKD ρ P idx secs fsib lv v0 v1) :
    SphKD ρ' P idx secs fsib lv v0 v1 := by
  have hc : ∀ i < 8, ρ' (.c i) = ρ (.c i) := fun i hi => h _ (by simp [sphKNames]; omega)
  have hl : ∀ x ∈ [SphName.sk 0, .sk 1, .d0 0, .d0 1, .d1, .r0, .d1c, .win 3], ρ' x = ρ x := by
    intro x hx
    refine h x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp at hx
  have hx : ∀ j < 5, ρ' (.hx j) = ρ (.hx j) := fun j hj => h _ (by simp [sphKNames]; omega)
  have hw : ∀ i < 2 * spTrees, ρ' (.fw i) = ρ (.fw i) := fun i hi => h _ (by simp [sphKNames]; omega)
  have hf : ∀ c < spTrees, ρ' (.fh c) = ρ (.fh c) := fun c hc => h _ (by simp [sphKNames]; omega)
  have hr : ∀ j < spRoots, ρ' (.root j) = ρ (.root j) := fun j hj => h _ (by simp [sphKNames]; omega)
  have efw : ∀ i < 2 * spTrees, spFw ρ' i = spFw ρ i := fun i hi => by unfold spFw; rw [hw i hi]
  have eleaf : ∀ ch < spTrees, spForsLeaf ρ' ch = spForsLeaf ρ ch := fun ch hch => by
    unfold spForsLeaf; rw [efw _ (by omega), efw _ (by omega)]
  have etop : spTopH ρ' = spTopH ρ := by unfold spTopH; rw [hl (.win 3) (by simp)]
  have ec1 : spC2.eval ρ' = spC2.eval ρ := by simp only [spC2, yShl, Tm.eval, hc 1 (by omega)]
  have ecl : freshOut ρ' spClaimMsgs spW01Flags = freshOut ρ spClaimMsgs spW01Flags := by
    refine freshOut_congr fun t ht => ?_
    simp only [spClaimMsgs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
    rcases ht with ⟨i, hi, rfl⟩ | rfl
    · exact hc i hi
    · rfl
  have ehm : ∀ last : Tm SphName, last.eval ρ' = last.eval ρ → ∀ f,
      freshOut ρ' (spHmsgMsgs last) f = freshOut ρ (spHmsgMsgs last) f := by
    intro last hlast f
    refine freshOut_congr fun t ht => ?_
    simp only [spHmsgMsgs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hl .r0 (by simp)
    · exact hl .d1c (by simp)
    · exact hc 3 (by omega)
    · exact hc 4 (by omega)
    · rfl
    · rfl
    · exact hc 5 (by omega)
    · exact hc 6 (by omega)
    · exact hlast
  have e7 : (Tm.v (SphName.c 7)).eval ρ' = (Tm.v (SphName.c 7)).eval ρ := hc 7 (by omega)
  have e7' : (Tm.add (.v (SphName.c 7)) (nc (2 ^ 40))).eval ρ' = (Tm.add (.v (SphName.c 7)) (nc (2 ^ 40))).eval ρ := by
    simp only [Tm.eval, hc 7 (by omega)]
  have ewin : ∀ ch < spTrees, spRootWindow ρ' ch = spRootWindow ρ ch := fun ch hch => by
    have : spRootCell ch + 1 < spRoots := by simp only [spRootCell, spRoots, spTrees] at hch ⊢; omega
    unfold spRootWindow
    rw [hr _ (by omega), hr _ this]
  obtain ⟨hcl, hhm, hq0, hc0, hb, hfh, hfw, hroot, hq2, htop⟩ := hd
  refine ⟨?_, ?_, ?_, by rw [hc 0 (by omega)]; exact hc0, ?_, fun ch hch => ?_, fun i hi => ?_, fun ch hch => ?_, ?_, ?_⟩
  · rw [hl (.sk 0) (by simp), hl (.sk 1) (by simp), ecl]; exact hcl
  · rw [hl (.d0 0) (by simp), hl (.d0 1) (by simp), hl .d1 (by simp), ehm _ e7, ehm _ e7']; exact hhm
  · rw [hc 0 (by omega), hc 1 (by omega)]; exact hq0
  · simp only [spBase, Tm.eval, hx spK0 (by decide)]; exact hb
  · rw [hf ch hch, efw _ (by omega)]; exact hfh ch hch
  · rw [efw i hi]; exact hfw i hi
  · rw [ewin ch hch, eleaf ch hch]; exact hroot ch hch
  · rw [hc 0 (by omega), ec1]; exact hq2
  · rw [hc 3 (by omega), hc 4 (by omega), etop]; exact htop

end
end LeanVM.Guest.B1.Sig
