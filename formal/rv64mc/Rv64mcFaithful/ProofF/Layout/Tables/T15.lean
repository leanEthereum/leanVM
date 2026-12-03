/-
  Rv64mcFaithful.ProofF.Layout.Tables.T15

  **T15 of `tables`** (`GT15`, labels 1166 to 1291): `KECCAK`'s table but for its place in the result. After
  `T15.runA` and `T15.runB` (`T15a.lean`), `runC` (labels 1217 to 1291) loads `keccak_f`'s 25 output lanes and stores
  each with a zero high limb at padding elements 40 to 64, to `CP`: the flushes at `sp + 0x30` and the padding
  `keccakPaddingRust` in its buffer at `s3`.

  ## Main results

  * `T15.getMem_pp_ne'`: a store into a buffer misses its other words
  * `T15.padFold`, `T15.keccakPadding_elem`: `keccakPaddingRust`'s elements, `keccak_f`'s output left symbolic
  * `T15.finC`: `CP` from the run's facts
  * `T15.runC`, `gT15`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T15a
import Rv64mc.Proof.Hash.KeccakHashP.Defs

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)
open LeanVM.Parameters (E)

namespace T15

variable {V : Ent} {L : Link} {need : Nat}

/-- A store into a buffer at `p + d` misses its word at `p + c`, `c ≠ d` (`T32a.getMem_pp_ne`'s statement). -/
theorem getMem_pp_ne' {M : MachineState} {p v : Word} {c d : Nat} (h : c % 2 ^ 64 ≠ d % 2 ^ 64) :
    (M.setMem (p + BitVec.ofNat 64 d) v).getMem (p + BitVec.ofNat 64 c) = M.getMem (p + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := congrArg BitVec.toNat ((BitVec.add_right_inj p).1 he)
    simpa using this)

/-- The padding's fold: after the lanes `< n`, element `k` is lane `k - 40`'s value inside `[40, 40 + n)`, else
zero. -/
theorem padFold (v : Nat → E) (n : Nat) (hn : n ≤ 52) (k : Nat) (h : k < ((List.range n).foldl
    (fun pad lane => pad.set (40 + lane) (v lane)) (List.replicate 92 (0 : E))).length) :
    ((List.range n).foldl (fun pad lane => pad.set (40 + lane) (v lane)) (List.replicate 92 (0 : E)))[k] =
      if 40 ≤ k ∧ k < 40 + n then v (k - 40) else 0 := by
  induction n generalizing k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.getElem_replicate]
    split
    · omega
    · rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_set]
    split
    · split
      · congr 1; omega
      · omega
    · rw [ih (by omega) k (by simp only [foldl_set_length, List.length_replicate] at h ⊢; exact h)]
      split <;> split <;> first | rfl | omega

/-- **Element `k` of `KECCAK`'s padding**, as limbs: lane `k - 40` of `keccak_f` of the zero state on `[40, 65)`, zero
elsewhere. -/
theorem keccakPadding_elem (k : Nat) (h : k < (keccakPaddingRust.map Model.limbs).length) :
    (keccakPaddingRust.map Model.limbs)[k] = if 40 ≤ k ∧ k < 65 then
      ((keccakFRust (List.replicate 25 0#64)).getD (k - 40) 0, 0#64) else (0#64, 0#64) := by
  have e : keccakPaddingRust = (List.range 25).foldl (fun pad lane => pad.set (40 + lane)
      (eNew ((keccakFRust (List.replicate 25 0#64)).getD lane 0))) (List.replicate 92 (0 : E)) := rfl
  simp only [List.getElem_map]
  have hk : k < 92 := by simpa [keccakPadding_length] using h
  rw [List.getElem_of_eq e,
    padFold _ 25 (by decide) k (by simp only [foldl_set_length, List.length_replicate]; exact hk)]
  split
  · rw [Model.eNew, Model.limbs_ofK, BF64.toBitVec_ofBitVec]
  · rw [Model.limbs_zero]; rfl

/-- **`CP` from labels 1217 to 1291**: the 25 output lanes and their zero high limbs stored at padding elements 40 to
64 (`hv`), every other word of the padding kept from the `memset`. -/
theorem finC (hO : Ok V L need) {D : Nat} {bF : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT15) (bF ++ [⟨(r .x19).toNat, alignSize 1472⟩]) r M g lv)
    (hF : FlushesAtH M (sl V.sp 0x30) flushesKeccakRust bF) (z3 : (r .x19).toNat + 1472 ≤ 0x78000000)
    (z4 : ∀ i, i < 184 → M.getMem (r .x19 + BitVec.ofNat 64 (8 * i)) = 0#64)
    (hW : WordsAt M (sl V.sp 0x2c0) (keccakFRust (List.replicate 25 0#64))) {M' : MachineState}
    (hf : FrameW (PW (r .x19) 0x280 0x410) M M')
    (hv : ∀ j, j < 25 → M'.getMem (r .x19 + BitVec.ofNat 64 (0x280 + 16 * j)) =
        M.getMem (V.sp + BitVec.ofNat 64 (0x2c0 + 8 * j)) ∧
      M'.getMem (r .x19 + BitVec.ofNat 64 (0x288 + 16 * j)) = 0#64)
    (hc : M'.code = M.code) {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hA : Alc r') (h19 : r' .x19 = r .x19) :
    V.on CP (D + cT15) r' M' g lv := by
  have hfr := hO.fr
  have a1472 : alignSize 1472 = 1472 := by decide
  have hpw : ∀ a, PW (r .x19) 0x280 0x410 a → (r .x19).toNat + 0x280 ≤ a.toNat ∧
      a.toNat < (r .x19).toNat + 0x410 := fun a ⟨d, h1, h3, he⟩ => by
    subst he; rw [toNat_add_ofNat (by omega)]; omega
  have hlen := Proof.Hash.KeccakHashP.length_keccakFRust (ws := List.replicate 25 0#64) (by simp)
  have hB' := base_storeB hO hB (b := ⟨(r .x19).toNat, alignSize 1472⟩) (by simp)
    (hf.mono fun a ha => by have := hpw a ha; simp only [Hole.Mem, Hole.stop, a1472]; omega) hc h2
  have hnd := hB.heap.2.1.nodup_iff.1 (canon_nodup hB.heap.1.1.2.2.1)
  have hbne : ∀ c ∈ bF, c ≠ ⟨(r .x19).toNat, alignSize 1472⟩ := fun c hc he => by
    subst he
    rw [List.append_assoc] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ hc _ (by simp) rfl
  have hblv : (⟨(r .x19).toNat, alignSize 1472⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  refine ⟨bF, [⟨(r .x19).toNat, alignSize 1472⟩], hB', hA, flushes_keepG hf (fun o ho h => ?_) hF
    fun c hc x h1 h3 h => ?_, ?_⟩
  · have := hpw _ h
    have e : (sl V.sp 0x30 + BitVec.ofNat 64 o).toNat = V.sp.toNat + 0x30 + o := by
      rw [Layout.addN]; have := sl_toNat hO (o := 0x30 + o) (by omega); unfold sl at this; omega
    omega
  · have hd := Layout.live_disj hB.heap.1 (hB.heap.2.1.symm.subset (by simp [hc])) hblv (hbne c hc)
    have := hpw _ h
    simp only [Disj, Hole.stop, a1472] at hd
    omega
  rw [h19]
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [List.length_map, keccakPadding_length, GenF.Layouts.E.byteSize]; omega
  · exact .inr ⟨by simp only [List.length_map, keccakPadding_length, GenF.Layouts.E.byteSize]; omega, _, rfl, rfl,
      by simp only [List.length_map, keccakPadding_length, GenF.Layouts.E.byteSize]⟩
  · simp only [List.length_map, keccakPadding_length] at hk
    rw [keccakPadding_elem]
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, Layout.addN]
    split
    · obtain ⟨v0, v8⟩ := hv (k - 40) (by omega)
      have hw := hW.2 (k - 40) (by omega)
      rw [sl, Layout.addN] at hw
      refine ⟨?_, ?_⟩
      · rw [show 16 * k + 0 = 0x280 + 16 * (k - 40) by omega, v0, show 0x2c0 + 8 * (k - 40) = 704 + 8 * (k - 40) by
          omega, hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [show 16 * k + 8 = 0x288 + 16 * (k - 40) by omega, v8]
    · have kp : ∀ i, (i = 2 * k ∨ i = 2 * k + 1) →
          M'.getMem (r .x19 + BitVec.ofNat 64 (8 * i)) = 0#64 := fun i hi => by
        rw [hf _ fun h => by have := hpw _ h; rw [toNat_add_ofNat (by omega)] at this; omega]
        exact z4 i (by omega)
      exact ⟨by rw [show 16 * k + 0 = 8 * (2 * k) by omega]; exact kp _ (.inl rfl),
        by rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact kp _ (.inr rfl)⟩

set_option maxHeartbeats 320000 in
-- one executor run of 75 instructions, 50 stores into the padding, and the 25 lanes read back
set_option rv_sym.heap true in
/-- **Labels 1217 to 1291**: the output lanes stored into the padding, to `CP`. -/
theorem runC (hO : Ok V L need) (D : Nat) (k : From V (V.on CP (D + cT15)) 2584) : From V (LB V D) 2434 := by
  intro r M g lv hC
  obtain ⟨bF, hB, hA, hF, hZ, hW⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  obtain ⟨z1, z2, z3, z4⟩ := hZ
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  have hX : True → _ := fun _ => And.intro hB (And.intro hF hW)
  clear hB hF hW
  unfold At
  rv_introT hR
  rv_symTH hp stop [2584]
  obtain ⟨hB, hF, hW⟩ := hX trivial
  refine k _ _ g lv (finC hO hB hF z3 z4 hW ?_ ?_ (by simp only [MachineState.code_setMem]) rfl ⟨rfl, rfl⟩ rfl)
  · repeat refine FrameW.setMem ?_ ⟨_, by decide, by decide, rfl⟩
    exact FrameW.refl _ _
  · intro j hj
    interval_cases j <;> exact ⟨by simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, getMem_pp_ne',
      MachineState.getMem_setMem_eq], by simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, getMem_pp_ne',
      MachineState.getMem_setMem_eq]⟩

end T15

theorem gT15 : GT15 := fun _ _ _ hO D hS hk => T15.runA hO hS (T15.runB hO D (T15.runC hO D hk))

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT15
