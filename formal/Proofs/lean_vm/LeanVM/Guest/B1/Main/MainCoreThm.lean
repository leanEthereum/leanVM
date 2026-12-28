/-
  LeanVM.Guest.B1.Main.MainCoreThm

  `main_core`: what holds of `main`'s honest valuation.
-/

module

public import LeanVM.Guest.B1.Main.MainCore
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.B1.Main.MainLocChk
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.B1.Da.VerifyDefs
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import LeanVM.Guest.B1.Fs.Templates
import Mathlib.Tactic.Ring

/-!
# `main`'s honest valuation holds

The evaluated block's equations (`Fwd.ev_spec`) give the oracle's values and the products, sums
and constants the proof reads; the atoms hold block by block (`atoms_holds_stores`): the range
checks and the counts' `assert_gpow` on the memory defined below the counts (`rc_side`), the reads
of the last running count, the
published DA digest and the header, the equality checks on the honest words, `top_limb(z)`'s
`assert_in_k` and the direct DA check's `KECCAK` on words with zero top limbs and its zero slots; then the stores: the first running count, the own DA digest (the checked
claim's, which its `KECCAK` computes, or zeros) and the leaf's deferred claim.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Da (pairHashVOk pairHashV_sound)

@[expose] public section

/-- The index of the value an atom defines, for the atoms that define one; `0` for the others. -/
def defIdx : Atom → ℕ
  | .const d _ => d.idx
  | .add d _ _ => d.idx
  | .mul d _ _ => d.idx
  | .copy d _ => d.idx
  | .load d _ _ => d.idx
  | _ => 0

/-- The first atom of `l` defining the value of index `k`, on the recursors, which the elaborator
and the kernel reduce in a step an atom. -/
noncomputable def defAt (l : List Atom) (k : ℕ) : Option Atom :=
  List.rec (motive := fun _ ↦ Option Atom) none
    (fun a _ r ↦ Bool.rec r (some a) (Nat.beq (defIdx a) k)) l

theorem mem_of_defAt : ∀ {l : List Atom} {k : ℕ} {a : Atom}, defAt l k = some a → a ∈ l
  | [], _, _, h => nomatch h
  | b :: l, k, a, h => by
    change Bool.rec (motive := fun _ ↦ Option Atom) (defAt l k) (some b) (Nat.beq (defIdx b) k)
      = some a at h
    cases hk : Nat.beq (defIdx b) k
    · rw [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_defAt h)
    · rw [hk] at h
      have h' : some b = some a := h
      cases h'
      exact List.mem_cons_self

/-- **A `KECCAK` without `val` reading words with zero top limbs, its slots zero, has an input.** Stated on
`keccakInput`, not on the atom's `Side`: elaborating a term against `Side` of a `KECCAK` makes `whnf`
evaluate `keccakInput`. -/
theorem keccak_isSome {σ : Val} {ins : List V} {f : KeccakFlags} (hl : ins.length = 17) (hv : f.val = false)
    (ht : ∀ v ∈ ins, (σ v).limb 2 = 0) (hz : ∀ v ∈ ins.drop 13, σ v = 0) :
    (keccakInput f (cellsOf (ins.map σ))).isSome = true := by
  have htz : TopsZero (cellsOf (ins.map σ)) := fun c => by
    have hc : c.val < ins.length := by rw [hl]; exact c.isLt
    show ((ins.map σ).getD c.val 0).limb 2 = 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some,
      Option.getD_some]
    exact ht _ (List.getElem_mem hc)
  have hsl : ∀ k : Fin 4, cellsOf (ins.map σ) (Fin.natAdd 13 k) = 0 := fun k => by
    have hk : 13 + k.val < ins.length := by rw [hl]; omega
    have hm : ins[13 + k.val] ∈ ins.drop 13 := by
      have h := List.getElem_mem (show k.val < (ins.drop 13).length by simp only [List.length_drop, hl]; omega)
      rwa [List.getElem_drop] at h
    show (ins.map σ).getD (13 + k.val) 0 = 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some]
    exact hz _ hm
  exact Option.isSome_iff_exists.mpr ⟨_, (keccakInput_noVal hv (cellsOf (ins.map σ)) _).mpr ⟨htz, hsl, rfl⟩⟩

/-- `mTouches`, listed. -/
theorem mTouches_eq : mTouches = [((val% «main» "s13#0"), 0), ((val% «main» "s14#0"), 1), ((val% «main» "s15#0"), 2),
    ((val% «main» "s16#0"), 3), ((val% «main» "s17#0"), 4), ((val% «main» "s18#0"), 5), ((val% «main» "s19#0"), 6),
    ((val% «main» "s20#0"), 7), ((val% «main» "s28#0"), (val% «main» "n_total_g"))] := by
  decide

set_option maxRecDepth 20000 in
/-- **`main`'s honest valuation holds** on a memory defined below `M` words, at least `33`, holding
`main`'s words, its counts below `M`. -/
theorem main_core {rd : Reader} {m : MainIn} {M : ℕ}
    (hl : Sig.MemOK rd M) (hM : 33 ≤ M) (hb : MainBounds M m)
    (hm : MainMem rd m) : MVals rd (mσ rd m) m := by
  have hok := mainc_ok
  unfold mainCOk at hok
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨c', hchk⟩, hside⟩ := hok
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = mσ rd m := ⟨_, rfl⟩
  rw [← hσ]
  have hidx : ∀ v, σ v = σ (.n v.idx) := fun v => by rw [hσ]; rfl
  obtain ⟨-, -, hgs⟩ := ev_spec rd (mOrc m) mFlatE [] hchk
  have hG : ∀ s ∈ mFlatE, GoodS rd mStores (mOrc m) σ s := fun s hs => by rw [hσ]; exact hgs s hs
  have hgA : ∀ a ∈ atomsIn mFlat, Good rd mStores (mOrc m) σ a := fun a ha =>
    hG _ (Digest.atom_mem_of_atomsIn ha)
  -- the located values
  have hD : ∀ a ∈ mDefAtoms, Good rd mStores (mOrc m) σ a := by
    intro a ha
    obtain ⟨b, hb', he⟩ := List.any_eq_true.mp (List.all_eq_true.mp mDefAtoms_ok a ha)
    rw [atomEqb_sound he]
    exact hG _ (Digest.atom_mem_of_atomsIn hb')
  have horc : ∀ j ∈ mOrcIdx, σ (.n j) = mOrc m j := by
    intro j hj
    obtain ⟨s, hs, hv⟩ := mOrcIdx_defs j hj
    obtain ⟨s', hs', he⟩ := List.any_eq_true.mp (List.all_eq_true.mp mOrcStmts_ok s hs)
    rw [← stmtEqb_sound he] at hv
    exact goodS_defs (hG s' hs') _ hv
  have hO : ∀ {j : ℕ}, j ∈ mOrcIdx → σ (.n j) = mOrc m j := fun hj => horc _ hj
  -- an atom of `mDefAtoms`, found by the value it defines
  have mD : ∀ {a : Atom}, defAt mDefAtoms (defIdx a) = some a → a ∈ mDefAtoms := mem_of_defAt
  have gM : ∀ (d x y : ℕ), x < d → y < d → Atom.mul (.n d) (.n x) (.n y) ∈ mDefAtoms →
      σ (.n d) = σ (.n x) * σ (.n y) := fun d x y hx hy h => good_mul' hx hy (hD _ h)
  have gA : ∀ (d x y : ℕ), Atom.add (.n d) (.n x) (.n y) ∈ mDefAtoms →
      σ (.n d) = σ (.n x) + σ (.n y) := fun d x y h => hD _ h
  have gC : ∀ (d : ℕ) (c : E), Atom.const (.n d) c ∈ mDefAtoms → σ (.n d) = c :=
    fun d c h => hD _ h
  have one : ∀ d, Atom.const (.n d) (word 1 0) ∈ mDefAtoms → σ (.n d) = 1 := fun d h => by
    rw [gC d _ h, word_one]
  have two : ∀ d, Atom.const (.n d) (word 2 0) ∈ mDefAtoms → σ (.n d) = gen := fun d h => by
    rw [gC d _ h, word_gen]
  have gd : ∀ d x y e, Atom.const (.n x) (word 1 0) ∈ mDefAtoms →
      Atom.add (.n d) (.n x) (.n y) ∈ mDefAtoms → σ (.n y) = gen ^ e → σ (.n d) = 1 + gen ^ e :=
    fun d x y e hx hd hy => by rw [gA d x y hd, one x hx, hy]
  -- the counts
  have v0 : σ (.n (val% «main» "meta[0]")) = gen ^ m.nlx := by rw [hO (by decide)]; rfl
  have v1 : σ (.n (val% «main» "meta[1]")) = gen ^ m.nxd := by rw [hO (by decide)]; rfl
  have v2 : σ (.n (val% «main» "meta[2]")) = gen ^ m.nrx := by rw [hO (by decide)]; rfl
  have v3 : σ (.n (val% «main» "meta[3]")) = gen ^ m.nls := by rw [hO (by decide)]; rfl
  have v4 : σ (.n (val% «main» "meta[4]")) = gen ^ m.nsd := by rw [hO (by decide)]; rfl
  have v5 : σ (.n (val% «main» "meta[5]")) = gen ^ m.nrs := by rw [hO (by decide)]; rfl
  have v6 : σ (.n (val% «main» "meta[6]")) = gen ^ m.npc := by rw [hO (by decide)]; rfl
  have v7 : σ (.n (val% «main» "meta[7]")) = gen ^ m.npd := by rw [hO (by decide)]; rfl
  have v8 : σ (.n (val% «main» "meta[8]")) = gen ^ m.nrp := by rw [hO (by decide)]; rfl
  have vM : σ (.n (val% «main» "n_merge")) = gen ^ m.nm := by rw [hO (by decide)]; rfl
  have v9 : σ (.n (val% «main» "n_children")) = gen ^ m.nc := by rw [hO (by decide)]; rfl
  have v10 : σ (.n (val% «main» "n_direct_da")) = gen ^ m.nd := by rw [hO (by decide)]; rfl
  have v40 : σ (.n (val% «main» "lx_slots_g")) = gen ^ (m.nlx + m.nxd) := by
    rw [gM (val% «main» "lx_slots_g") (val% «main» "meta[0]") (val% «main» "meta[1]") (by norm_num) (by norm_num) (mD rfl), v0, v1, pow_add]
  have v41 : σ (.n (val% «main» "lean_sphincs_slots_g")) = gen ^ (m.nls + m.nsd) := by
    rw [gM (val% «main» "lean_sphincs_slots_g") (val% «main» "meta[3]") (val% «main» "meta[4]") (by norm_num) (by norm_num) (mD rfl), v3, v4, pow_add]
  have vP : σ (.n (val% «main» "pc_slots_g")) = gen ^ (m.npc + m.npd) := by
    rw [gM (val% «main» "pc_slots_g") (val% «main» "meta[6]") (val% «main» "meta[7]") (by norm_num) (by norm_num) (mD rfl), v6, v7, pow_add]
  have v42 : σ (.n (val% «main» "n_total_g")) = gen ^ m.total := by
    rw [gM (val% «main» "n_total_g") (val% «main» "n_total_g~0") (val% «main» "pc_slots_g") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "n_total_g~0") (val% «main» "lx_slots_g") (val% «main» "lean_sphincs_slots_g") (by norm_num) (by norm_num) (mD rfl),
      v40, v41, vP, ← pow_add, ← pow_add]; rfl
  have v51 : σ (.n (val% «main» "lx_table_size")) = gen ^ (slotCells * (m.nlx + m.nxd)) := by
    rw [gM (val% «main» "lx_table_size") (val% «main» "lx_table_size~1") (val% «main» "lx_table_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "lx_table_size~1") (val% «main» "lx_table_size~0") (val% «main» "lx_slots_g") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "lx_table_size~0") (val% «main» "lx_slots_g") (val% «main» "lx_slots_g") (by norm_num) (by norm_num) (mD rfl), v40,
      ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (HPow.hPow gen) (by simp only [slotCells]; ring)
  have v54 : σ (.n (val% «main» "lean_sphincs_table_size")) = gen ^ (slotCells * (m.nls + m.nsd)) := by
    rw [gM (val% «main» "lean_sphincs_table_size") (val% «main» "lean_sphincs_table_size~1") (val% «main» "lean_sphincs_table_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "lean_sphincs_table_size~1") (val% «main» "lean_sphincs_table_size~0") (val% «main» "lean_sphincs_slots_g") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "lean_sphincs_table_size~0") (val% «main» "lean_sphincs_slots_g") (val% «main» "lean_sphincs_slots_g") (by norm_num) (by norm_num) (mD rfl), v41,
      ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (HPow.hPow gen) (by simp only [slotCells]; ring)
  have vPs : σ (.n (val% «main» "pc_table_size")) = gen ^ (slotCells * (m.npc + m.npd)) := by
    rw [gM (val% «main» "pc_table_size") (val% «main» "pc_table_size~1") (val% «main» "pc_table_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "pc_table_size~1") (val% «main» "pc_table_size~0") (val% «main» "pc_slots_g") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "pc_table_size~0") (val% «main» "pc_slots_g") (val% «main» "pc_slots_g") (by norm_num) (by norm_num) (mD rfl), vP,
      ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (HPow.hPow gen) (by simp only [slotCells]; ring)
  have g6 : ∀ d, Atom.const (.n d) (word 64 0) ∈ mDefAtoms → σ (.n d) = gen ^ slotCells := fun d h => by
    rw [gC d _ h]; exact word_two_pow (a := 6) (by decide)
  have mk1 : ∀ d, Atom.const (.n d) (word 1 0 1) ∈ mDefAtoms → σ (.n d) = markE := fun d h => gC d _ h
  have vdiv : ∀ d x y, ¬(x < d ∧ y < d) → Atom.mul (.n d) (.n x) (.n y) ∈ atomsIn mFlat →
      σ (.n x) = σ (.n d) * (σ (.n y))⁻¹ := fun d x y h ha => by
    have := hgA _ ha
    simp only [Good] at this
    rwa [ite_neg' h] at this
  have vLx : σ (.n (val% «main» "lx_last_g")) = lastG (m.nlx + m.nxd) := by
    rw [vdiv _ _ _ (by decide) mLast_mem.1, v51, g6 (val% «main» "lx_last_g~0") (mD rfl)]; rfl
  have vLs : σ (.n (val% «main» "lean_sphincs_last_g")) = lastG (m.nls + m.nsd) := by
    rw [vdiv _ _ _ (by decide) mLast_mem.2.1, v54, g6 (val% «main» "lean_sphincs_last_g~0") (mD rfl)]; rfl
  have vLp : σ (.n (val% «main» "pc_last_g")) = lastG (m.npc + m.npd) := by
    rw [vdiv _ _ _ (by decide) mLast_mem.2.2, vPs, g6 (val% «main» "pc_last_g~0") (mD rfl)]; rfl
  have vMk : σ (.n (val% «main» "sp_marks")) = markE * gen ^ m.nrx := by
    rw [gM (val% «main» "sp_marks") (val% «main» "sp_marks~0") (val% «main» "meta[2]") (by norm_num) (by norm_num) (mD rfl),
      mk1 (val% «main» "sp_marks~0") (mD rfl), v2]
  have vPm : σ (.n (val% «main» "pc_marks")) = markE * gen ^ (m.nrx + m.nrs) := by
    rw [gM (val% «main» "pc_marks") (val% «main» "sp_marks") (val% «main» "meta[5]") (by norm_num) (by norm_num) (mD rfl), vMk, v5, mul_assoc, ← pow_add]
  have vDa : σ (.n (val% «main» "da_digests")) = m.aDa := by rw [hO (by decide)]; simp [mOrc]
  have v409 : σ (.n (val% «main» "written")) = m.a409 := by rw [hO (by decide)]; simp [mOrc]
  have vpick : σ (.n (val% «main» "da_pick")) = gen ^ m.pick := by rw [hO (by decide)]; simp [mOrc]
  have v384 : σ (.n (val% «main» "da_digests_size")) = gen ^ (2 * (m.nc + 1)) := by
    rw [gM (val% «main» "da_digests_size") (val% «main» "da_digests_size~1") (val% «main» "da_digests_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "da_digests_size~1") (val% «main» "n_children") (val% «main» "da_digests_size~0") (by norm_num) (by norm_num) (mD rfl), v9,
      two (val% «main» "da_digests_size~0") (mD rfl), ← pow_succ, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have v387 : σ (.n (val% «main» "own_da")) = m.aDa * gen ^ (2 * m.nc) := by
    rw [gM (val% «main» "own_da") (val% «main» "da_digests") (val% «main» "own_da~0") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "own_da~0") (val% «main» "n_children") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl), vDa, v9, ← pow_add, two_mul]
  have v389 : σ (.n (val% «main» "s63#1")) = gen ^ m.nd + gen := by
    rw [gA (val% «main» "s63#1") (val% «main» "n_direct_da") (val% «main» "s63#0") (mD rfl), v10, two (val% «main» "s63#0") (mD rfl)]
  have v415 : σ (.n (val% «main» "child_pi_size")) = gen ^ (2 * m.nc) := by
    rw [gM (val% «main» "child_pi_size") (val% «main» "n_children") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl), v9, ← pow_add, two_mul]
  have v421 : σ (.n (val% «main» "child_fresh_size")) = gen ^ (24 * m.nc) := by
    rw [gM (val% «main» "child_fresh_size") (val% «main» "child_fresh_size~3") (val% «main» "child_fresh_size~3") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_fresh_size~3") (val% «main» "child_fresh_size~2") (val% «main» "child_fresh_size~2") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_fresh_size~2") (val% «main» "child_fresh_size~1") (val% «main» "child_fresh_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_fresh_size~1") (val% «main» "child_fresh_size~0") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_fresh_size~0") (val% «main» "n_children") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl), v9, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have v427 : σ (.n (val% «main» "child_carried_size")) = gen ^ (24 * m.nc) := by
    rw [gM (val% «main» "child_carried_size") (val% «main» "child_carried_size~3") (val% «main» "child_carried_size~3") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_carried_size~3") (val% «main» "child_carried_size~2") (val% «main» "child_carried_size~2") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_carried_size~2") (val% «main» "child_carried_size~1") (val% «main» "child_carried_size~1") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_carried_size~1") (val% «main» "child_carried_size~0") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "child_carried_size~0") (val% «main» "n_children") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl), v9, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have v430 : σ (.n (val% «main» "written~1")) = gen ^ (m.nc + 1) := by
    rw [gM (val% «main» "written~1") (val% «main» "n_children") (val% «main» "written~0") (by norm_num) (by norm_num) (mD rfl), v9,
      two (val% «main» "written~0") (mD rfl), pow_succ]
  have v432 : σ (.n (val% «main» "s68#0")) = markE * gen ^ (m.nrx + m.nrs + m.nrp) := by
    rw [gM (val% «main» "s68#0") (val% «main» "pc_marks") (val% «main» "meta[8]") (by norm_num) (by norm_num) (mD rfl), vPm, v8, mul_assoc, ← pow_add]
  have vW0 : σ (.n (val% «main» "written0")) = markE * gen ^ (m.nrx + m.nrs + m.nrp + m.nm) := by
    rw [gM (val% «main» "written0") (val% «main» "s68#0") (val% «main» "n_merge") (by norm_num) (by norm_num) (mD rfl), v432, vM,
      mul_assoc, ← pow_add]
  have vMm : σ (.n (val% «main» "merge_marks")) = markE * gen ^ (m.nrx + m.nrs + m.nrp) := by
    rw [gM (val% «main» "merge_marks") (val% «main» "pc_marks") (val% «main» "meta[8]") (by norm_num) (by norm_num) (mD rfl), vPm, v8,
      mul_assoc, ← pow_add]
  have hmk : markE ≠ 0 := by decide
  have vCm : σ (.n (val% «main» "child_marks_g")) = gen ^ (m.nrx + m.nrs + m.nrp + m.nm) := by
    rw [vdiv _ _ _ (by decide) mChildMarks_mem,
      gM (val% «main» "child_marks_g~0") (val% «main» "merge_marks") (val% «main» "n_merge") (by norm_num) (by norm_num) (mD rfl),
      vMm, vM, mk1 (val% «main» "child_marks_g~1") (mD rfl),
      mul_right_comm (markE * gen ^ (m.nrx + m.nrs + m.nrp)) (gen ^ m.nm) markE⁻¹,
      mul_right_comm markE (gen ^ (m.nrx + m.nrs + m.nrp)) markE⁻¹, mul_inv_cancel₀ hmk, one_mul, ← pow_add]
  have vTot : σ (.n (val% «main» "s70#3")) = markE * gen ^ m.total := by
    rw [gM (val% «main» "s70#3") (val% «main» "s70#2") (val% «main» "n_total_g") (by norm_num) (by norm_num) (mD rfl),
      mk1 (val% «main» "s70#2") (mD rfl), v42]
  have v436 : σ (.n (val% «main» "s70#0")) = m.a409 * gen ^ m.nc := by
    rw [gM (val% «main» "s70#0") (val% «main» "written") (val% «main» "n_children") (by norm_num) (by norm_num) (mD rfl), v409, v9]
  have v445 : σ (.n (val% «main» "s74#3")) = (gen ^ m.pick + gen ^ m.nc) * (gen ^ m.nd + 1) := by
    rw [gM (val% «main» "s74#3") (val% «main» "s74#0") (val% «main» "s74#2") (by norm_num) (by norm_num) (mD rfl),
      gA (val% «main» "s74#0") (val% «main» "da_pick") (val% «main» "n_children") (mD rfl), gA (val% «main» "s74#2") (val% «main» "n_direct_da") (val% «main» "s74#1") (mD rfl), vpick, v9, v10,
      one (val% «main» "s74#1") (mD rfl)]
  have v448 : σ (.n (val% «main» "da")) = m.aDa * gen ^ (2 * m.pick) := by
    rw [gM (val% «main» "da") (val% «main» "da_digests") (val% «main» "da~0") (by norm_num) (by norm_num) (mD rfl),
      gM (val% «main» "da~0") (val% «main» "da_pick") (val% «main» "da_pick") (by norm_num) (by norm_num) (mD rfl), vDa, vpick, ← pow_add,
      two_mul]
  have v451 : σ (.n (val% «main» "s77#1")) = gen ^ m.nc + 1 := by
    rw [gA (val% «main» "s77#1") (val% «main» "n_children") (val% «main» "s77#0") (mD rfl), v9, one (val% «main» "s77#0") (mD rfl)]
  have v480 : σ (.n (val% «main» "s80#0")) = 1 := one (val% «main» "s80#0") (mD rfl)
  have v484 : σ (.n (val% «main» "s81#0")) = gen := two (val% «main» "s81#0") (mD rfl)
  -- the reads
  have rdL : ∀ d p o v, Atom.load (.n d) (.n p) o ∈ mDefAtoms →
      Atom.load (.n d) (.n p) o ∉ mStoresL → LoadHolds rd (σ (.n p)) o v → σ (.n d) = v := by
    intro d p o v h hn hv
    rcases (hD _ h : Good rd mStores (mOrc m) σ (.load _ _ _)) with h | h
    · exact absurd (by rw [mStores_eq] at h; exact h) hn
    · rw [h, Digest.rdAt_of_load hv]
  have r437 : σ (.n (val% «main» "s70#1")) = markE * gen ^ m.total :=
    rdL (val% «main» "s70#1") (val% «main» "s70#0") 0 _ (mD rfl) (by simp [mStoresL]) (by rw [v436]; exact hm.wN)
  have r476 : σ (.n (val% «main» "own_0~2")) = (digestHalves m.dap).1 :=
    rdL (val% «main» "own_0~2") (val% «main» "da") 0 _ (mD rfl) (by simp [mStoresL]) (by
      rw [v448]; exact hm.dap 0 (by simp [digestCells]))
  have r477 : σ (.n (val% «main» "own_0~3")) = (digestHalves m.dap).2 :=
    rdL (val% «main» "own_0~3") (val% «main» "da") 1 _ (mD rfl) (by simp [mStoresL]) (by
      rw [v448]; exact hm.dap 1 (by simp [digestCells]))
  have r481 : σ (.n (val% «main» "s80#1")) = (digestHalves m.sdg).1 :=
    rdL (val% «main» "s80#1") (val% «main» "s80#0") 0 _ (mD rfl) (by simp [mStoresL]) (by rw [v480]; exact hm.h0)
  have r485 : σ (.n (val% «main» "s81#1")) = (digestHalves m.sdg).2 :=
    rdL (val% «main» "s81#1") (val% «main» "s81#0") 0 _ (mD rfl) (by simp [mStoresL]) (by rw [v484]; exact hm.h1)
  -- `top_limb(z)`, `z`'s low limbs and the direct DA check's words
  have inDa : ∀ {a : Atom}, a ∈ atomsIn mDa → a ∈ atomsIn mFlat := fun ha => Digest.mem_atomsIn (by
    have h := Digest.atom_mem_of_atomsIn ha; clear * - h; simp only [mFlat, List.mem_append]; tauto)
  have hDa0 := da_ok
  simp only [daOk, Bool.and_eq_true, decide_eq_true_eq] at hDa0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hc1⟩, hm1⟩, htl⟩, -⟩, hc2⟩, hm2⟩, ha⟩, -⟩ := hDa0
  have v80 : σ (.n (val% «main» "root_0")) = m.daR.getD 0 0 := by rw [hO (by decide)]; simp [mOrc]
  have v81 : σ (.n (val% «main» "root_1")) = m.daR.getD 1 0 := by rw [hO (by decide)]; simp [mOrc]
  have vz : σ (.n (val% «main» "z")) = m.daR.getD 2 0 := by rw [hO (by decide)]; simp [mOrc]
  have c83 : σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) = word 0 1 := hgA _ (inDa hc1)
  have m84 : σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1")) =
      σ (.n (val% «main» "z")) * σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#0")) :=
    good_mul' (by norm_num) (by norm_num) (hgA _ (inDa hm1))
  have vtop : σ (.n (val% «main» "top[0]")) = ofK ((m.daR.getD 2 0).limb 2) := by
    have h : σ (.n (val% «main» "top[0]")) = limbAt (σ (.n (val% «main» "s63.t.s1.i0:top_limb.s1#1"))) 0 :=
      (hgA _ (inDa htl) : Good rd mStores (mOrc m) σ mTop) 0 (by decide)
    rw [h, m84, c83, vz]
    exact congrArg ofK (mul_y_limb0 _)
  have c86 : σ (.n (val% «main» "z_low~0")) = word 0 0 1 := hgA _ (inDa hc2)
  have m87 : σ (.n (val% «main» "z_low~1")) = σ (.n (val% «main» "z_low~0")) * σ (.n (val% «main» "top[0]")) :=
    good_mul' (by norm_num) (by norm_num) (hgA _ (inDa hm2))
  have vlow : σ (.n (val% «main» "z_low")) =
      E.ofLimbs ((m.daR.getD 2 0).limb 0) ((m.daR.getD 2 0).limb 1) 0 := by
    rw [(hgA _ (inDa ha) : σ _ = σ _ + σ _), m87, c86, vtop, vz, word_y_sq, top_pin_eq]
  have z90 : σ (.n (val% «main» "s63.t.s3#1[1]")) = 0 := by rw [gC _ _ (mD rfl), word_zero]
  have z91 : σ (.n (val% «main» "s63.t.s3#1[2]")) = 0 := by rw [gC _ _ (mD rfl), word_zero]
  have hslots : ∀ v ∈ mDaIns.drop 13, σ v = 0 := by
    intro v hv
    simp only [mDaIns, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have htops : ∀ v ∈ mDaIns, (σ v).limb 2 = 0 := by
    have t89 : (σ (.n (val% «main» "s63.t.s3#1"))).limb 2 = 0 := by rw [gC _ _ (mD rfl)]; rfl
    have t92 : (σ (.n (val% «main» "s63.t.s3#1[3]"))).limb 2 = 0 := by rw [gC _ _ (mD rfl)]; rfl
    have t93 : (σ (.n (val% «main» "s63.t.s3#1[4]"))).limb 2 = 0 := by rw [gC _ _ (mD rfl)]; rfl
    have t94 : (σ (.n (val% «main» "s63.t.s3#2"))).limb 2 = 0 := by rw [gC _ _ (mD rfl)]; rfl
    have t90 : (σ (.n (val% «main» "s63.t.s3#1[1]"))).limb 2 = 0 := by rw [z90]; rfl
    have t91 : (σ (.n (val% «main» "s63.t.s3#1[2]"))).limb 2 = 0 := by rw [z91]; rfl
    simp only [mDaIns, List.forall_mem_cons]
    exact ⟨by rw [v80]; exact hb.daTop.1, by rw [v81]; exact hb.daTop.2, by rw [vlow]; rfl,
      by rw [vtop]; exact (ofK_isInK _).2, t89, t90, t91, t92, t94, t90, t91, t92, t93, t90, t91, t90, t91,
      by simp⟩
  -- the side conditions
  have hS : ∀ a ∈ atomsIn mFlat, a ∉ mStores → needsSide a = true →
      a.Holds rd σ ∨ Side rd mStores σ a := by
    intro a ha hnS hns
    right
    have hok := hside a ha
    rw [hns] at hok
    simp only [Bool.true_eq_false, false_or] at hok
    have hg := hgA a ha
    cases a with
    | rangeCheck x y t1 t2 k =>
      simp only [mSideOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hp, hx⟩, hk⟩, hlt⟩ := hok
      rw [hx, hk] at hg ⊢
      rw [hk] at hlt
      simp only [rcPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hg ⊢ <;>
        rw [h2] at hlt
      · exact rc_side hl v8 (by rw [gC (val% «main» "s21#0") (word 2 0) (mD rfl), word_g1]) hb.rp
          (by omega) hlt hg
      · exact rc_side hl vM (by rw [gC (val% «main» "n_merge_bound") (word 2 0) (mD rfl), word_g1]) hb.rm
          (by omega) hlt hg
      · exact rc_side hl v9 (by rw [gC (val% «main» "s22#0") (word 4294967296 0) (mD rfl), word_g32]) hb.nc
          (by omega) hlt hg
      · exact rc_side hl v10 (by rw [gC (val% «main» "s23#0") (word 2 0) (mD rfl), word_g1]) hb.nd
          (by omega) hlt hg
      · exact rc_side hl vpick v9 hb.pick (by have := hb.nc; omega) hlt hg
    | load d p o =>
      simp only [mSideOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hd, hp⟩, hl'⟩ := hok
      simp only [mLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hl'
      rw [hd, hp] at hnS ⊢
      simp only [Side]
      simp only [hnS, ↓reduceIte]
      rcases hl' with ((⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩) |
          hs) | hs
      · rw [e2, v436]; exact ⟨hm.wN.1, by rw [hm.wN.2]; rfl⟩
      · rw [e2, v448]
        have h := hm.dap 0 (by simp [digestCells])
        exact ⟨h.1, by rw [h.2]; rfl⟩
      · rw [e2, v448]
        have h := hm.dap 1 (by simp [digestCells])
        exact ⟨h.1, by rw [h.2]; rfl⟩
      · rw [e2, v480]; exact ⟨hm.h0.1, by rw [hm.h0.2]; rfl⟩
      · rw [e2, v484]; exact ⟨hm.h1.1, by rw [hm.h1.2]; rfl⟩
      all_goals exfalso; apply hnS; rw [mStores_eq]
      · rcases hs with ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ <;>
          rw [e1, e2] <;> simp [mStoresL]
      · obtain ⟨e1, ⟨e3, e2⟩ | ⟨rfl, e2⟩⟩ := hs
        · rw [e1, e2]
          simp only [mStoresL, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inr ⟨o, e3, rfl⟩)
        · rw [e1, e2]; simp [mStoresL]
    | mul d x y =>
      simp only [mSideOk, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hok
      simp only [Side]
      split_ifs
      rcases hok with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · rw [g6 (val% «main» "lx_last_g~0") (mD rfl)]; exact pow_ne_zero _ gen_ne_zero
      · rw [g6 (val% «main» "lean_sphincs_last_g~0") (mD rfl)]; exact pow_ne_zero _ gen_ne_zero
      · rw [g6 (val% «main» "pc_last_g~0") (mD rfl)]; exact pow_ne_zero _ gen_ne_zero
      · rw [mk1 (val% «main» "child_marks_g~1") (mD rfl)]; exact hmk
    | touch t p =>
      simp only [mSideOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨-, hp⟩, hl'⟩ := hok
      rw [mTouches_eq] at hl'
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl'
      rw [hp]
      simp only [Side]
      rcases hl' with ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, e2⟩ |
        ⟨-, e2⟩
      · rw [e2, v0]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.lx⟩
      · rw [e2, v1]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.xd⟩
      · rw [e2, v2]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.rx⟩
      · rw [e2, v3]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.ls⟩
      · rw [e2, v4]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.sd⟩
      · rw [e2, v5]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.rs⟩
      · rw [e2, v6]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.pc⟩
      · rw [e2, v7]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.pd⟩
      · rw [e2, v42]; exact ⟨gen_pow_isInK _, by rw [gpow_mul_zero]; exact hl _ hb.total⟩
    | assertEq x y =>
      simp only [mSideOk, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hok
      simp only [Side]
      rw [e_add_eq_zero_iff]
      rcases hok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [r437, vTot]
      · rw [v445, gC (val% «main» "s74#4") (word 0 0) (mD rfl), word_zero]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb.nd with h | h
        · rw [h, pow_zero, show (1 : E) + 1 = 0 from e_add_eq_zero_iff.mpr rfl, mul_zero]
        · rw [hb.pickD h, show gen ^ m.nc + gen ^ m.nc = 0 from e_add_eq_zero_iff.mpr rfl,
            zero_mul]
      · rw [r481, hO (by decide)]; simp [mOrc]
      · rw [r485, hO (by decide)]; simp [mOrc]
    | assertInK x y =>
      simp only [mSideOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      simp only [Side]
      rw [vtop]
      exact ⟨ofK_isInK _, ofK_isInK _⟩
    | keccak ins outs f =>
      simp only [mSideOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok
      have hi : ins = mDaIns := hok.1.1.1
      have hin := keccak_isSome (σ := σ) (by rw [hi]; rfl) hok.1.1.2 (fun v h => htops v (hi ▸ h))
        (fun v h => hslots v (hi ▸ h))
      show KecSide rd σ ins outs f
      unfold KecSide
      rw [ite_eq_left ⟨hin, hok.1.2⟩]
      exact hok.2
    | _ => simp [mSideOk] at hok
  -- the stores' words
  have hleafc : ∀ k < 23, σ (.n ((val% «main» "s77.t.s1.u0.s0#0") + k)) = 0 := by
    intro k hk
    obtain ⟨b, hb', he⟩ := List.any_eq_true.mp (List.all_eq_true.mp mLeafC_ok k (List.mem_range.mpr hk))
    have := hG _ (Digest.atom_mem_of_atomsIn hb')
    rw [← atomEqb_sound he] at this
    rw [show σ (.n ((val% «main» "s77.t.s1.u0.s0#0") + k)) = word 0 0 from this, word_zero]
  have hzc : ∀ d, Atom.const (.n d) (word 0 0) ∈ atomsIn mDaZ → σ (.n d) = 0 := by
    intro d h
    have h' := Digest.atom_mem_of_atomsIn h
    have hs : Stmt.atom (.const (.n d) (word 0 0)) ∈ mFlat := by
      clear * - h'; simp only [mFlat, List.mem_append]; tauto
    have := hgA _ (Digest.mem_atomsIn hs)
    exact (show σ (.n d) = word 0 0 from this).trans word_zero
  -- the blocks
  have hsubF : ∀ {P : List Stmt}, (∀ s ∈ P, s ∈ mFlat) → ∀ a ∈ atomsIn P, a ∈ atomsIn mFlat :=
    fun hP a ha => Digest.mem_atomsIn (hP _ (Digest.atom_mem_of_atomsIn ha))
  obtain ⟨sB, sDa, sDaZ, sLf, sAg⟩ := mStoresIn
  have blk : ∀ {P : List Stmt}, (∀ s ∈ P, s ∈ mFlat) →
      ((∀ a ∈ atomsIn P, a ∉ mStores → a.Holds rd σ) → ∀ a ∈ atomsIn P, a ∈ mStores →
        a.Holds rd σ) → ∀ a ∈ atomsIn P, a.Holds rd σ := by
    intro P hP hst
    have hsub := hsubF hP
    exact atoms_holds_stores (S := mStores) (fun a ha => hgA a (hsub a ha))
      (fun a ha hnS hns => hS a (hsub a ha) hnS hns) hst
  have hB1 : ∀ a ∈ atomsIn (mPre ++ mMid ++ mPost), a.Holds rd σ := by
    refine blk (fun s hs => by
      clear * - hs; simp only [List.mem_append] at hs; simp only [mFlat, List.mem_append]; tauto)
      (fun _ a ha haS => ?_)
    have := mem_storesIn sB ha haS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    subst this
    show LoadHolds rd (σ (.n (val% «main» "written"))) 0 (σ (.n (val% «main» "written0")))
    rw [v409, vW0]; exact hm.w0
  have mB1 : ∀ {P : List Stmt}, (∀ s ∈ P, s ∈ mPre ++ mMid ++ mPost) →
      ∀ a ∈ atomsIn P, a.Holds rd σ := fun hP a ha => hB1 a (Digest.mem_atomsIn (hP _ (Digest.atom_mem_of_atomsIn ha)))
  have hDa : m.nd = 1 → ∀ a ∈ atomsIn mDa, a.Holds rd σ := by
    intro h1
    refine blk (fun s hs => by clear * - hs; simp only [mFlat, List.mem_append]; tauto)
      (fun hns a ha haS => ?_)
    have hown := hm.own
    simp only [MainIn.ownDa, h1, ↓reduceIte] at hown
    -- the pair hash's outputs, from the atoms but the stores
    have hpv : pairHashVOk (noStores mDa) (.n (val% «main» "root_0")) (.n (val% «main» "root_1")) (.n (val% «main» "z_low"))
        (.n (val% «main» "top[0]")) (.n (val% «main» "s63.t.s3#0")) (.n (val% «main» "s63.t.s3#0[1]")) = true := by
      have := daSpec_ok
      simp only [daSpec] at this
      simp only [pairHashVOk, this.1, this.2, decide_true, Bool.and_self]
    have hph := pairHashV_sound hpv fun x hx => by
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      exact hns x hx1 (by simpa using hx2)
    rw [v80, v81, vlow, vtop] at hph
    have e0 : σ (.n (val% «main» "s63.t.s3#0")) = (digestHalves (keccak256 (cellsBytes (daPre m.daR)))).1 :=
      (Prod.ext_iff.mp hph).1
    have e1 : σ (.n (val% «main» "s63.t.s3#0[1]")) = (digestHalves (keccak256 (cellsBytes (daPre m.daR)))).2 :=
      (Prod.ext_iff.mp hph).2
    have := mem_storesIn sDa ha haS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · show LoadHolds rd (σ (.n (val% «main» "own_da"))) 0 (σ (.n (val% «main» "s63.t.s3#0")))
      rw [v387, e0]
      simpa [digestCells] using hown 0 (by simp [digestCells])
    · show LoadHolds rd (σ (.n (val% «main» "own_da"))) 1 (σ (.n (val% «main» "s63.t.s3#0[1]")))
      rw [v387, e1]
      simpa [digestCells] using hown 1 (by simp [digestCells])
  have hDaZ : m.nd ≠ 1 → ∀ a ∈ atomsIn mDaZ, a.Holds rd σ := by
    intro h1
    refine blk (fun s hs => by clear * - hs; simp only [mFlat, List.mem_append]; tauto)
      (fun _ a ha haS => ?_)
    have hown := hm.own
    simp only [MainIn.ownDa, h1, ↓reduceIte] at hown
    obtain ⟨c0, c1⟩ := mDaZC_ok
    have z0 := hzc (val% «main» "s63.e.s0#0") (atomEqb_sound (List.any_eq_true.mp c0).choose_spec.2 ▸
      (List.any_eq_true.mp c0).choose_spec.1)
    have z1 := hzc (val% «main» "s63.e.s1#0") (atomEqb_sound (List.any_eq_true.mp c1).choose_spec.2 ▸
      (List.any_eq_true.mp c1).choose_spec.1)
    have := mem_storesIn sDaZ ha haS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · show LoadHolds rd (σ (.n (val% «main» "own_da"))) 0 (σ (.n (val% «main» "s63.e.s0#0")))
      rw [v387, z0]; exact hown 0 (by simp)
    · show LoadHolds rd (σ (.n (val% «main» "own_da"))) 1 (σ (.n (val% «main» "s63.e.s1#0")))
      rw [v387, z1]; exact hown 1 (by simp)
  have hLeaf : m.nc = 0 → ∀ a ∈ atomsIn mLeaf, a.Holds rd σ := by
    intro h0
    refine blk (fun s hs => by clear * - hs; simp only [mFlat, List.mem_append]; tauto)
      (fun _ a ha haS => ?_)
    have := mem_storesIn sLf ha haS
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at this
    rcases this with ⟨k, hk, rfl⟩ | rfl
    · show LoadHolds rd (σ (.n (val% «main» "defer_stmt"))) k (σ (.n ((val% «main» "s77.t.s1.u0.s0#0") + k)))
      rw [hO (by decide), hleafc k hk]
      have := hm.leaf h0 k (by simp; omega)
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at this
      simpa [mOrc] using this
    · show LoadHolds rd (σ (.n (val% «main» "defer_stmt"))) 23 (σ (.n (val% «main» "leaf_value")))
      rw [hO (by decide), hO (by decide)]
      have := hm.leaf h0 23 (by simp)
      simpa [mOrc] using this
  have hAgg : ∀ a ∈ atomsIn mAgg, a.Holds rd σ :=
    blk (fun s hs => by clear * - hs; simp only [mFlat, List.mem_append]; tauto)
      (fun _ a ha haS => by have := mem_storesIn sAg ha haS; simp at this)
  have tw : ∀ d c, Atom.const (.n c) (word 133823759239872512 0) ∈ mDefAtoms →
      Atom.mul (.n d) (.n (val% «main» "g_squares")) (.n c) ∈ mDefAtoms → (val% «main» "g_squares") < d → c < d →
      σ (.n d) = m.tabsW := fun d c hc hd h1 h2 => by
    rw [gM d _ c h1 h2 hd, gC c _ hc, hO (by decide)]
    simp [mOrc, MainIn.tabsW]
  have w44 := tw (val% «main» "s57#4") (val% «main» "s57#3") (mD rfl) (mD rfl) (by norm_num) (by norm_num)
  have w59 := tw (val% «main» "s59#4") (val% «main» "s59#3") (mD rfl) (mD rfl) (by norm_num) (by norm_num)
  have wDa := tw (val% «main» "root_0~4") (val% «main» "root_0~3") (mD rfl) (mD rfl) (by norm_num) (by norm_num)
  have wMg := tw (val% «main» "merge_tabs") (val% «main» "merge_tabs~0") (mD rfl) (mD rfl) (by norm_num) (by norm_num)
  exact ⟨mB1 (by intro s hs; clear * - hs; simp only [List.mem_append]; tauto),
    mB1 (by intro s hs; clear * - hs; simp only [List.mem_append]; tauto),
    mB1 (by intro s hs; clear * - hs; simp only [List.mem_append]; tauto),
    hDa, hDaZ, hLeaf, hAgg, horc, v40, v41, vP, v42, v51, v54, vPs,
    gd (val% «main» "s49#1") (val% «main» "s49#0") 1 _ (mD rfl) (mD rfl) v1, one (val% «main» "s49#2") (mD rfl),
    gd (val% «main» "s50#1") (val% «main» "s50#0") 4 _ (mD rfl) (mD rfl) v4, one (val% «main» "s50#2") (mD rfl),
    gd (val% «main» "s51#1") (val% «main» "s51#0") 7 _ (mD rfl) (mD rfl) v7, one (val% «main» "s51#2") (mD rfl),
    vLx, vLs, vLp, vMk, vPm,
    gd (val% «main» "s56#1") (val% «main» "s56#0") 2 _ (mD rfl) (mD rfl) v2, one (val% «main» "s56#2") (mD rfl),
    gd (val% «main» "s57#1") (val% «main» "s57#0") 5 _ (mD rfl) (mD rfl) v5, one (val% «main» "s57#2") (mD rfl),
    w44,
    gd (val% «main» "s59#1") (val% «main» "s59#0") 8 _ (mD rfl) (mD rfl) v8, one (val% «main» "s59#2") (mD rfl),
    w59,
    gd (val% «main» "pin#1") (val% «main» "pin#0") (val% «main» "pc_slots_g") _ (mD rfl) (mD rfl) vP, one (val% «main» "pin#2") (mD rfl),
    wDa,
    v384, v387, v389, v415, v421, v427, v430, vW0,
    gd (val% «main» "s69#1") (val% «main» "s69#0") (val% «main» "n_children") _ (mD rfl) (mD rfl) v9, one (val% «main» "s69#2") (mD rfl),
    v436,
    one (val% «main» "s71#2") (mD rfl),
    gd (val% «main» "merge_guard") (val% «main» "merge_guard~0") (val% «main» "n_merge") _ (mD rfl) (mD rfl) vM,
    one (val% «main» "merge_one") (mD rfl), vMm, vCm, wMg,
    v448, v451, r476, r477, v480, v484⟩

end
end LeanVM.Guest.B1.Main
