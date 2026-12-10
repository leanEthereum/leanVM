/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR

  The gap walk's table reads at the honest frames: each claim's entry below the caller's bound,
  from its frame's gaps and the walk's records.
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data
public import LeanVM.Guest.B1.Digest.MonoLoop
public import LeanVM.Guest.B1.Digest.MonoLast
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L0»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L1»
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find

/-!
# The gap walk's reads

At an honest instance of a frame loop (or of the last claims), its body read through its map
(`mlp_linked{0,1,2}`, `cml_linked{k}_{f}`) at its own valuation names the record's slot and entry, the gaps and
the cells (`mlFrame_fwdAt`, `cmlRef_fwdAt`). From the walk's pointers at offset `O` (`MonoQ`), claim `jj` reads
`entries · g^(CLAIM_CELLS o)`, `o` its slot, below the walk's end (`walk_reads`), which a frame loop writes into the
next record at an offset `O' ≤ L` (`MonoQ`; the two equal, `region ≠ 0` where a claim is marked) and which the last
claims bound by their range check, so `o < L`, the exponent of the caller's `limit`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Prover.Exec
open LeanVM.Guest.Value (gen_pow_inj)
open LeanVM.Guest.B1 (loadHolds_unique loadHolds_mul_gen_pow word_two_pow)
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmEnt cmGap)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last (mlEnt mlGap)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The walk's table entry after `n` claims, a product of the gaps' powers. -/
theorem entW_prod (ent0 : E) (gaps : List E) : ∀ n,
    entW ent0 gaps n = ent0 * ((List.range n).map fun i => gaps.getD i 0 ^ claimCells).prod
  | 0 => by simp [entW]
  | n + 1 => by
    rw [entW, entW_prod ent0 gaps n, List.range_succ, List.map_append, List.prod_append]
    simp [claimCells, pow_two, mul_assoc]

/-- **A walk's reads below its end**: `k` claims from the slot `region · g^O` and the entry
`entries · g^(CLAIM_CELLS O)` end at `region · g^P`, `P + k` below the order of `g`, `region ≠ 0`; claim `jj`
reads `entries · g^(CLAIM_CELLS o)`, `o < P + k`. -/
theorem walk_reads {rd : Reader} (hm : MemOk rd) {k O : ℕ} {cov0 ent0 mark region entries : E}
    {gaps cells : List E} (hl : cells.length = claimCells * k)
    (hcl : ∀ j < k, MonoClaimAt rd cov0 ent0 mark gaps j cells) (hc0 : cov0 = region * gen ^ O)
    (he0 : ent0 = entries * gen ^ (claimCells * O)) (hk : 0 < k) (hkb : k ≤ 256) (hO : O < 2 ^ 33) :
    ∃ (os : List ℕ) (P : ℕ), os.length = k ∧ MonoAt rd region entries mark os cells ∧
      covW cov0 gaps k = region * gen ^ P ∧ P + k < 2 ^ 64 - 1 ∧ region ≠ 0 ∧
      ∀ jj < k, ∃ o < P + k, ent0 * ((List.range (jj + 1)).map fun i => gaps.getD i 0 ^ claimCells).prod *
        gen ^ (claimCells * jj) = entries * gen ^ (claimCells * o) := by
  obtain ⟨os, P, hlen, hw, hcv, -, hat, hent⟩ := monoClaims_at hm hl hcl hc0 he0
  have hb := hw.2.2.2
  have hkk : os.length * 2 ^ 32 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨os, P, hlen, hat, hcv, by omega, ne_zero_of_load hm (hat.2 0 (by omega)).1, fun jj hjj => ⟨os.getD jj 0,
    (hw.2.1 jj (by omega)).2, ?_⟩⟩
  rw [← entW_prod]
  exact hent jj hjj

/-- **A frame loop's reads at an honest instance**, its body linked to `mlpRef` by `m`: claim `jj`'s entry
`[cmEnt] · Π_{i ≤ jj} [cmGap + 7i]^CLAIM_CELLS · g^(CLAIM_CELLS jj)` lies `CLAIM_CELLS o` cells into the caller's
table, `o < L`, the exponent of the caller's `limit`. -/
theorem cm_read {r : Ref} (hr : r.Ok) (hO : MonoOk) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hfl : f ∈ monoLoops) {m : Map MlName} {G nb : ℕ} {cG cE : E} (hcG : cG = gen ^ G)
    (hG : 0 < G) (hGb : G ≤ 256)
    (hlink : m.checkC fn (mlpRef G nb cG cE f fun rd => coreProgram.Rel rd f) = true)
    (hpos : ownersAt m ((cmEnt, .ent0) :: (List.range G).map fun i => (cmGap + 7 * i, .gap i)) = true) :
    ∃ aP L, I.hdr.2 = ofK (addressOfIndex aP) ∧ aP + 5 < maxCells ∧ refMem r.img (aP + 5) = gen ^ L ∧
      L < 2 ^ 33 ∧ ∀ jj < G, ∃ o < L, σ (.n cmEnt) *
        ((List.range (jj + 1)).map fun i => σ (.n (cmGap + 7 * i)) ^ claimCells).prod * gen ^ (claimCells * jj) =
          refMem r.img (aP + 2) * gen ^ (claimCells * o) := by
  obtain ⟨aP, L, n, q, ch, mk, ⟨hh2, ha5, hm5, hL⟩, hpar, hqn, hn, hrec⟩ :=
    (monoQ_all hO hr I hI f σ bufs kids ht fn hf).1 hfl
  refine ⟨aP, L, hh2, ha5, hm5, hL, ?_⟩
  have hm := ref_memOk hr
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf
  have hb' := holdsList_mono (C' := coreProgram.Rel r.img.read) (fun _ _ _ h => Res.KidRel.rel h) fn.body id
    (fun _ h => h) hb
  have hC : Cmd.CallsOk (coreProgram.Rel r.img.read) r.img.read (mlpRef G nb cG cE f fun rd => coreProgram.Rel rd f).body := by
    simp only [mlpRef, Cmd.callsOk_append]
    exact ⟨mlFrame_callsOk G nb cG cE, ⟨trivial, fun _ _ => Iff.rfl, trivial⟩, trivial⟩
  obtain ⟨hp, hown, hsat, -⟩ := Map.checkC_fwd_at hlink hpos hb' hC
  set ρ := m.rho σ
  rw [hpar] at hp
  simp only [mlpRef, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨hx, -, hch, -⟩ := hp
  simp only [mlpRef, Cmd.satList_append] at hsat
  obtain ⟨h1, h2, cells, -, hl, hcl, hcv, -⟩ := mlFrame_fwdAt hsat.1
  rw [← hx, ← hch] at h1 h2 hcv
  change LoadHolds r.img.read (monoRecAt ch q) _ _ at h1 h2 hcv
  obtain ⟨O, hOL, hr0⟩ := hrec q le_rfl hqn.le
  obtain ⟨O', hO'L, hr1⟩ := hrec (q + 1) (by omega) hqn
  obtain ⟨os, P, -, -, hcvP, hPk, hreg, hrd⟩ := walk_reads hm hl hcl (loadHolds_unique h1 hr0.1)
    (loadHolds_unique h2 hr0.2) hG hGb (by omega)
  -- the next record: the walk's end is `O'`
  rw [hcvP, hcG, mul_assoc, ← pow_add] at hcv
  have hnx := (loadHolds_mul_gen_pow _ _ _ _ _).mpr hcv
  rw [← monoRecAt_succ] at hnx
  have hPO : P + G = O' := gen_pow_inj hPk (by omega) (mul_left_cancel₀ hreg (loadHolds_unique hnx hr1.1))
  intro jj hjj
  obtain ⟨o, ho, he⟩ := hrd jj hjj
  refine ⟨o, by omega, ?_⟩
  have h0 : ρ .ent0 = σ (.n cmEnt) := hown _ List.mem_cons_self
  have hprod : ((List.range (jj + 1)).map fun i => σ (.n (cmGap + 7 * i)) ^ claimCells) =
      (List.range (jj + 1)).map fun i => (mlGaps ρ G).getD i 0 ^ claimCells := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < G := by have := List.mem_range.mp hi; omega
    have hg : ρ (.gap i) = σ (.n (cmGap + 7 * i)) :=
      hown _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩))
    rw [← hg]
    simp [mlGaps, List.getD_eq_getElem?_getD, hi']
  rw [hprod, ← h0]
  exact he

/-- **The frame loops' reads at an honest instance**: `cm_read` at each loop's link, `G` its claims a frame. -/
theorem cm_reads {r : Ref} (hr : r.Ok) (hO : MonoOk) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    {G : ℕ} (hG : (f, G) = (fn_idx% «child_claim_list_mono_loop1», guest_const% CLAIM_BIG) ∨
      (f, G) = (fn_idx% «child_claim_list_mono_loop0», guest_const% CLAIM_GROUP) ∨
      (f, G) = (fn_idx% «child_claim_list_mono_loop2», guest_const% CLAIM_GROUP)) :
    ∃ aP L, I.hdr.2 = ofK (addressOfIndex aP) ∧ aP + 5 < maxCells ∧ refMem r.img (aP + 5) = gen ^ L ∧
      L < 2 ^ 33 ∧ 0 < G ∧ ∀ jj < G, ∃ o < L, σ (.n cmEnt) *
        ((List.range (jj + 1)).map fun i => σ (.n (cmGap + 7 * i)) ^ claimCells).prod * gen ^ (claimCells * jj) =
          refMem r.img (aP + 2) * gen ^ (claimCells * o) := by
  rcases hG with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · obtain rfl : fn = Fn.«child_claim_list_mono_loop1».core :=
      Option.some.inj (hf.symm.trans (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop1») rfl))
    obtain ⟨aP, L, h⟩ := cm_read hr hO hI ht hf (by decide) cBig_eq (by decide) (by decide) mlp_linked1
      (by decide +kernel)
    exact ⟨aP, L, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by decide, h.2.2.2.2⟩
  · obtain rfl : fn = Fn.«child_claim_list_mono_loop0».core :=
      Option.some.inj (hf.symm.trans (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop0») rfl))
    obtain ⟨aP, L, h⟩ := cm_read hr hO hI ht hf (by decide) cGroup_eq (by decide) (by decide) mlp_linked0
      (by decide +kernel)
    exact ⟨aP, L, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by decide, h.2.2.2.2⟩
  · obtain rfl : fn = Fn.«child_claim_list_mono_loop2».core :=
      Option.some.inj (hf.symm.trans (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop2») rfl))
    obtain ⟨aP, L, h⟩ := cm_read hr hO hI ht hf (by decide) cGroup_eq (by decide) (by decide) mlp_linked2
      (by decide +kernel)
    exact ⟨aP, L, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by decide, h.2.2.2.2⟩

/-- **The last claims' links**: `child_claim_list_mono_last__L{k}_L{f}`, `1 ≤ k`, is linked to `cmlRef k f`, its
entry and gaps owning their names, its parameter `5` its `limit_g`. -/
theorem ml_link : ∀ k f, 1 ≤ k → k < 17 → f < 2 → ∃ (m : Map CmName) (fn : Fn),
    coreProgram.find? (mlNames.getD (17 * f + k) 0) = some fn ∧ m.check fn (cmlRef k f) = true ∧
    ownersAt m ((mlEnt, .ent0) :: (List.range k).map fun i => (mlGap + 7 * i, .gap i)) = true ∧
    fn.params.length = 6 ∧ fn.params[5]? = some (.n (valf% «child_claim_list_mono_last» "limit_g"))
  | 1, 0, _, _, _ => ⟨cmlMap1_0, Fn.«child_claim_list_mono_last__L1_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L0») rfl, cml_linked1_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, 0, _, _, _ => ⟨cmlMap2_0, Fn.«child_claim_list_mono_last__L2_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L0») rfl, cml_linked2_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 3, 0, _, _, _ => ⟨cmlMap3_0, Fn.«child_claim_list_mono_last__L3_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L0») rfl, cml_linked3_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 4, 0, _, _, _ => ⟨cmlMap4_0, Fn.«child_claim_list_mono_last__L4_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L0») rfl, cml_linked4_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 5, 0, _, _, _ => ⟨cmlMap5_0, Fn.«child_claim_list_mono_last__L5_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L0») rfl, cml_linked5_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 6, 0, _, _, _ => ⟨cmlMap6_0, Fn.«child_claim_list_mono_last__L6_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L0») rfl, cml_linked6_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 7, 0, _, _, _ => ⟨cmlMap7_0, Fn.«child_claim_list_mono_last__L7_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L0») rfl, cml_linked7_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 8, 0, _, _, _ => ⟨cmlMap8_0, Fn.«child_claim_list_mono_last__L8_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L0») rfl, cml_linked8_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 9, 0, _, _, _ => ⟨cmlMap9_0, Fn.«child_claim_list_mono_last__L9_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L0») rfl, cml_linked9_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 10, 0, _, _, _ => ⟨cmlMap10_0, Fn.«child_claim_list_mono_last__L10_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L0») rfl, cml_linked10_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 11, 0, _, _, _ => ⟨cmlMap11_0, Fn.«child_claim_list_mono_last__L11_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L0») rfl, cml_linked11_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 12, 0, _, _, _ => ⟨cmlMap12_0, Fn.«child_claim_list_mono_last__L12_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L0») rfl, cml_linked12_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 13, 0, _, _, _ => ⟨cmlMap13_0, Fn.«child_claim_list_mono_last__L13_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L0») rfl, cml_linked13_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 14, 0, _, _, _ => ⟨cmlMap14_0, Fn.«child_claim_list_mono_last__L14_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L0») rfl, cml_linked14_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 15, 0, _, _, _ => ⟨cmlMap15_0, Fn.«child_claim_list_mono_last__L15_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L0») rfl, cml_linked15_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 16, 0, _, _, _ => ⟨cmlMap16_0, Fn.«child_claim_list_mono_last__L16_L0».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L0») rfl, cml_linked16_0,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, 1, _, _, _ => ⟨cmlMap1_1, Fn.«child_claim_list_mono_last__L1_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L1») rfl, cml_linked1_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, 1, _, _, _ => ⟨cmlMap2_1, Fn.«child_claim_list_mono_last__L2_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L1») rfl, cml_linked2_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 3, 1, _, _, _ => ⟨cmlMap3_1, Fn.«child_claim_list_mono_last__L3_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L1») rfl, cml_linked3_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 4, 1, _, _, _ => ⟨cmlMap4_1, Fn.«child_claim_list_mono_last__L4_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L1») rfl, cml_linked4_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 5, 1, _, _, _ => ⟨cmlMap5_1, Fn.«child_claim_list_mono_last__L5_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L1») rfl, cml_linked5_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 6, 1, _, _, _ => ⟨cmlMap6_1, Fn.«child_claim_list_mono_last__L6_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L1») rfl, cml_linked6_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 7, 1, _, _, _ => ⟨cmlMap7_1, Fn.«child_claim_list_mono_last__L7_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L1») rfl, cml_linked7_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 8, 1, _, _, _ => ⟨cmlMap8_1, Fn.«child_claim_list_mono_last__L8_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L1») rfl, cml_linked8_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 9, 1, _, _, _ => ⟨cmlMap9_1, Fn.«child_claim_list_mono_last__L9_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L1») rfl, cml_linked9_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 10, 1, _, _, _ => ⟨cmlMap10_1, Fn.«child_claim_list_mono_last__L10_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L1») rfl, cml_linked10_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 11, 1, _, _, _ => ⟨cmlMap11_1, Fn.«child_claim_list_mono_last__L11_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L1») rfl, cml_linked11_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 12, 1, _, _, _ => ⟨cmlMap12_1, Fn.«child_claim_list_mono_last__L12_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L1») rfl, cml_linked12_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 13, 1, _, _, _ => ⟨cmlMap13_1, Fn.«child_claim_list_mono_last__L13_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L1») rfl, cml_linked13_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 14, 1, _, _, _ => ⟨cmlMap14_1, Fn.«child_claim_list_mono_last__L14_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L1») rfl, cml_linked14_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 15, 1, _, _, _ => ⟨cmlMap15_1, Fn.«child_claim_list_mono_last__L15_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L1») rfl, cml_linked15_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 16, 1, _, _, _ => ⟨cmlMap16_1, Fn.«child_claim_list_mono_last__L16_L1».core,
      coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L1») rfl, cml_linked16_1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 0, _, h, _, _ | _ + 17, _, _, h, _ | _, _ + 2, _, _, h => by omega

/-- **The last claims' reads at an honest instance**: claim `jj`'s entry
`[mlEnt] · Π_{i ≤ jj} [mlGap + 7i]^CLAIM_CELLS · g^(CLAIM_CELLS jj)` lies `CLAIM_CELLS o` cells into the caller's
table, `o < L`, `limit_g = g^L`. -/
theorem ml_read {r : Ref} (hr : r.Ok) (hO : MonoOk) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {k f : ℕ} (hk1 : 1 ≤ k) (hk : k < 17) (hf2 : f < 2)
    (ht : I.t = .node (mlNames.getD (17 * f + k) 0) σ bufs kids) :
    ∃ aP L, I.hdr.2 = ofK (addressOfIndex aP) ∧ aP + 5 < maxCells ∧ refMem r.img (aP + 5) = gen ^ L ∧
      σ (.n (valf% «child_claim_list_mono_last» "limit_g")) = gen ^ L ∧ L < 2 ^ 33 ∧ ∀ jj < k, ∃ o < L,
        σ (.n mlEnt) * ((List.range (jj + 1)).map fun i => σ (.n (mlGap + 7 * i)) ^ claimCells).prod *
          gen ^ (claimCells * jj) = refMem r.img (aP + 2) * gen ^ (claimCells * o) := by
  obtain ⟨m, fn, hf, hlink, hpos, -, hp5⟩ := ml_link k f hk1 hk hf2
  have hmem : mlNames.getD (17 * f + k) 0 ∈ mlNames := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mlNames]; omega)]
    exact List.getElem_mem _
  obtain ⟨aP, L, O, rc, mk, ⟨hh2, ha5, hm5, hL⟩, hOL, hreg, hpar⟩ :=
    (monoQ_all hO hr I hI _ σ bufs kids ht fn hf).2.1 hmem
  have hlim : σ (.n (valf% «child_claim_list_mono_last» "limit_g")) = gen ^ L := by
    have h5 := congrArg (·[5]?) hpar
    simp only [List.getElem?_map, hp5, Option.map_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h5
    exact h5
  refine ⟨aP, L, hh2, ha5, hm5, hlim, hL, ?_⟩
  have hm := ref_memOk hr
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf
  obtain ⟨hp, hown, hsat, -⟩ := Map.check_fwd_at hlink hpos hb
  set ρ := m.rho σ
  rw [hpar] at hp
  simp only [cmlRef, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨-, hc0, he0, hrg, -, hlm, -⟩ := hp
  obtain ⟨cells, hl, hcl, q, hend, hrc⟩ := cmlRef_fwdAt (by omega) hsat
  obtain ⟨os, P, hlen, hat, hcvP, hPk, -, hrd⟩ := walk_reads hm hl hcl hc0.symm he0.symm (by omega) (by omega)
    (by omega)
  rw [hcvP, word_two_pow (by omega), mul_assoc, ← pow_add, ← hrg] at hend
  obtain ⟨L', hL'b, hL', hPL⟩ := monoEnd hm hat (by omega) hPk hend (by rw [← hlm] at hrc; exact hrc)
  obtain rfl : L' = L := gen_pow_inj (by omega) (by omega) hL'.symm
  intro jj hjj
  obtain ⟨o, ho, he⟩ := hrd jj hjj
  refine ⟨o, by omega, ?_⟩
  have h0 : ρ .ent0 = σ (.n mlEnt) := hown _ List.mem_cons_self
  have hprod : ((List.range (jj + 1)).map fun i => σ (.n (mlGap + 7 * i)) ^ claimCells) =
      (List.range (jj + 1)).map fun i => (gapsOf ρ k).getD i 0 ^ claimCells := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < k := by have := List.mem_range.mp hi; omega
    have hg : ρ (.gap i) = σ (.n (mlGap + 7 * i)) :=
      hown _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩))
    rw [← hg]
    simp [gapsOf, List.getD_eq_getElem?_getD, hi']
  rw [hprod, ← h0]
  exact he

end

end LeanVM.Guest.EndExec
