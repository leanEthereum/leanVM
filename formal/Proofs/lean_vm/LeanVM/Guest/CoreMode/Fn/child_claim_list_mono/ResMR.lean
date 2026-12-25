/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR

  The gap walk's table reads at the honest frames: each claim's entry below the caller's bound,
  from its frame's gaps and the walk's records.
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM
import LeanVM.Core.Value.Bits
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data
public import LeanVM.Guest.B1.Digest.MonoLoop
public import LeanVM.Guest.B1.Digest.MonoLast
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Core.Lemmas
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find

/-!
# The gap walk's reads

The walk is compiled at each entry size (`W ∈ listFnsAll`), an entry `W.cells` cells; every
statement here is of one size's functions. At an honest instance of a frame loop (or of the last
claims), its body read through its map (`mlp_link`, `ml_link`) at its own valuation names the
record's slot and entry, the gaps and the cells (`mlFrame_fwdAt`, `cmlRef_fwdAt`). From the walk's
pointers at offset `O` in the record (`MonoQ`), entry `jj` reads `entries · g^(C o)`, `C` the
entry's cells and `o` its slot, below the walk's end (`walk_reads`), which a frame loop writes into
the next record at an offset `O' ≤ L` (`MonoQ`; the two equal, `region ≠ 0` where an entry is
marked) and which the last claims bound by their range check, so `o < L`, the exponent of the
caller's `limit`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Prover.Exec
open LeanVM.Core.Value (gen_pow_inj)
open LeanVM.Guest.B1 (loadHolds_unique loadHolds_mul_gen_pow word_two_pow)
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.Res (monoLoops)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmEnt cmGap cmStride)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last (mlEnt mlGap mlStride)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The walk's table entry after `n` entries of `nc` cells, a product of the gaps' powers. -/
theorem entW_prod (nc : ℕ) (ent0 : E) (gaps : List E) : ∀ n,
    entW nc ent0 gaps n = ent0 * ((List.range n).map fun i => gaps.getD i 0 ^ nc).prod
  | 0 => by simp [entW]
  | n + 1 => by
    rw [entW, entW_prod nc ent0 gaps n, List.range_succ, List.map_append, List.prod_append]
    simp [mul_assoc]

/-- **A walk's reads below its end**: `k` entries of `nc` cells from the slot `region · g^O` and the
entry `entries · g^(nc O)` end at `region · g^P`, `P + k` below the order of `g`, `region ≠ 0`;
entry `jj` reads `entries · g^(nc o)`, `o < P + k`. -/
theorem walk_reads {nc : ℕ} {rd : Reader} (hm : MemOk rd) {k O : ℕ}
    {cov0 ent0 mark region entries : E}
    {gaps cells : List E} (hl : cells.length = nc * k)
    (hcl : ∀ j < k, MonoClaimAt nc rd cov0 ent0 mark gaps j cells) (hc0 : cov0 = region * gen ^ O)
    (he0 : ent0 = entries * gen ^ (nc * O)) (hk : 0 < k) (hkb : k ≤ 256) (hO : O < 2 ^ 33) :
    ∃ (os : List ℕ) (P : ℕ), os.length = k ∧ MonoAt nc rd region entries mark os cells ∧
      covW cov0 gaps k = region * gen ^ P ∧ P + k < 2 ^ 64 - 1 ∧ region ≠ 0 ∧
      ∀ jj < k, ∃ o < P + k, ent0 * ((List.range (jj + 1)).map fun i => gaps.getD i 0 ^ nc).prod *
        gen ^ (nc * jj) = entries * gen ^ (nc * o) := by
  obtain ⟨os, P, hlen, hw, hcv, -, hat, hent⟩ := monoClaims_at hm hl hcl hc0 he0
  have hb := hw.2.2.2
  have hkk : os.length * 2 ^ 32 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨os, P, hlen, hat, hcv, by omega, ne_zero_of_load hm (hat.2 0 (by omega)).1, fun jj hjj =>
      ⟨os.getD jj 0,
    (hw.2.1 jj (by omega)).2, ?_⟩⟩
  rw [← entW_prod]
  exact hent jj hjj

/-- **A frame loop's link**, with what the kernel reads of its map: the loop `f` of `G` entries a
frame is in the program, linked to `mlpRef` at its size, its entry and gaps owning their names. -/
theorem mlp_link : ∀ W ∈ listFnsAll, ∀ {f : FnId} {G : ℕ},
    (f, G) = (W.monoLoop0, claimBig) ∨ (f, G) = (W.monoLoop1, claimGroup) →
    ∃ (m : Map MlName) (fn : Fn) (nb : ℕ) (cG cE : E), coreProgram.find? f = some fn ∧ cG =
        gen ^ G ∧ 0 < G ∧
      G ≤ 256 ∧ m.checkC fn (mlpRef W.cells G nb cG cE f fun rd => coreProgram.Rel rd f) = true ∧
      ownersAt m
          ((cmEnt, .ent0) :: (List.range G).map fun i =>
            (cmGap + cmStride W.cells * i, .gap i)) = true := by
  refine forall_listFnsAll (fun {f G} hG ↦ ?_) (fun {f G} hG ↦ ?_) <;>
    rcases hG with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨mlpMap5_0, _, _, _, _, find% «child_claim_list_mono__L5_loop0»,
      cBig_eq, by decide, by decide,
      mlp_linked5_0, by decide +kernel⟩
  · exact ⟨mlpMap5_1, _, _, _, _, find% «child_claim_list_mono__L5_loop1»,
      cGroup_eq, by decide, by decide,
      mlp_linked5_1, by decide +kernel⟩
  · exact ⟨mlpMap3_0, _, _, _, _, find% «child_claim_list_mono__L3_loop0»,
      cBig_eq, by decide, by decide,
      mlp_linked3_0, by decide +kernel⟩
  · exact ⟨mlpMap3_1, _, _, _, _, find% «child_claim_list_mono__L3_loop1»,
      cGroup_eq, by decide, by decide,
      mlp_linked3_1, by decide +kernel⟩

variable {W : ListFns}

/-- **The frame loops' reads at an honest instance**, `G` the loop's entries a frame: entry `jj`'s
cells from `[cmEnt] · Π_{i ≤ jj} [cmGap + cmStride·i]^C · g^(C jj)`, `C` the entry's cells, lie
`C o` cells into the caller's table, `o < L`, the exponent of the caller's `limit`. -/
theorem cm_reads (hW : W ∈ listFnsAll) {r : PRef} (hr : r.Ok) (hO : MonoOk W) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {G : ℕ}
    (hG : (f, G) = (W.monoLoop0, claimBig) ∨ (f, G) = (W.monoLoop1, claimGroup)) :
    ∃ aP L, I.hdr.2 = ofK (addressOfIndex aP) ∧ aP + 5 < maxCells ∧
        refMem r.img (aP + 5) = gen ^ L ∧
      L < 2 ^ 33 ∧ 0 < G ∧ ∀ jj < G, ∃ o < L, σ (.n cmEnt) *
        ((List.range (jj + 1)).map fun i => σ (.n (cmGap + cmStride W.cells * i)) ^ W.cells).prod *
          gen ^ (W.cells * jj) = refMem r.img (aP + 2) * gen ^ (W.cells * o) := by
  have hnc := ListFns.cells_pos W hW
  have hfl : f ∈ monoLoops W := by
    rcases hG with h | h <;> simp only [Prod.mk.injEq] at h <;> simp [monoLoops, h.1]
  obtain ⟨m, fn', nb, cG, cE, hf', hcG, hG0, hGb, hlink, hpos⟩ := mlp_link W hW hG
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨aP, L, n, q, ch, mk, ⟨hh2, ha5, hm5, hL⟩, hpar, hqn, hn, hrec⟩ :=
    (monoQ_all hW hO hr I hI f σ bufs kids ht fn hf).1 hfl
  refine ⟨aP, L, hh2, ha5, hm5, hL, hG0, ?_⟩
  have hm := ref_memOk hr
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid hr.fs_pos hv hf
  have hb' :=
      holdsList_mono (C' := coreProgram.Rel r.img.read) (fun _ _ _ h => Res.KidRel.rel h) fn.body id
    (fun _ h => h) hb
  have hC : Cmd.CallsOk (coreProgram.Rel r.img.read) r.img.read
      (mlpRef W.cells G nb cG cE f fun rd => coreProgram.Rel rd f).body := by
    simp only [mlpRef, Cmd.callsOk_append]
    exact ⟨mlFrame_callsOk G nb cG cE, ⟨trivial, fun _ _ => Iff.rfl, trivial⟩, trivial⟩
  obtain ⟨hp, hown, hsat, -⟩ := Map.checkC_fwd_at hlink hpos hb' hC
  set ρ := m.rho σ
  rw [hpar] at hp
  simp only [mlpRef, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨hx, -, hch, -⟩ := hp
  simp only [mlpRef, Cmd.satList_append] at hsat
  obtain ⟨h1, h2, cells, -, hl, hcl, hcv, -⟩ := mlFrame_fwdAt hnc hsat.1
  rw [← hx, ← hch] at h1 h2 hcv
  change LoadHolds r.img.read (monoRecAt ch q) _ _ at h1 h2 hcv
  obtain ⟨O, hOL, hr0⟩ := hrec q le_rfl hqn.le
  obtain ⟨O', hO'L, hr1⟩ := hrec (q + 1) (by omega) hqn
  obtain ⟨os, P, -, -, hcvP, hPk, hreg, hrd⟩ := walk_reads hm hl hcl (loadHolds_unique h1 hr0.1)
    (loadHolds_unique h2 hr0.2) hG0 hGb (by omega)
  -- the next record: the walk's end is `O'`
  rw [hcvP, hcG, mul_assoc, ← pow_add] at hcv
  have hnx := (loadHolds_mul_gen_pow _ _ _ _ _).mpr hcv
  rw [← monoRecAt_succ] at hnx
  have hPO : P + G = O' :=
      gen_pow_inj hPk (by omega) (mul_left_cancel₀ hreg (loadHolds_unique hnx hr1.1))
  intro jj hjj
  obtain ⟨o, ho, he⟩ := hrd jj hjj
  refine ⟨o, by omega, ?_⟩
  have h0 : ρ .ent0 = σ (.n cmEnt) := hown _ List.mem_cons_self
  have hprod :
      ((List.range (jj + 1)).map fun i => σ (.n (cmGap + cmStride W.cells * i)) ^ W.cells) =
      (List.range (jj + 1)).map fun i => (mlGaps ρ G).getD i 0 ^ W.cells := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < G := by have := List.mem_range.mp hi; omega
    have hg : ρ (.gap i) = σ (.n (cmGap + cmStride W.cells * i)) :=
      hown _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩))
    rw [← hg]
    simp [mlGaps, List.getD_eq_getElem?_getD, hi']
  rw [hprod, ← h0]
  exact he

/-- A last claims' link with what the kernel reads of its map: the function is in the program,
linked to its reference function, its entry and gaps owning their names, its parameter `3` its
`limit_g`. -/
local macro "ml_case% " m:ident f:ident h:ident : term =>
  `(⟨$m, _, find% $f, $h, by decide +kernel, by decide +kernel, by decide +kernel⟩)

/-- The last claims' links at `CLAIM_CELLS` cells an entry (`ml_link`). -/
private theorem ml_link5 : ∀ k, 1 ≤ k → k < 17 → ∃ (m : Map CmName) (fn : Fn),
    coreProgram.find? (listFns5.monoLast.getD k 0) = some fn ∧
        m.check fn (cmlRef listFns5.cells k) = true ∧
    ownersAt m
    ((mlEnt, .ent0) :: (List.range k).map fun i =>
      (mlGap + mlStride listFns5.cells * i, .gap i)) = true ∧
    fn.params.length = 4 ∧ fn.params[3]? = some (.n (valf% «child_claim_list_mono_last» "limit_g"))
  | 1, _, _ => ml_case% cmlMap5_1 «child_claim_list_mono_last__L1_L5» cml_linked5_1
  | 2, _, _ => ml_case% cmlMap5_2 «child_claim_list_mono_last__L2_L5» cml_linked5_2
  | 3, _, _ => ml_case% cmlMap5_3 «child_claim_list_mono_last__L3_L5» cml_linked5_3
  | 4, _, _ => ml_case% cmlMap5_4 «child_claim_list_mono_last__L4_L5» cml_linked5_4
  | 5, _, _ => ml_case% cmlMap5_5 «child_claim_list_mono_last__L5_L5» cml_linked5_5
  | 6, _, _ => ml_case% cmlMap5_6 «child_claim_list_mono_last__L6_L5» cml_linked5_6
  | 7, _, _ => ml_case% cmlMap5_7 «child_claim_list_mono_last__L7_L5» cml_linked5_7
  | 8, _, _ => ml_case% cmlMap5_8 «child_claim_list_mono_last__L8_L5» cml_linked5_8
  | 9, _, _ => ml_case% cmlMap5_9 «child_claim_list_mono_last__L9_L5» cml_linked5_9
  | 10, _, _ => ml_case% cmlMap5_10 «child_claim_list_mono_last__L10_L5» cml_linked5_10
  | 11, _, _ => ml_case% cmlMap5_11 «child_claim_list_mono_last__L11_L5» cml_linked5_11
  | 12, _, _ => ml_case% cmlMap5_12 «child_claim_list_mono_last__L12_L5» cml_linked5_12
  | 13, _, _ => ml_case% cmlMap5_13 «child_claim_list_mono_last__L13_L5» cml_linked5_13
  | 14, _, _ => ml_case% cmlMap5_14 «child_claim_list_mono_last__L14_L5» cml_linked5_14
  | 15, _, _ => ml_case% cmlMap5_15 «child_claim_list_mono_last__L15_L5» cml_linked5_15
  | 16, _, _ => ml_case% cmlMap5_16 «child_claim_list_mono_last__L16_L5» cml_linked5_16
  | 0, h, _ | _ + 17, _, h => by omega

/-- The last claims' links at `PCS_CELLS` cells an entry (`ml_link`). -/
private theorem ml_link3 : ∀ k, 1 ≤ k → k < 17 → ∃ (m : Map CmName) (fn : Fn),
    coreProgram.find? (listFns3.monoLast.getD k 0) = some fn ∧
        m.check fn (cmlRef listFns3.cells k) = true ∧
    ownersAt m
    ((mlEnt, .ent0) :: (List.range k).map fun i =>
      (mlGap + mlStride listFns3.cells * i, .gap i)) = true ∧
    fn.params.length = 4 ∧ fn.params[3]? = some (.n (valf% «child_claim_list_mono_last» "limit_g"))
  | 1, _, _ => ml_case% cmlMap3_1 «child_claim_list_mono_last__L1_L3» cml_linked3_1
  | 2, _, _ => ml_case% cmlMap3_2 «child_claim_list_mono_last__L2_L3» cml_linked3_2
  | 3, _, _ => ml_case% cmlMap3_3 «child_claim_list_mono_last__L3_L3» cml_linked3_3
  | 4, _, _ => ml_case% cmlMap3_4 «child_claim_list_mono_last__L4_L3» cml_linked3_4
  | 5, _, _ => ml_case% cmlMap3_5 «child_claim_list_mono_last__L5_L3» cml_linked3_5
  | 6, _, _ => ml_case% cmlMap3_6 «child_claim_list_mono_last__L6_L3» cml_linked3_6
  | 7, _, _ => ml_case% cmlMap3_7 «child_claim_list_mono_last__L7_L3» cml_linked3_7
  | 8, _, _ => ml_case% cmlMap3_8 «child_claim_list_mono_last__L8_L3» cml_linked3_8
  | 9, _, _ => ml_case% cmlMap3_9 «child_claim_list_mono_last__L9_L3» cml_linked3_9
  | 10, _, _ => ml_case% cmlMap3_10 «child_claim_list_mono_last__L10_L3» cml_linked3_10
  | 11, _, _ => ml_case% cmlMap3_11 «child_claim_list_mono_last__L11_L3» cml_linked3_11
  | 12, _, _ => ml_case% cmlMap3_12 «child_claim_list_mono_last__L12_L3» cml_linked3_12
  | 13, _, _ => ml_case% cmlMap3_13 «child_claim_list_mono_last__L13_L3» cml_linked3_13
  | 14, _, _ => ml_case% cmlMap3_14 «child_claim_list_mono_last__L14_L3» cml_linked3_14
  | 15, _, _ => ml_case% cmlMap3_15 «child_claim_list_mono_last__L15_L3» cml_linked3_15
  | 16, _, _ => ml_case% cmlMap3_16 «child_claim_list_mono_last__L16_L3» cml_linked3_16
  | 0, h, _ | _ + 17, _, h => by omega

/-- **The last claims' links**: `W.monoLast` at `k`, `1 ≤ k`, is linked to `cmlRef W.cells k`, its
entry and gaps owning their names, its parameter `3` its `limit_g`. -/
theorem ml_link : ∀ W ∈ listFnsAll, ∀ k, 1 ≤ k → k < 17 → ∃ (m : Map CmName) (fn : Fn),
    coreProgram.find? (W.monoLast.getD k 0) = some fn ∧ m.check fn (cmlRef W.cells k) = true ∧
    ownersAt m
    ((mlEnt, .ent0) :: (List.range k).map fun i => (mlGap + mlStride W.cells * i, .gap i)) = true ∧
    fn.params.length = 4 ∧ fn.params[3]? =
        some (.n (valf% «child_claim_list_mono_last» "limit_g")) :=
  forall_listFnsAll ml_link5 ml_link3

/-- **The last claims' reads at an honest instance**: entry `jj`'s cells from
`[mlEnt] · Π_{i ≤ jj} [mlGap + mlStride·i]^C · g^(C jj)`, `C` the entry's cells, lie `C o` cells
into the caller's table, `o < L`, `limit_g = g^L`. -/
theorem ml_read (hW : W ∈ listFnsAll) {r : PRef} (hr : r.Ok) (hO : MonoOk W) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 17)
    (ht : I.t = .node (W.monoLast.getD k 0) σ bufs kids) :
    ∃ aP L, I.hdr.2 = ofK (addressOfIndex aP) ∧ aP + 5 < maxCells ∧
        refMem r.img (aP + 5) = gen ^ L ∧
      σ (.n (valf% «child_claim_list_mono_last» "limit_g")) = gen ^ L ∧ L < 2 ^ 33 ∧
          ∀ jj < k, ∃ o < L,
        σ (.n mlEnt) *
            ((List.range (jj + 1)).map fun i => σ (.n (mlGap + mlStride W.cells * i)) ^
              W.cells).prod *
          gen ^ (W.cells * jj) = refMem r.img (aP + 2) * gen ^ (W.cells * o) := by
  have hnc := ListFns.cells_pos W hW
  obtain ⟨m, fn, hf, hlink, hpos, -, hp3⟩ := ml_link W hW k hk1 hk
  have hmem : W.monoLast.getD k 0 ∈ W.monoLast := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by rw [ListFns.length_monoLast W hW]; omega)]
    exact List.getElem_mem _
  obtain ⟨aP, L, O, rc, mk, ⟨hh2, ha5, hm5, hL⟩, hOL, -, hpar, hRO⟩ :=
    (monoQ_all hW hO hr I hI _ σ bufs kids ht fn hf).2.1 hmem
  have hlim : σ (.n (valf% «child_claim_list_mono_last» "limit_g")) = gen ^ L := by
    have h3 := congrArg (·[3]?) hpar
    simp only [List.getElem?_map, hp3, Option.map_some, List.getElem?_cons_succ,
        List.getElem?_cons_zero,
      Option.some.injEq] at h3
    exact h3
  refine ⟨aP, L, hh2, ha5, hm5, hlim, hL, ?_⟩
  have hm := ref_memOk hr
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid hr.fs_pos hv hf
  obtain ⟨hp, hown, hsat, -⟩ := Map.check_fwd_at hlink hpos hb
  set ρ := m.rho σ
  rw [hpar] at hp
  simp only [cmlRef, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨hrcd, hrg, -, hlm, -⟩ := hp
  obtain ⟨h1, h2, -, cells, hl, hcl, -, q, hend, hrc⟩ := cmlRef_fwdAt hnc (by omega) hsat
  rw [← hrcd] at h1 h2
  obtain ⟨os, P, hlen, hat, hcvP, hPk, -, hrd⟩ := walk_reads hm hl hcl (loadHolds_unique h1 hRO.1)
    (loadHolds_unique h2 hRO.2) (by omega) (by omega) (by omega)
  rw [hcvP, word_two_pow (by omega), mul_assoc, ← pow_add, ← hrg] at hend
  obtain ⟨L', hL'b, hL', hPL⟩ :=
      monoEnd hm hat (by omega) hPk hend (by rw [← hlm] at hrc; exact hrc)
  obtain rfl : L' = L := gen_pow_inj (by omega) (by omega) hL'.symm
  intro jj hjj
  obtain ⟨o, ho, he⟩ := hrd jj hjj
  refine ⟨o, by omega, ?_⟩
  have h0 : ρ .ent0 = σ (.n mlEnt) := hown _ List.mem_cons_self
  have hprod :
      ((List.range (jj + 1)).map fun i => σ (.n (mlGap + mlStride W.cells * i)) ^ W.cells) =
      (List.range (jj + 1)).map fun i => (gapsOf ρ k).getD i 0 ^ W.cells := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < k := by have := List.mem_range.mp hi; omega
    have hg : ρ (.gap i) = σ (.n (mlGap + mlStride W.cells * i)) :=
      hown _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩))
    rw [← hg]
    simp [gapsOf, List.getD_eq_getElem?_getD, hi']
  rw [hprod, ← h0]
  exact he

end

end LeanVM.Guest.EndExec
