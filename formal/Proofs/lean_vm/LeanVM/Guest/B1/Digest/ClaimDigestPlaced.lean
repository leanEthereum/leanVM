/-
  LeanVM.Guest.B1.Digest.ClaimDigestPlaced

  `claim_list_digest` complete, placed, by a tree of honest shape, within `clB`, on a memory
  holding the claims.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.B1.Digest.ClaimDigest
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.KernelRfl

/-!
# `claim_list_digest`, placed

The body is a straight run, a branch on `n_g + 1` (the empty message's hash, or `list_split` and
`claim_list_chain`) and a straight run (`cd_body`); under a valuation it runs `cdSel0` (no claim)
or `cdSel1` (`cd_walk`). `claim_list_digest_completeAtTB`: `completeAt_selDTBRK` at the valuation of
`cdRef`'s names (`cdRho`), the chain's relation from its placed tree (`claim_list_chain_completeAtTB`), `list_split` within its static bound; the digest `[d0, d1]` is the cells', so
the empty list's node returns the empty string's digest (`clQ`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk LowDef Kid KidsDTB kidsBoundL CompleteAtDTB Returns flatCalls bufL CallsMatch)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK memL_append)

@[expose] public section

/-! ## The body -/

/-- `claim_list_digest`'s map. -/
noncomputable def cdMap : Map CdName := infer Fn.«claim_list_digest».core cdRef

noncomputable def cdPre : List Stmt := (fn% «claim_list_digest»).body.takeWhile notIte
noncomputable def cdIt : Stmt := ((fn% «claim_list_digest»).body.dropWhile notIte).headD (.ret [])
noncomputable def cdPost : List Stmt := (((fn% «claim_list_digest»).body.dropWhile notIte).drop 1).dropLast
noncomputable def cdZ : List Stmt := (iteParts cdIt).2.1
noncomputable def cdN : List Stmt := (iteParts cdIt).2.2

/-- The branch's condition, `n_g + 1`. -/
abbrev cdC : V := .n (val% «claim_list_digest» "s1#1")

theorem cd_find : coreProgram.find? fn_idx% «claim_list_digest» = some fn% «claim_list_digest» :=
  coreProgram_find?_nth (j := idx% «claim_list_digest») (f := fn% «claim_list_digest») (by kernel_rfl)

theorem cd_body : (fn% «claim_list_digest»).body = (cdPre ++ .ite cdC cdZ cdN :: cdPost) ++
    [.ret [.n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")]] := by
  kernel_rfl

theorem cd_not_loop : coreProgram.loop fn_idx% «claim_list_digest» = false := by decide +kernel

/-- The empty list's run. -/
noncomputable def cdSel0 : List Stmt := cdPre ++ .ite cdC [] [] :: (cdZ ++ cdPost)
/-- A nonempty list's run. -/
noncomputable def cdSel1 : List Stmt := cdPre ++ .ite cdC [] [] :: (cdN ++ cdPost)

private theorem cd_shape : brFlatL (cdPre ++ .ite cdC cdZ cdN :: cdPost) = true ∧ cdPre.all notIte = true ∧
    cdPost.all notIte = true ∧ cdZ.all notIte = true ∧ cdN.all notIte = true ∧ cdSel0.all notDisp = true ∧
    cdSel1.all notDisp = true := by
  decide +kernel

theorem cd_walk (σ : Val) : walk σ (fn% «claim_list_digest»).body =
    .ret ((if σ cdC = 0 then cdSel0 else cdSel1).flatMap (flEvs σ))
      [.n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")] := by
  obtain ⟨hb, h1, h2, h3, h4, d0, d1⟩ := cd_shape
  have hs : selL σ (cdPre ++ .ite cdC cdZ cdN :: cdPost) = if σ cdC = 0 then cdSel0 else cdSel1 := by
    rw [selL_append, selL_of_notIte σ _ h1, selL, selS, selL_of_notIte σ _ h2, selL_of_notIte σ _ h3,
      selL_of_notIte σ _ h4]
    unfold cdSel0 cdSel1
    split_ifs <;> simp
  have hd : ∀ t ∈ selL σ (cdPre ++ .ite cdC cdZ cdN :: cdPost), DispOk σ t := by
    rw [hs]
    split_ifs
    exacts [dispOk_of d0, dispOk_of d1]
  rw [cd_body, walk_selL_ret σ _ _ hb hd, hs]

theorem cdSel_parts : cdSel0.all Core.Stmt.flat = true ∧ cdSel1.all Core.Stmt.flat = true ∧
    cdSel0.filterMap Main.Stmt.addrS = [] ∧ cdSel1.filterMap Main.Stmt.addrS = [] ∧
    cdSel0.filterMap Main.Stmt.allocSz = [] ∧ cdSel1.filterMap Main.Stmt.allocSz = [] ∧
    cdSel0.all B1.noLoadIte = true ∧ cdSel1.all B1.noLoadIte = true ∧
    cdSel0.filterMap B1.Stmt.loadS = [] ∧ cdSel1.filterMap B1.Stmt.loadS = [] ∧
    cdSel0.filterMap Main.Stmt.callS = [] ∧
    cdSel1.filterMap Main.Stmt.callS = [(none, fn_idx% «list_split», [.n (val% «claim_list_digest» "n_g")],
        [.n (val% «claim_list_digest» "bigs"), .n (val% «claim_list_digest» "groups"),
          .n (val% «claim_list_digest» "rest")]),
      (none, fn_idx% «claim_list_chain», [.n (val% «claim_list_digest» "entries_ptr"),
          .n (val% «claim_list_digest» "n_g"), .n (val% «claim_list_digest» "bigs"),
          .n (val% «claim_list_digest» "groups"), .n (val% «claim_list_digest» "rest")],
        [.n (val% «claim_list_digest» "d0"), .n (val% «claim_list_digest» "d1")])] := by
  decide +kernel

/-! ## The valuation of the names -/

/-- A valuation of `cdRef`'s names. -/
def cdRho (e ng b g r d0 d1 tn : E) (run half : ℕ → E) : CdName → E
  | .entries => e | .ng => ng | .bigs => b | .groups => g | .rest => r | .c0 => d0 | .c1 => d1
  | .d0 => d0 | .d1 => d1 | .tn => tn | .run j => run j | .half j => half j

theorem cdσ (ρ : CdName → E) :
    cdMap.sig ρ (.n (val% «claim_list_digest» "entries_ptr")) = ρ .entries ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "n_g")) = ρ .ng ∧
    cdMap.sig ρ cdC = ρ .ng + word 1 0 ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "bigs")) = ρ .bigs ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "groups")) = ρ .groups ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "rest")) = ρ .rest ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "d0")) = ρ .c0 ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "d1")) = ρ .c1 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl⟩

/-- The returned words are the digest's names. -/
theorem cdσ_rets (ρ : CdName → E) :
    cdMap.sig ρ (.n (val% «claim_list_digest» "s3#0")) = ρ .d0 ∧
    cdMap.sig ρ (.n (val% «claim_list_digest» "s3#0[1]")) = ρ .d1 :=
  ⟨by kernel_rfl, by kernel_rfl⟩

private theorem cd_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd cdRef.body :=
  ⟨⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, trivial, trivial,
    trivial⟩, trivial, trivial⟩

/-! ## Placed -/

/-- `claim_list_digest`'s callees on `n` claims at `g^eP`, its digest `[d0, d1]`. -/
noncomputable def cdKids (Lin : Layout) (eP n : ℕ) (d0 d1 : E) : List Kid :=
  if n = 0 then [] else
    [⟨fn_idx% «list_split», true, [gen ^ n], [], Returns [gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]⟩,
      ⟨fn_idx% «claim_list_chain», true, [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)],
        Lin, Returns [d0, d1]⟩]

/-- **`claim_list_digest` is complete, placed, by a tree of honest shape, within `clB`**: `n < 2^23`
claims in the slots from `g^eP` among the caller's words, their digest `[d0, d1]`. -/
theorem claim_list_digest_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP n : ℕ}
    {cells : List E} (hn : n < 2 ^ 23) (hl : cells.length = claimCells * n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hLe : ∀ rd, MemL rd Lin → SlotsAt rd (gen ^ eP) cells)
    {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»))
    (hL1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»))
    (hT : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»))
    {d0 d1 : E}
    (hd : [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 (Keccak.cellsBytes cells))) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» Lin [gen ^ eP, gen ^ n] (Returns [d0, d1])
      (Budget.NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n))
      (clB fs SB SK n) := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  obtain ⟨f0, f1, a0, a1, b0, b1, l0, l1, o0, o1, c0', c1'⟩ := cdSel_parts
  have hsel : ∀ σ : Val, (σ cdC = 0 ↔ n = 0) →
      (if σ cdC = 0 then cdSel0 else cdSel1) = if n = 0 then cdSel0 else cdSel1 := by
    intro σ h; simp only [h]
  have key := completeAt_selDTBRK (fs := fs) (cert := cert) cd_find cd_not_loop 23 Lin [gen ^ eP, gen ^ n]
    [d0, d1] (pre := if n = 0 then cdSel0 else cdSel1)
    (vs := [.n (val% «claim_list_digest» "s3#0"), .n (val% «claim_list_digest» "s3#0[1]")])
    (by split_ifs <;> assumption) (by split_ifs <;> assumption) [] (fun _ => []) (fun _ => List.Forall₂.nil)
    (fun _ => cdKids Lin eP n d0 d1) (fun _ σ => clQ n σ ∧ flatCalls (if n = 0 then cdSel0 else cdSel1) σ = clCalls n σ)
    (fun _ => clTs n) [SB fn_idx% «list_split», chB fs SB SK n] (kidsBoundL fs (cdKids Lin eP n d0 d1)
      [SB fn_idx% «list_split», chB fs SB SK n])
    (fun _ => by
      unfold cdKids; split_ifs with h0
      · trivial
      · refine ⟨fun _ => B1.CompleteAtDTB.toR ?_, fun _ => B1.CompleteAtDTB.toR ?_, trivial⟩
        · have := list_split_completeAtDTB (fs := fs) (cert := cert) (κ := 23) (a := bigsOf n) (b := groupsOf n)
            (c := n % claimGroup) (by decide) (by simp only [bigsOf, bigFramesCap]; omega)
            (by simp only [groupsOf, bigGroups]; omega) (by simp only [claimGroup]; omega) hLS
          rwa [← hn'] at this
        · rw [hd]
          exact claim_list_chain_completeAtTB fs cert (by omega) hn hl hcs hLe hL0 hL1 hT)
    (fun _ => le_rfl) (fun _ _ => by unfold cdKids; split_ifs <;> simp [clTs])
    (fun _ k hk _ i hi => by
      unfold cdKids at hk; split_ifs at hk
      · simp at hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · obtain ⟨q, hq, -⟩ := hi; simp at hq
        · exact Or.inl hi)
    (fun _ rd _ hLin k hk => by
      unfold cdKids at hk; split_ifs at hk
      · simp at hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · intro q hq; simp at hq
        · exact hLin)
    ?_
  · refine CompleteAtDTB.mono (key.toDTB fun rd t h => ?_) ?_ (fun _ h => h)
    · obtain ⟨σ, ks, rfl, ⟨hQ, hc⟩, hw, hlen, hk⟩ := h
      exact ⟨σ, ks, rfl, hQ, fun fn es vs hf hw' => (hw fn es vs hf hw').trans hc, hc ▸ hlen, hc ▸ hk⟩
    · unfold cdKids clB; split_ifs <;> simp [kidsBoundL]
  intro fp outs ho rd hlow _ hLin hKF
  obtain ⟨tn, htn⟩ : ∃ t, LoadHolds rd (gen ^ n) 0 t := by
    rw [gen_pow_eq_ofK]; exact memOK_load hlow hn
  -- the names' words, by branch
  obtain ⟨run, half, b, g, r, hz, hnz, hsp⟩ : ∃ (run half : ℕ → E) (b g r : E), (n = 0 → b = 0 ∧ g = 0 ∧ r = 0) ∧
      (n ≠ 0 → b = gen ^ bigsOf n ∧ g = gen ^ groupsOf n ∧ r = gen ^ (n % claimGroup)) ∧
      (n = 0 → Cmd.SatList rd (cdRho (gen ^ eP) (gen ^ n) b g r d0 d1 tn run half)
        (sponge (fun j => .v (.run j)) (fun j => .v (.half j)) [] 0 [.v .d0, .v .d1])) := by
    by_cases h0 : n = 0
    · obtain ⟨f, w, hf'⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (CdName.run j))
        (sp := fun j => .v (CdName.half j)) (msg := []) (out := [.v .d0, .v .d1]) rfl (by simp) rfl
        (HashR.honest [] (by simp))
      have hc0 : cells = [] := List.eq_nil_of_length_eq_zero (by rw [hl, h0, Nat.mul_zero])
      exact ⟨f, w, 0, 0, 0, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h0 h, fun _ => hf' _ rfl
        (by rw [hc0] at hd; simp only [List.map_cons, List.map_nil, Tm.eval, cdRho]; rw [hd])
        (fun _ => rfl) fun _ => rfl⟩
    · exact ⟨fun _ => 0, fun _ => 0, _, _, _, fun h => absurd h h0, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h h0⟩
  set ρ := cdRho (gen ^ eP) (gen ^ n) b g r d0 d1 tn run half with hρ
  obtain ⟨s0, s1, s3, s10, s11, s12, s13, s14⟩ := cdσ ρ
  obtain ⟨r0, r1⟩ := cdσ_rets ρ
  simp only [hρ, cdRho] at s0 s1 s3 s10 s11 s12 s13 s14 r0 r1
  set σ := cdMap.sig ρ with hσ
  have hC : σ cdC = 0 ↔ n = 0 := by rw [s3, word_one]; exact gen_add_one_eq_zero (by omega)
  obtain ⟨-, -, -, -, -, d0', d1'⟩ := cd_shape
  have hfc : flatCalls (if n = 0 then cdSel0 else cdSel1) σ = clCalls n σ := by
    unfold flatCalls clCalls
    split_ifs with h0
    · rw [filterMap_callSF _ d0', c0']; rfl
    · rw [filterMap_callSF _ d1', c1']; rfl
  have hcm : CallsMatch σ (flatCalls (if n = 0 then cdSel0 else cdSel1) σ) (cdKids Lin eP n d0 d1) outs := by
    rw [hfc]
    by_cases h0 : n = 0
    · simp only [cdKids, clCalls, h0, ↓reduceIte] at ho ⊢
      match outs, ho with
      | [], _ => trivial
    · obtain ⟨hb, hg, hr⟩ := hnz h0
      simp only [cdKids, clCalls, h0, ↓reduceIte] at ho ⊢
      match outs, ho with
      | [o1, o2], ⟨h1, h2, _⟩ =>
        refine ⟨rfl, rfl, fun _ => ⟨by simp [s1], ?_⟩, rfl, rfl, fun _ => ⟨by simp [s0, s1, s10, s11, s12, hb, hg, hr],
          ?_⟩, trivial⟩
        · rw [(h1 rfl).1]; simp [s10, s11, s12, hb, hg, hr]
        · rw [(h2 rfl).1]; simp [s13, s14]
  -- the chain's relation, from its placed tree
  have hRel : n ≠ 0 → coreProgram.Rel rd fn_idx% «claim_list_chain» [gen ^ eP, gen ^ n, b, g, r] [d0, d1] := by
    intro h0
    obtain ⟨hb, hg, hr⟩ := hnz h0
    obtain ⟨R, Dacc, Dk, b', N', hk⟩ := hKF σ hcm
    rw [hfc] at hk
    simp only [clCalls, h0, ↓reduceIte] at hk
    obtain ⟨m1, n1, Rk1, Dk1, -, -, -, m2, n2, Rk2, Dk2, -, -, h2, -⟩ := hk
    obtain ⟨t, ⟨htn, hv, -⟩, -⟩ := h2
    have := Tree.Valid.rel t hv
    simp only [List.map_cons, List.map_nil, s0, s1, s10, s11, s12, s13, s14, htn] at this
    exact this
  have hsat : Cmd.SatList rd ρ cdRef.body := by
    by_cases h0 : n = 0
    · subst h0
      refine ⟨⟨?_, fun _ => hsp rfl, fun h => ?_⟩, htn, trivial⟩
      · show IsInK (gen ^ 0 + word 1 0); rw [word_one]; exact gen_isInK_one 0
      · exact absurd (show gen ^ 0 + word 1 0 = 0 by rw [pow_zero, word_one]; exact e_add_eq_zero_iff.mpr rfl) h
    · obtain ⟨hb, hg, hr⟩ := hnz h0
      refine ⟨⟨?_, fun h => ?_, fun _ => ⟨?_, hRel h0, rfl, rfl, trivial⟩⟩, htn, trivial⟩
      · show IsInK (gen ^ n + word 1 0); rw [word_one]; exact gen_isInK_one n
      · change gen ^ n + word 1 0 = 0 at h
        rw [word_one] at h
        exact absurd ((gen_add_one_eq_zero (by omega)).mp h) h0
      · show coreProgram.Rel rd fn_idx% «list_split» [gen ^ n] [b, g, r]
        rw [hb, hg, hr]
        exact list_split_complete' rd (fun i hi => hlow i (by omega)) _ _ ⟨bigsOf n,
          by simp only [bigsOf, bigFramesCap]; omega, groupsOf n, by simp only [groupsOf, bigGroups]; omega,
          n % claimGroup, by simp only [claimGroup]; omega, by show gen ^ n = _; rw [← hn'], rfl⟩
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (m := cdMap) (pos := []) (kret := fun x => x = [d0, d1])
    (cd_linked : cdMap.checkC Fn.«claim_list_digest».core cdRef = true) rfl hsat rfl (cd_callsOk rd)
  refine ⟨σ, hp, by rw [cd_walk, hsel σ hC], hh, by split_ifs <;> simp [b0, b1],
    by split_ifs <;> simp [b0, b1, bases], hcm, ?_, ⟨⟨s1, fun h => ?_, fun h => ?_⟩, hfc⟩⟩
  · rw [B1.flatMap_loadsEv σ _ (by split_ifs <;> assumption)]
    split_ifs <;> simp [o0, o1]
  · obtain ⟨hb, hg, hr⟩ := hnz h
    exact ⟨s10.trans hb, s11.trans hg, s12.trans hr⟩
  · have h0 : n = 0 := by
      rw [s1, ← pow_zero gen] at h
      exact gen_pow_inj (lt_trans hn (by decide)) (by decide) h
    rw [r0, r1, hd, List.eq_nil_of_length_eq_zero (by rw [hl, h0, Nat.mul_zero] : cells.length = 0)]
    rfl

end
end LeanVM.Guest.B1.Digest
