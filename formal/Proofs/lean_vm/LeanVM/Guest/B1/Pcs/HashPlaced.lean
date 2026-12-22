/-
  LeanVM.Guest.B1.Pcs.HashPlaced

  `pcs_keccak` and `pcs_shake` complete, placed, with their tails: a claim's and a statement's
  hashes on the message's cells.
-/

module

public import LeanVM.Guest.B1.Pcs.AbsorbPlaced
public import LeanVM.Guest.B1.Pcs.HashFns
public import LeanVM.Guest.B1.Pcs.TaggedHash
public import LeanVM.Guest.B1.Pcs.RoundsPlaced
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_keccak»
import LeanVM.Guest.Data.ValNames.«pcs_shake»
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `pcs_keccak` and `pcs_shake`, placed

A hash calls `pcs_absorb`, range checks its selector and dispatches on it to a tail. The tail reads
the record `pcs_absorb` returns, in `pcs_absorb`'s own chain, and the message's cells after the
pairs. So the tail's words are the caller's and the chain that `pcs_absorb` returns as its output
layout (`pcs_absorb_completeAt`), at `pcs_absorb`'s frame pointer.

The tails place nothing: they are complete placed from their relations
(`pcs_keccak_tail_completeAt`, `pcs_shake_tail_completeAt`), one statement for the eighteen
specializations of each.

* `HashBody`, `hash_completeAt`: a body of the form of `pcs_keccak`'s and `pcs_shake`'s, and its
  placed completeness from its honest valuation and its tail's.
* **`pcs_keccak_placed`**, **`pcs_shake_placed`**: the two hashes as leaves of the shapes
  (`PlacedAt`), on the message's cells at `g^msgE` among the caller's words. The primed forms take
  the cells as a read on every memory holding the caller's words.
* `pcs_keccak_counter_placed`, `pcs_shake_sponge_placed`: the same on cells that hold a message,
  with the pads after it, returning the cells of Keccak-256's and SHAKE256's states.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Count LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {rd : Reader}

/-! ## The tails -/

/-- The tails place nothing. -/
theorem ktail_pure : coreProgram.PureIn ktailFns := Tables.pureIn_of_pureInB (by decide +kernel)

@[inherit_doc ktail_pure]
theorem stail_pure : coreProgram.PureIn stailFns := Tables.pureIn_of_pureInB (by decide +kernel)

/-- The tails are exact on every valid tree. -/
theorem tails_exactOk : ∀ g ∈ ktailFns ++ stailFns, ExactOk g := by
  have h : ((ktailFns.all fun g ↦ exactCallee (idx% «pcs_keccak») g) &&
      stailFns.all fun g ↦ exactCallee (idx% «pcs_shake») g) = true := by decide +kernel
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact .free (exactFreeG_of_callee (h.1 g hg))
  · exact .free (exactFreeG_of_callee (h.2 g hg))

theorem ktail_mem {s : ℕ} (hs : s < pcsTails) : ktailFns.getD s 0 ∈ ktailFns := by
  rw [List.getD_eq_getElem _ _ (show s < ktailFns.length from hs)]
  exact List.getElem_mem _

theorem stail_mem {s : ℕ} (hs : s < pcsTails) : stailFns.getD s 0 ∈ stailFns := by
  rw [List.getD_eq_getElem _ _ (show s < stailFns.length from hs)]
  exact List.getElem_mem _

/-- **`pcs_keccak_tail` is complete, placed**, at every specialization: a record holding `S` at
`g^stE` and the cells after the pairs at `g^blkE` among the caller's words. -/
theorem pcs_keccak_tail_completeAt (κ : ℕ) {s : ℕ} (hs : s < pcsTails) {Lin : Layout}
    {stE blkE : ℕ} {S : KeccakState} {cells : List E} {pad0 pad1 : E}
    (hl : cells.length = tailOff (tailOdd s) + tailJ s + 1)
    (ht0 : TailTops cells (tailJ s) (tailOdd s) pad0)
    (ht1 : TailTops cells (tailJ s) (tailOdd s) pad1)
    (hmem : ∀ rd, MemL rd Lin → RecState rd (gen ^ stE) S ∧ ReadsAt rd (gen ^ blkE) cells) :
    CompleteAtFBT B2C.fs B2C.cert κ (ktailFns.getD s 0) (fun _ ↦ Lin)
      [gen ^ stE, gen ^ blkE, pad0, pad1]
      (fun _ ↦ Returns [cellN (tailState S cells (tailJ s) (tailOdd s) pad0) false 0,
        cellN (tailState S cells (tailJ s) (tailOdd s) pad0) false 1,
        cellN (tailState S cells (tailJ s) (tailOdd s) pad1) false 0])
      exT (tailWords ktailFns) :=
  CompleteAtDTB.toFBTE (tails_exactOk _ (List.mem_append_left _ (ktail_mem hs)))
    (completeAt_of_rel_pureBat ktail_pure (ktail_mem hs) (fun rd hL ↦
      (pcs_keccak_tail_iff hs (hmem rd hL).1 _).mpr ⟨cells, hl, (hmem rd hL).2, ht0, ht1, rfl⟩) κ
      fun _ _ hn hv hb ↦ tail_total_le (fun _ hg ↦ List.mem_append_left _ hg)
        (show s < ktailFns.length from hs) hn hv hb).toDTB

/-- **`pcs_shake_tail` is complete, placed**, at every specialization. -/
theorem pcs_shake_tail_completeAt (κ : ℕ) {s : ℕ} (hs : s < pcsTails) {Lin : Layout}
    {stE blkE : ℕ} {S : KeccakState} {cells : List E} {pad : E}
    (hl : cells.length = tailOff (tailOdd s) + tailJ s + 1)
    (ht : TailTops cells (tailJ s) (tailOdd s) pad)
    (hmem : ∀ rd, MemL rd Lin → RecState rd (gen ^ stE) S ∧ ReadsAt rd (gen ^ blkE) cells) :
    CompleteAtFBT B2C.fs B2C.cert κ (stailFns.getD s 0) (fun _ ↦ Lin) [gen ^ stE, gen ^ blkE, pad]
      (fun _ ↦ Returns [cellN (tailState S cells (tailJ s) (tailOdd s) pad) false 0,
        cellN (tailState S cells (tailJ s) (tailOdd s) pad) false 1,
        cellN (tailState S cells (tailJ s) (tailOdd s) pad) false 2])
      exT (tailWords stailFns) :=
  CompleteAtDTB.toFBTE (tails_exactOk _ (List.mem_append_right _ (stail_mem hs)))
    (completeAt_of_rel_pureBat stail_pure (stail_mem hs) (fun rd hL ↦
      (pcs_shake_tail_iff hs (hmem rd hL).1 _).mpr ⟨cells, hl, (hmem rd hL).2, ht, rfl⟩) κ
      fun _ _ hn hv hb ↦ tail_total_le (fun _ hg ↦ List.mem_append_right _ hg)
        (show s < stailFns.length from hs) hn hv hb).toDTB

/-! ## A hash's body -/

/-- **A body of the form of a hash's**: a flat run that places and loads nothing, with one
dispatch, on `vsel` to `tails`, after the call of `pcs_absorb`, and no other call. -/
structure HashBody (f : FnId) (fn : Fn) (tails : List FnId) (pre : List Stmt) (vs : List V) where
  find : coreProgram.find? f = some fn
  notLoop : coreProgram.loop f = false
  body : fn.body = pre ⧺ [.ret vs]
  flat : pre.all Core.Stmt.flat = true
  noLoadIte : pre.all B1.noLoadIte = true
  addrs : pre.filterMap Main.Stmt.addrS = []
  alloc : pre.filterMap Main.Stmt.allocSz = []
  loads : pre.filterMap B1.Stmt.loadS = []
  pin : Stmt.blockNextOk isComputed pinsInverse fn.body = true
  /-- The statements before the dispatch and after it. -/
  A : List Stmt
  B : List Stmt
  vsel : V
  vmsg : V
  vpg : V
  vst : V
  vblk : V
  targs : List V
  trets : List V
  split : pre = A ++ .dispatch vsel tails targs trets :: B
  ndA : A.all notDisp = true
  ndB : B.all notDisp = true
  callsA : A.filterMap Main.Stmt.callS = [(none, fn_idx% «pcs_absorb», [vmsg, vpg], [vst, vblk])]
  callsB : B.filterMap Main.Stmt.callS = []

/-- The words of `pcs_absorb` at `p` pairs. -/
noncomputable def absorbB (p : ℕ) : ℕ :=
  B2C.fs fn_idx% «pcs_absorb» + pcsChainCells +
    (p * absorbIter + B2C.fs fn_idx% «pcs_absorb_loop0»)

/-- A hash's callees: `pcs_absorb` on the pairs' cells, then the tail `s` on the record and the
cells after the pairs, its words the caller's and the chain `pcs_absorb` returns. -/
noncomputable def hashKids (tails : List FnId) (p s : ℕ) (cells : List E) (msgE : ℕ)
    (Lin : Layout) (pads d : List E) : List KidG :=
  [⟨fn_idx% «pcs_absorb», true, fun _ ↦ [gen ^ msgE, gen ^ p], fun _ ↦ Lin,
      fun ps rets Lout ↦
        rets = [gen ^ (ps.getLastD 0 + B2C.fs fn_idx% «pcs_absorb» + keccakState * p),
          gen ^ (msgE + pairCells * p)] ∧
        Lout = [(ps.getLastD 0 + B2C.fs fn_idx% «pcs_absorb»,
          absorbChain (cells.take (pairCells * p)) (p + 1))]⟩,
    ⟨tails.getD s 0, true,
      fun ps ↦ gen ^ (ps.headD 0 + B2C.fs fn_idx% «pcs_absorb» + keccakState * p) ::
        gen ^ (msgE + pairCells * p) :: pads,
      fun ps ↦ Lin ++ [(ps.dropLast.headD 0 + B2C.fs fn_idx% «pcs_absorb»,
        absorbChain (cells.take (pairCells * p)) (p + 1))],
      fun _ ↦ Returns d⟩]

private theorem getLastD_concat (ps : List ℕ) (q : ℕ) : (ps ++ [q]).getLastD 0 = q := by
  simp [List.getLastD_eq_getLast?]

private theorem list2_eq {a b a' b' : E} (h1 : a = a') (h2 : b = b') : [a, b] = [a', b'] := by
  rw [h1, h2]

private theorem list3_eq {a b c a' b' c' : E} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    [a, b, c] = [a', b', c'] := by
  rw [h1, h2, h3]

private theorem list4_eq {a b c d a' b' c' d' : E} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : [a, b, c, d] = [a', b', c', d'] := by
  rw [h1, h2, h3, h4]

/-- **The frames a run with one dispatch sets up**: its calls before the dispatch, the dispatch's
callee at its selector's exponent, its calls after. -/
theorem flatCalls_dispatch {σ : Val} {A B : List Stmt} {x : V} {fs : List FnId}
    {args rets : List V} (hA : A.all notDisp = true) (hB : B.all notDisp = true) :
    flatCalls (A ++ .dispatch x fs args rets :: B) σ =
      (A.filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
        ⟨fs.getD (logG (σ x)) 0, args, rets, true⟩ ::
          (B.filterMap Main.Stmt.callS).map (Main.mkCall σ) := by
  unfold flatCalls
  rw [List.filterMap_append, List.filterMap_cons, filterMap_callSF _ hA, filterMap_callSF _ hB]
  simp only [Core.Stmt.callSF, List.map_append, List.map_cons, Main.mkCall]

/-- **A hash is complete, placed at its frame pointer**, by an exact tree: at `p` pairs and the
tail `s`, on the message's cells at `g^msgE` among the caller's words, from its honest valuation on
a memory holding the cells and `pcs_absorb`'s chain (`hval`) and its tail's completeness
(`htail`). -/
theorem hash_completeAt {f : FnId} {fn : Fn} {tails : List FnId} {pre : List Stmt} {vs : List V}
    (H : HashBody f fn tails pre vs) (htl : tails.length = pcsTails) {p s : ℕ}
    (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails) {cells : List E}
    (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {msgE : ℕ} {Lin : Layout}
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) (pads d : List E)
    (htail : ∀ (Lin' : Layout) (c : ℕ),
      (∀ rd, MemL rd Lin' → RecState rd (gen ^ (c + keccakState * p))
          (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (pairCells * p)))) ∧
        ReadsAt rd (gen ^ (msgE + pairCells * p)) (cells.drop (pairCells * p))) →
      CompleteAtFBT B2C.fs B2C.cert 16 (tails.getD s 0) (fun _ ↦ Lin')
        (gen ^ (c + keccakState * p) :: gen ^ (msgE + pairCells * p) :: pads) (fun _ ↦ Returns d)
        exT (tailWords tails))
    (hval : ∀ rd c, LowDef 16 rd → ReadsAt rd (gen ^ msgE) cells →
      ReadsAt rd (gen ^ c) (absorbChain (cells.take (pairCells * p)) (p + 1)) →
      ∃ σ : Val, fn.params.map σ = gen ^ msgE :: gen ^ p :: gen ^ s :: pads ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r ↦ r = d) ∧
        σ H.vsel = gen ^ s ∧ [H.vmsg, H.vpg].map σ = [gen ^ msgE, gen ^ p] ∧
        [H.vst, H.vblk].map σ = [gen ^ (c + keccakState * p), gen ^ (msgE + pairCells * p)] ∧
        H.targs.map σ = gen ^ (c + keccakState * p) :: gen ^ (msgE + pairCells * p) :: pads ∧
        H.trets.map σ = d) :
    CompleteAtFBT B2C.fs B2C.cert 16 f (fun _ ↦ Lin) (gen ^ msgE :: gen ^ p :: gen ^ s :: pads)
      (fun _ ↦ Returns d) exT (B2C.fs f + (absorbB p + tailWords tails)) := by
  have hl1 : (cells.take (pairCells * p)).length = pairCells * p := by
    rw [List.length_take, hl]; omega
  have hsplit : ∀ rd, ReadsAt rd (gen ^ msgE) cells →
      ReadsAt rd (gen ^ msgE) (cells.take (pairCells * p)) ∧
        ReadsAt rd (gen ^ (msgE + pairCells * p)) (cells.drop (pairCells * p)) := fun rd h ↦ by
    have h' :
        ReadsAt rd (gen ^ msgE) (cells.take (pairCells * p) ++ cells.drop (pairCells * p)) := by
      rwa [List.take_append_drop]
    obtain ⟨h1, h2⟩ := readsAt_append.mp h'
    rw [hl1, ← pow_add] at h2
    exact ⟨h1, h2⟩
  have key := completeAt_flatGRBE (fs := B2C.fs) (cert := B2C.cert) H.find H.notLoop 16
    (fun _ ↦ Lin) (gen ^ msgE :: gen ^ p :: gen ^ s :: pads) H.body H.flat H.noLoadIte []
    (fun _ _ ↦ []) (fun _ _ ↦ List.Forall₂.nil) (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ List.Pairwise.nil)
    (fun _ _ ↦ d) (fun _ ↦ Returns d) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ ↦ hashKids tails p s cells msgE Lin pads d) [absorbB p, tailWords tails]
    (absorbB p + tailWords tails)
    (fun fp ↦ ⟨fun _ ps ↦ ?_, fun _ ps ↦ ?_, trivial⟩)
    (fun fp ↦ by simp [hashKids, kidsGBound]) ?_
  · simpa only [List.sum_nil, Nat.add_zero] using key
  · -- `pcs_absorb`
    simp only [getLastD_concat]
    exact pcs_absorb_completeAt hp hl1 htop fun rd hL ↦ (hsplit rd (hmsg rd hL)).1
  · -- the tail
    simp only [List.dropLast_concat]
    refine htail _ _ fun rd hL ↦ ⟨?_, (hsplit rd (hmsg rd (Main.memL_append.mp hL).1)).2⟩
    have := absorbChain_rec (q := p)
      (Da.reads_of_memL (Main.memL_append.mp hL).2 (List.mem_singleton_self _)) (by omega)
    rwa [← pow_add] at this
  -- the honest valuation
  intro fp fps outs hlf _ ho rd hlow _ _ hLin hto
  obtain ⟨p1, p2, rfl⟩ : ∃ a b, fps = [a, b] := by
    rcases fps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [hashKids] at hlf
    exact ⟨a, b, rfl⟩
  obtain ⟨o1, o2, rfl⟩ : ∃ a b, outs = [a, b] := by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    all_goals first | exact ⟨a, b, rfl⟩ | exact (show False from ho).elim |
      exact (show _ ∧ False from ho).2.elim | exact (show _ ∧ _ ∧ False from ho).2.2.elim
  set c := p1 + B2C.fs fn_idx% «pcs_absorb» with hc
  obtain ⟨ho1, ho2, -⟩ : (true = true → o1.1 = [gen ^ (c + keccakState * p),
        gen ^ (msgE + pairCells * p)] ∧
      o1.2 = [(c, absorbChain (cells.take (pairCells * p)) (p + 1))]) ∧
      (true = true → o2.1 = d ∧ o2.2 = []) ∧ True := ho
  have hto' : MemL rd ((if (true : Bool) = true then o1.2 else []) ++
      ((if (true : Bool) = true then o2.2 else []) ++ [])) := hto
  simp only [↓reduceIte, (ho1 rfl).2] at hto'
  have hz : ReadsAt rd (gen ^ c) (absorbChain (cells.take (pairCells * p)) (p + 1)) :=
    Da.reads_of_memL hto' (List.mem_append_left _ (List.mem_singleton_self _))
  have hrd := hmsg rd hLin
  obtain ⟨σ, hp', hh, sSel, sA, sR, sT, sD⟩ := hval rd c hlow hrd hz
  have hso : s < 2 ^ 64 - 1 := lt_of_lt_of_le hs (by decide)
  have hdo : ∀ t ∈ pre, DispOk σ t := by
    intro t ht
    rw [H.split] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact dispOk_of H.ndA t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨s, by rw [htl]; exact hs, hso, by rw [sSel, gen_pow_eq_ofK]⟩
      · exact dispOk_of H.ndB t ht
  have hfc : flatCalls pre σ = [⟨fn_idx% «pcs_absorb», [H.vmsg, H.vpg], [H.vst, H.vblk], true⟩,
      ⟨tails.getD s 0, H.targs, H.trets, true⟩] := by
    have h := flatCalls_dispatch (σ := σ) (x := H.vsel) (fs := tails) (args := H.targs)
      (rets := H.trets) H.ndA H.ndB
    rw [← H.split, H.callsA, H.callsB, sSel, logG_gen_pow hso] at h
    exact h
  refine ⟨?_, ⟨fun _ i hi ↦ Or.inl (Or.inl hi), fun _ i hi ↦ ?_, trivial⟩, σ, hp', hdo,
    holdsList_mono (fun _ _ _ _ ↦ trivial) _ (fun h ↦ h) (fun _ h ↦ h) hh, ?_, ?_, ?_, ?_, ?_, ?_,
    flat_exact H.find H.body H.flat H.pin hdo hh⟩
  · -- the callees' words
    intro q hq
    simp only [hashKids, atAllG, Kid.lins, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.cons_append, List.dropLast_cons_cons, List.dropLast_singleton,
          List.headD_cons,
      List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq | rfl
    · exact hLin q hq
    · exact hLin q hq
    · exact hto' _ (List.mem_append_left _ (List.mem_singleton_self _))
  · -- the tail reads the caller's words and `pcs_absorb`'s chain
    obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [List.nil_append, List.cons_append, List.dropLast_cons_cons,
      List.dropLast_singleton, List.headD_cons, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact Or.inl (Or.inl ⟨q, hq, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨rfl, _, by rw [(ho1 rfl).2]; exact List.mem_singleton_self _, h1, h2⟩)
  · rw [H.alloc]; rfl
  · rw [H.alloc]; rfl
  · rw [H.addrs]; exact fun q hq ↦ absurd hq List.not_mem_nil
  · rintro i ⟨q, hq, -⟩; exact absurd hq List.not_mem_nil
  · rw [hfc]
    exact ⟨rfl, rfl, fun _ ↦ ⟨sA, sR.trans (ho1 rfl).1.symm⟩, rfl, rfl,
      fun _ ↦ ⟨sT, sD.trans (ho2 rfl).1.symm⟩, trivial⟩
  · rw [H.loads]; exact fun q hq ↦ absurd hq List.not_mem_nil

/-! ## `pcs_keccak` -/

/-- `pcs_keccak`'s statements before its `ret`. -/
noncomputable def khPre : List Stmt := (fn% «pcs_keccak»).body.dropLast

/-- **`pcs_keccak`'s body is a hash's.** -/
noncomputable def kh_body : HashBody fn_idx% «pcs_keccak» (fn% «pcs_keccak») ktailFns khPre
    [.n (val% «pcs_keccak» "s3#0"), .n (val% «pcs_keccak» "s3#0[1]"),
      .n (val% «pcs_keccak» "s3#0[2]")] where
  find := find% «pcs_keccak»
  notLoop := by decide +kernel
  body := by kernel_rfl
  flat := by decide +kernel
  noLoadIte := by decide +kernel
  addrs := by decide +kernel
  alloc := by decide +kernel
  loads := by decide +kernel
  pin := by decide +kernel
  A := khPre.take 3
  B := khPre.drop 4
  vsel := .n (val% «pcs_keccak» "sel")
  vmsg := .n (val% «pcs_keccak» "msg")
  vpg := .n (val% «pcs_keccak» "pairs_g")
  vst := .n (val% «pcs_keccak» "st")
  vblk := .n (val% «pcs_keccak» "blk")
  targs := [.n (val% «pcs_keccak» "st"), .n (val% «pcs_keccak» "blk"),
    .n (val% «pcs_keccak» "pad0"), .n (val% «pcs_keccak» "pad1")]
  trets := [.n (val% «pcs_keccak» "d0"), .n (val% «pcs_keccak» "d1"),
    .n (val% «pcs_keccak» "d2")]
  split := by kernel_rfl
  ndA := by decide +kernel
  ndB := by decide +kernel
  callsA := by decide +kernel
  callsB := by decide +kernel

/-- **The core values at a valuation of `khRef`'s names.** -/
theorem khσ (ρ : KhName → E) :
    khMap.sig ρ (.n (val% «pcs_keccak» "sel")) = ρ .sel ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "msg")) = ρ .msg ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "pairs_g")) = ρ .pg ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "st")) = ρ .st ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "blk")) = ρ .blk ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "pad0")) = ρ .pad0 ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "pad1")) = ρ .pad1 ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "d0")) = ρ .d0 ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "d1")) = ρ .d1 ∧
    khMap.sig ρ (.n (val% «pcs_keccak» "d2")) = ρ .d2 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- **`pcs_keccak` is complete, placed**, by a tree that pops nothing and is exact: at `p` pairs
and the tail `s`, on the message's cells at `g^msgE`, read on every memory holding the caller's
words. -/
theorem pcs_keccak_completeAt {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad0 pad1 : E}
    (ht0 : HashTops cells p s pad0) (ht1 : HashTops cells p s pad1) {msgE : ℕ} {Lin : Layout}
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) :
    CompleteAtFBT B2C.fs B2C.cert 16 fn_idx% «pcs_keccak» (fun _ ↦ Lin)
      [gen ^ msgE, gen ^ p, gen ^ s, pad0, pad1]
      (fun _ ↦ Returns [cellN (hashState cells p s pad0) false 0,
        cellN (hashState cells p s pad0) false 1, cellN (hashState cells p s pad1) false 0])
      exT (B2C.fs fn_idx% «pcs_keccak» + (absorbB p + tailWords ktailFns)) := by
  have hl2 : (cells.drop (pairCells * p)).length = tailOff (tailOdd s) + tailJ s + 1 := by
    rw [List.length_drop, hl]; omega
  have hl1 : (cells.take (pairCells * p)).length = pairCells * p := by
    rw [List.length_take, hl]; omega
  refine hash_completeAt kh_body rfl hp hs hl htop hmsg [pad0, pad1] _
    (fun Lin' c hmem ↦ pcs_keccak_tail_completeAt 16 hs hl2 ht0 ht1 hmem) fun rd c hlow hrd hz ↦ ?_
  have hsplit : ReadsAt rd (gen ^ msgE)
      (cells.take (pairCells * p) ++ cells.drop (pairCells * p)) := by
    rwa [List.take_append_drop]
  obtain ⟨hr1, hr2⟩ := readsAt_append.mp hsplit
  rw [hl1, ← pow_add] at hr2
  have hS : RecState rd (gen ^ (c + keccakState * p))
      (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (pairCells * p)))) := by
    have := absorbChain_rec (q := p) hz (by omega)
    rwa [← pow_add] at this
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := range_of_lowDef hlow (Nat.le_of_lt_succ hs) (by decide)
  set d0 := cellN (hashState cells p s pad0) false 0
  set d1 := cellN (hashState cells p s pad0) false 1
  set d2 := cellN (hashState cells p s pad1) false 0
  set ρ := khVal (gen ^ msgE) (gen ^ p) (gen ^ s) pad0 pad1 (gen ^ (c + keccakState * p))
    (gen ^ (msgE + pairCells * p)) y t1 t2 d0 d1 d2 with hρ
  have hsat : Cmd.SatList rd ρ (khRef fn_idx% «pcs_absorb» ktailFns coreR).body := by
    rw [khRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff]
    refine ⟨⟨absorb_rel_of_chain hlow hp hl1 hr1 htop hz, h1, h2, h3⟩,
      ⟨s, hs, rfl, ?_⟩, trivial⟩
    rw [show ktailFns[s]'hs = ktailFns.getD s 0 from (List.getD_eq_getElem ktailFns 0 hs).symm]
    exact (pcs_keccak_tail_iff hs hS _).mpr ⟨_, hl2, hr2, ht0, ht1, rfl⟩
  obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := khMap) (pos := [])
    (kret := fun r ↦ r = [d0, d1, d2]) kh_linked rfl hsat rfl
    (hash_callsOk (R := coreR) (fun _ _ _ ↦ Iff.rfl) _ _ _)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := khσ ρ
  exact ⟨khMap.sig ρ, hp', hh, s0, list2_eq s1 s2, list2_eq s3 s4, list4_eq s3 s4 s5 s6,
    list3_eq s7 s8 s9⟩

/-! ## `pcs_shake` -/

/-- `pcs_shake`'s statements before its `ret`. -/
noncomputable def shPre : List Stmt := (fn% «pcs_shake»).body.dropLast

/-- **`pcs_shake`'s body is a hash's.** -/
noncomputable def sh_body : HashBody fn_idx% «pcs_shake» (fn% «pcs_shake») stailFns shPre
    [.n (val% «pcs_shake» "s3#0"), .n (val% «pcs_shake» "s3#0[1]"),
      .n (val% «pcs_shake» "s3#0[2]")] where
  find := find% «pcs_shake»
  notLoop := by decide +kernel
  body := by kernel_rfl
  flat := by decide +kernel
  noLoadIte := by decide +kernel
  addrs := by decide +kernel
  alloc := by decide +kernel
  loads := by decide +kernel
  pin := by decide +kernel
  A := shPre.take 3
  B := shPre.drop 4
  vsel := .n (val% «pcs_shake» "sel")
  vmsg := .n (val% «pcs_shake» "msg")
  vpg := .n (val% «pcs_shake» "pairs_g")
  vst := .n (val% «pcs_shake» "st")
  vblk := .n (val% «pcs_shake» "blk")
  targs := [.n (val% «pcs_shake» "st"), .n (val% «pcs_shake» "blk"), .n (val% «pcs_shake» "pad")]
  trets := [.n (val% «pcs_shake» "s0"), .n (val% «pcs_shake» "s1"), .n (val% «pcs_shake» "s2")]
  split := by kernel_rfl
  ndA := by decide +kernel
  ndB := by decide +kernel
  callsA := by decide +kernel
  callsB := by decide +kernel

/-- **The core values at a valuation of `shRef`'s names.** -/
theorem shσ (ρ : KhName → E) :
    shMap.sig ρ (.n (val% «pcs_shake» "sel")) = ρ .sel ∧
    shMap.sig ρ (.n (val% «pcs_shake» "msg")) = ρ .msg ∧
    shMap.sig ρ (.n (val% «pcs_shake» "pairs_g")) = ρ .pg ∧
    shMap.sig ρ (.n (val% «pcs_shake» "st")) = ρ .st ∧
    shMap.sig ρ (.n (val% «pcs_shake» "blk")) = ρ .blk ∧
    shMap.sig ρ (.n (val% «pcs_shake» "pad")) = ρ .pad0 ∧
    shMap.sig ρ (.n (val% «pcs_shake» "s0")) = ρ .d0 ∧
    shMap.sig ρ (.n (val% «pcs_shake» "s1")) = ρ .d1 ∧
    shMap.sig ρ (.n (val% «pcs_shake» "s2")) = ρ .d2 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- **`pcs_shake` is complete, placed**, by a tree that pops nothing and is exact: as
`pcs_keccak_completeAt`, with one pad. -/
theorem pcs_shake_completeAt {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad : E}
    (ht : HashTops cells p s pad) {msgE : ℕ} {Lin : Layout}
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) :
    CompleteAtFBT B2C.fs B2C.cert 16 fn_idx% «pcs_shake» (fun _ ↦ Lin)
      [gen ^ msgE, gen ^ p, gen ^ s, pad]
      (fun _ ↦ Returns [cellN (hashState cells p s pad) false 0,
        cellN (hashState cells p s pad) false 1, cellN (hashState cells p s pad) false 2])
      exT (B2C.fs fn_idx% «pcs_shake» + (absorbB p + tailWords stailFns)) := by
  have hl2 : (cells.drop (pairCells * p)).length = tailOff (tailOdd s) + tailJ s + 1 := by
    rw [List.length_drop, hl]; omega
  have hl1 : (cells.take (pairCells * p)).length = pairCells * p := by
    rw [List.length_take, hl]; omega
  refine hash_completeAt sh_body rfl hp hs hl htop hmsg [pad] _
    (fun Lin' c hmem ↦ pcs_shake_tail_completeAt 16 hs hl2 ht hmem) fun rd c hlow hrd hz ↦ ?_
  have hsplit : ReadsAt rd (gen ^ msgE)
      (cells.take (pairCells * p) ++ cells.drop (pairCells * p)) := by
    rwa [List.take_append_drop]
  obtain ⟨hr1, hr2⟩ := readsAt_append.mp hsplit
  rw [hl1, ← pow_add] at hr2
  have hS : RecState rd (gen ^ (c + keccakState * p))
      (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (pairCells * p)))) := by
    have := absorbChain_rec (q := p) hz (by omega)
    rwa [← pow_add] at this
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := range_of_lowDef hlow (Nat.le_of_lt_succ hs) (by decide)
  set d0 := cellN (hashState cells p s pad) false 0
  set d1 := cellN (hashState cells p s pad) false 1
  set d2 := cellN (hashState cells p s pad) false 2
  set ρ := khVal (gen ^ msgE) (gen ^ p) (gen ^ s) pad 0 (gen ^ (c + keccakState * p))
    (gen ^ (msgE + pairCells * p)) y t1 t2 d0 d1 d2 with hρ
  have hsat : Cmd.SatList rd ρ (shRef fn_idx% «pcs_absorb» stailFns coreR).body := by
    rw [shRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff]
    refine ⟨⟨absorb_rel_of_chain hlow hp hl1 hr1 htop hz, h1, h2, h3⟩,
      ⟨s, hs, rfl, ?_⟩, trivial⟩
    rw [show stailFns[s]'hs = stailFns.getD s 0 from (List.getD_eq_getElem stailFns 0 hs).symm]
    exact (pcs_shake_tail_iff hs hS _).mpr ⟨_, hl2, hr2, ht, rfl⟩
  obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := shMap) (pos := [])
    (kret := fun r ↦ r = [d0, d1, d2]) sh_linked rfl hsat rfl
    (hash_callsOk (R := coreR) (fun _ _ _ ↦ Iff.rfl) _ _ _)
  obtain ⟨s0, s1, s2, s3, s4, s5, s7, s8, s9⟩ := shσ ρ
  exact ⟨shMap.sig ρ, hp', hh, s0, list2_eq s1 s2, list2_eq s3 s4, list3_eq s3 s4 s5,
    list3_eq s7 s8 s9⟩

/-! ## The leaves -/

/-- The hashes pop nothing. -/
theorem hash_noWit : NoWitG fn_idx% «pcs_keccak» ∧ NoWitG fn_idx% «pcs_shake» :=
  ⟨noWitG_of_callee (j := idx% «pcs_claim») (by decide +kernel),
    noWitG_of_callee (j := idx% «pcs_claim») (by decide +kernel)⟩

theorem hash_bound (f : FnId) (tails : List FnId) (p : ℕ) :
    B2C.fs f + (absorbB p + tailWords tails) = hashC f tails + absorbIter * p := by
  simp only [absorbB, hashC, Nat.mul_comm p]
  omega

/-- **`pcs_keccak`, placed**: the two Keccak-256 hashes of the message's cells at `g^msgE`, `p`
pairs of whole blocks then the tail `s`; it returns the first's first two cells and the second's
first. The cells are read on every memory holding the caller's words. -/
theorem pcs_keccak_placed' {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad0 pad1 : E}
    (ht0 : HashTops cells p s pad0) (ht1 : HashTops cells p s pad1) (msgE : ℕ) (Lin : Layout)
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (VerifySub.ptr msgE) cells) :
    PlacedAt fn_idx% «pcs_keccak» Lin [VerifySub.ptr msgE, gen ^ p, gen ^ s, pad0, pad1]
      (Returns [cellN (hashState cells p s pad0) false 0, cellN (hashState cells p s pad0) false 1,
        cellN (hashState cells p s pad1) false 0])
      (.leaf fn_idx% «pcs_keccak» [(1, p)]) [] := by
  obtain ⟨v, hv, hle⟩ := keccak_words_le (p := p) (lt_of_le_of_lt hp (by decide))
  rw [show VerifySub.ptr msgE = gen ^ msgE from (gen_pow_eq_ofK msgE).symm] at hmsg ⊢
  refine placedAt_of_leaf hv ((hash_bound _ _ p).le.trans hle) (fun q hq ↦ ?_)
    (CompleteAtFBT.noPops hash_noWit.1 (pcs_keccak_completeAt hp hs hl htop ht0 ht1 hmsg))
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK p

/-- **`pcs_keccak`, placed**, the message's cells an entry of the caller's words. -/
theorem pcs_keccak_placed {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad0 pad1 : E}
    (ht0 : HashTops cells p s pad0) (ht1 : HashTops cells p s pad1) (msgE : ℕ) (Lin : Layout)
    (hmsg : (msgE, cells) ∈ Lin) :
    PlacedAt fn_idx% «pcs_keccak» Lin [VerifySub.ptr msgE, gen ^ p, gen ^ s, pad0, pad1]
      (Returns [cellN (hashState cells p s pad0) false 0, cellN (hashState cells p s pad0) false 1,
        cellN (hashState cells p s pad1) false 0])
      (.leaf fn_idx% «pcs_keccak» [(1, p)]) [] :=
  pcs_keccak_placed' hp hs hl htop ht0 ht1 msgE Lin fun _ h ↦ h _ hmsg

/-- **`pcs_shake`, placed**: SHAKE256's state of the message's cells at `g^msgE`, `p` pairs of
whole blocks then the tail `s`; it returns its first three cells. The cells are read on every
memory holding the caller's words. -/
theorem pcs_shake_placed' {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad : E}
    (ht : HashTops cells p s pad) (msgE : ℕ) (Lin : Layout)
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (VerifySub.ptr msgE) cells) :
    PlacedAt fn_idx% «pcs_shake» Lin [VerifySub.ptr msgE, gen ^ p, gen ^ s, pad]
      (Returns [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
        cellN (hashState cells p s pad) false 2])
      (.leaf fn_idx% «pcs_shake» [(1, p)]) [] := by
  obtain ⟨v, hv, hle⟩ := shake_words_le (p := p) (lt_of_le_of_lt hp (by decide))
  rw [show VerifySub.ptr msgE = gen ^ msgE from (gen_pow_eq_ofK msgE).symm] at hmsg ⊢
  refine placedAt_of_leaf hv ((hash_bound _ _ p).le.trans hle) (fun q hq ↦ ?_)
    (CompleteAtFBT.noPops hash_noWit.2 (pcs_shake_completeAt hp hs hl htop ht hmsg))
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK p

/-- **`pcs_shake`, placed**, the message's cells an entry of the caller's words. -/
theorem pcs_shake_placed {p s : ℕ} (hp : p ≤ pcsMaxBlockPairs) (hs : s < pcsTails)
    {cells : List E} (hl : cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1)
    (htop : ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0) {pad : E}
    (ht : HashTops cells p s pad) (msgE : ℕ) (Lin : Layout) (hmsg : (msgE, cells) ∈ Lin) :
    PlacedAt fn_idx% «pcs_shake» Lin [VerifySub.ptr msgE, gen ^ p, gen ^ s, pad]
      (Returns [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
        cellN (hashState cells p s pad) false 2])
      (.leaf fn_idx% «pcs_shake» [(1, p)]) [] :=
  pcs_shake_placed' hp hs hl htop ht msgE Lin fun _ h ↦ h _ hmsg

/-! ## On cells that hold a message -/

/-- **`pcs_keccak` on cells that hold a message, complete and placed**, by an exact tree: with the
two counter pads after the message, it returns the first two cells of the state of Keccak-256 of
the message and the byte `0`, and the first of that of the message and the byte `1`. -/
theorem pcs_keccak_counter_completeAt {cells : List E} {data : LeanVM.Protocol.Compile.Bytes}
    {p s : ℕ} (hok : KeccakShapeOk data.length p s) (hp : p ≤ pcsMaxBlockPairs)
    (hl : cells.length = hashLast p s + 1) (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hdata : HoldsBytes cells data) {msgE : ℕ} {Lin : Layout}
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) :
    CompleteAtFBT B2C.fs B2C.cert 16 fn_idx% «pcs_keccak» (fun _ ↦ Lin)
      [gen ^ msgE, gen ^ p, gen ^ s, counterPad data.length 0, counterPad data.length 1]
      (fun _ ↦ Returns [cellN (spongeState 0x01 (data ++ [0])) false 0,
        cellN (spongeState 0x01 (data ++ [0])) false 1,
        cellN (spongeState 0x01 (data ++ [1])) false 0])
      exT (B2C.fs fn_idx% «pcs_keccak» + (absorbB p + tailWords ktailFns)) := by
  have hd : ∀ c ∈ cells.drop (pairCells * p), c.limb 2 = 0 := fun c hm ↦
    htop c (List.mem_of_mem_drop hm)
  have h := pcs_keccak_completeAt (pad0 := counterPad data.length 0)
    (pad1 := counterPad data.length 1) hp hok.1 hl (fun c hm ↦ htop c (List.mem_of_mem_take hm))
    (tailTops_of hd (limb2_counterPad _ _) _ _) (tailTops_of hd (limb2_counterPad _ _) _ _) hmsg
  rwa [list3_congr (hashState_counter hok hl hdata (Or.inl rfl))
    (hashState_counter hok hl hdata (Or.inr rfl))] at h

/-- **`pcs_shake` on cells that hold a message, complete and placed**, by an exact tree: with the
pad `0x1F` after the message, it returns the first three cells of SHAKE256's state of the
message. -/
theorem pcs_shake_sponge_completeAt {cells : List E} {data : LeanVM.Protocol.Compile.Bytes}
    {p s : ℕ} (hok : ShakeShapeOk data.length p s) (hp : p ≤ pcsMaxBlockPairs)
    (hl : cells.length = hashLast p s + 1) (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hdata : HoldsBytes cells data) {msgE : ℕ} {Lin : Layout}
    (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) :
    CompleteAtFBT B2C.fs B2C.cert 16 fn_idx% «pcs_shake» (fun _ ↦ Lin)
      [gen ^ msgE, gen ^ p, gen ^ s, byteCell data.length 0x1F]
      (fun _ ↦ Returns [cellN (spongeState 0x1F data) false 0,
        cellN (spongeState 0x1F data) false 1, cellN (spongeState 0x1F data) false 2])
      exT (B2C.fs fn_idx% «pcs_shake» + (absorbB p + tailWords stailFns)) := by
  have h := pcs_shake_completeAt (pad := byteCell data.length 0x1F) hp hok.1 hl
    (fun c hm ↦ htop c (List.mem_of_mem_take hm))
    (tailTops_of (fun c hm ↦ htop c (List.mem_of_mem_drop hm)) (limb2_byteCell _ _) _ _) hmsg
  rwa [hashState_shake hok hl hdata] at h

/-- **`pcs_keccak`, placed, on cells that hold a message**, an entry of the caller's words: the
leaf a claim's and a statement's Keccak-256 hashes are. -/
theorem pcs_keccak_counter_placed {cells : List E} {data : LeanVM.Protocol.Compile.Bytes} {p s : ℕ}
    (hok : KeccakShapeOk data.length p s) (hp : p ≤ pcsMaxBlockPairs)
    (hl : cells.length = hashLast p s + 1) (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hdata : HoldsBytes cells data) (msgE : ℕ) (Lin : Layout) (hmsg : (msgE, cells) ∈ Lin) :
    PlacedAt fn_idx% «pcs_keccak» Lin
      [VerifySub.ptr msgE, gen ^ p, gen ^ s, counterPad data.length 0, counterPad data.length 1]
      (Returns [cellN (spongeState 0x01 (data ++ [0])) false 0,
        cellN (spongeState 0x01 (data ++ [0])) false 1,
        cellN (spongeState 0x01 (data ++ [1])) false 0])
      (.leaf fn_idx% «pcs_keccak» [(1, p)]) [] := by
  obtain ⟨v, hv, hle⟩ := keccak_words_le (p := p) (lt_of_le_of_lt hp (by decide))
  rw [show VerifySub.ptr msgE = gen ^ msgE from (gen_pow_eq_ofK msgE).symm]
  refine placedAt_of_leaf hv ((hash_bound _ _ p).le.trans hle) (fun q hq ↦ ?_)
    (CompleteAtFBT.noPops hash_noWit.1 (pcs_keccak_counter_completeAt hok hp hl htop hdata
      fun _ h ↦ Da.reads_of_memL h hmsg))
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK p

/-- **`pcs_shake`, placed, on cells that hold a message**, an entry of the caller's words. -/
theorem pcs_shake_sponge_placed {cells : List E} {data : LeanVM.Protocol.Compile.Bytes} {p s : ℕ}
    (hok : ShakeShapeOk data.length p s) (hp : p ≤ pcsMaxBlockPairs)
    (hl : cells.length = hashLast p s + 1) (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hdata : HoldsBytes cells data) (msgE : ℕ) (Lin : Layout) (hmsg : (msgE, cells) ∈ Lin) :
    PlacedAt fn_idx% «pcs_shake» Lin
      [VerifySub.ptr msgE, gen ^ p, gen ^ s, byteCell data.length 0x1F]
      (Returns [cellN (spongeState 0x1F data) false 0, cellN (spongeState 0x1F data) false 1,
        cellN (spongeState 0x1F data) false 2])
      (.leaf fn_idx% «pcs_shake» [(1, p)]) [] := by
  obtain ⟨v, hv, hle⟩ := shake_words_le (p := p) (lt_of_le_of_lt hp (by decide))
  rw [show VerifySub.ptr msgE = gen ^ msgE from (gen_pow_eq_ofK msgE).symm]
  refine placedAt_of_leaf hv ((hash_bound _ _ p).le.trans hle) (fun q hq ↦ ?_)
    (CompleteAtFBT.noPops hash_noWit.2 (pcs_shake_sponge_completeAt hok hp hl htop hdata
      fun _ h ↦ Da.reads_of_memL h hmsg))
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK p

end
end LeanVM.Guest.B1.Pcs
