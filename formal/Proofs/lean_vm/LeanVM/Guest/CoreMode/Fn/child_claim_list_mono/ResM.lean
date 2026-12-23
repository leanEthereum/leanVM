/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM

  The gap walk's records at the honest instances: each frame loop and last claims of
  `child_claim_list_mono` linked to its caller's frame and to the records of the walk, carried down
  the honest tree.
-/

module

import LeanVM.Guest.CoreMode.Fam.ResA
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoReplay
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_digest__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.Memory.LoopPath
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ResS
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Common.Find

/-!
# The gap walk's records down the honest tree

The walk is compiled at each entry size (`W ∈ listFnsAll`), and every statement here is of one
size's functions.

`MonoQ W M rd J`: an instance `J` of a frame loop of `W.mono` has a header naming the caller's
frame `a` (`MonoHdr`: cell `5` holds `limit = g^L`), parameters `[g^q, g^n, ch, _]`, `q < n`, and
every record `ch·g^(MONO_REC q')`, `q ≤ q' ≤ n`, holds the walk's slot and entry into the caller's
region and entries (cells `3`, `2`) at an offset at most `L` (`RecOk`); an instance of the last
claims has the header, parameters `[rec, region, _, g^L]`, `region ≠ 0`, and its record `rec` holds
the walk at an offset `O ≤ L`; an instance of `W.mono` has counts not all `g^0`.

`monoQ_all`: at every honest instance (`MonoOk W`, the checks), by `Res.insts_down`: called by
`W.mono`, its own valuation's replay (`Res.mono_replay`) gives the arguments, the header the
call site's (`H_eq_kidHdr`), the cells the frame's; a frame loop's tail call keeps the header and
the records and steps the counter; called by `W.childDigest` past its empty list's branch, `W.mono`
gets `list_split`'s counts of a nonzero count.

`nzVal_ml0`: the empty rest's last claims' region is nonzero at every honest instance (`NzVal`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core
    LeanVM.Guest.Memory
open LeanVM.Guest.B2C (idxOf FrameHolds fsN fn_of_idx cellJ namedOf kidHdr siteOf)
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj e_add_eq_zero_iff)
open LeanVM.Guest.B1.Digest (ListFns listFnsAll monoRecAt RecOk)
open LeanVM.Guest.Res (pathAtoms pathEnd onlyPath Taken monoLoops)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

@[expose] public section

/-- **The caller's frame `a`**, named by the header, its cell `5` holding `g^L`. -/
def MonoHdr (M : ℕ → E) (J : Inst) (a L : ℕ) : Prop :=
  J.hdr.2 = ofK (addressOfIndex a) ∧ a + 5 < maxCells ∧ M (a + 5) = gen ^ L ∧ L < 2 ^ 33

/-- **The gap walk at an instance**: a frame loop's caller, counter and records; the last claims'
caller, record and bound; `W.mono`'s list nonempty. -/
def MonoQ (W : ListFns) (M : ℕ → E) (rd : Reader) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ fn, coreProgram.find? f = some fn →
    (f ∈ monoLoops W → ∃ a L n q ch mk, MonoHdr M J a L ∧ fn.params.map σ =
        [gen ^ q, gen ^ n, ch, mk] ∧
      q < n ∧ n < 2 ^ 32 ∧
      ∀ q', q ≤ q' → q' ≤ n → ∃ O ≤ L,
          RecOk W.cells rd (monoRecAt ch q') (M (a + 3)) (M (a + 2)) O) ∧
    (f ∈ W.monoLast → ∃ a L O rc mk, MonoHdr M J a L ∧ O ≤ L ∧ M (a + 3) ≠ 0 ∧
      fn.params.map σ = [rc, M (a + 3), mk, gen ^ L] ∧
          RecOk W.cells rd rc (M (a + 3)) (M (a + 2)) O) ∧
    (f = W.mono → ∃ e reg base lim b g r,
      fn.params.map σ = [e, reg, base, lim, b, g, r] ∧ (b ≠ 1 ∨ g ≠ 1 ∨ r ≠ 1))

/-- The call of `list_split` heading a block. -/
def isListSplitHead : List Stmt → Bool
  | .call f args rets :: _ => decide (f = fn_idx% «list_split») &&
      decide (args = [.n (valf% «child_claim_list_digest» "n_g")]) &&
      decide (rets =
          [.n (valf% «child_claim_list_digest» "bigs"),
            .n (valf% «child_claim_list_digest» "groups"),
        .n (valf% «child_claim_list_digest» "rest")])
  | _ => false

theorem isListSplitHead_spec {l : List Stmt} (h : isListSplitHead l = true) :
    ∃ rest, l = .call fn_idx% «list_split» [.n (valf% «child_claim_list_digest» "n_g")]
      [.n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
        .n (valf% «child_claim_list_digest» "rest")] :: rest := by
  rcases l with _ | ⟨s, rest⟩
  · simp [isListSplitHead] at h
  · cases s with
    | call f args rets =>
      simp only [isListSplitHead, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨rest, rfl⟩
    | _ => simp [isListSplitHead] at h

/-- The nonempty list's branch of `child_claim_list_digest`. -/
abbrev pDigest : List (V × Bool) := [(.n (valf% «child_claim_list_digest» "s1#1"), true)]

/-- `W.childDigest`, which is in the program and no loop, calls `W.mono` at its arguments, only on
its nonempty list's branch, which starts with `list_split`, its condition `n_g + 1`. -/
noncomputable def monoDigestB (W : ListFns) : Bool :=
  idxOf W.childDigest == some W.childDigest &&
  Res.sitesB (fun f args _ => f != W.mono ||
      args == [.n (valf% «child_claim_list_digest» "entries_ptr"),
          .n (valf% «child_claim_list_digest» "region"),
        .n (valf% «child_claim_list_digest» "base"), .n (valf% «child_claim_list_digest» "limit_g"),
        .n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
        .n (valf% «child_claim_list_digest» "rest")]) (coreOf W.childDigest).body &&
    onlyPath (fun g _ => g == W.mono) (coreOf W.childDigest).body pDigest &&
    isListSplitHead (pathEnd (coreOf W.childDigest).body pDigest) &&
    (pathAtoms (coreOf W.childDigest).body []).any
      (B1.Digest.isConstAt (.n (valf% «child_claim_list_digest» "s1#0")) 1 0) &&
    (pathAtoms (coreOf W.childDigest).body []).any
      (B1.Digest.isAddAt (.n (valf% «child_claim_list_digest» "s1#1"))
          (.n (valf% «child_claim_list_digest» "n_g"))
        (.n (valf% «child_claim_list_digest» "s1#0")))

/-- **The gap walk's checks**, at one entry size. -/
structure MonoOk (W : ListFns) : Prop where
  idx : idxOf W.mono = some W.mono
  origin : Res.monoOriginB W = true
  loop0 : Res.monoLoopB W.monoLoop0 = true
  loop1 : Res.monoLoopB W.monoLoop1 = true
  ml : Res.monoMlB W = true
  digest : monoDigestB W = true
  callers : ∀ fn ∈ coreProgram, Res.callersG Res.monoCallers fn = true

section

variable {r : Ref} {W : ListFns}

/-- Every honest instance's subtree within `2^28` words. -/
theorem inst_total (hr : r.Ok) :
    ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, I.t.total B2C.fs ≤ 2 ^ 28 := by
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  have hv := Covers.valid hH.toHonest hXh.covers
  have hle := le_two_pow_logMem (r.T.total B2C.fs)
  have h28 : 2 ^ logMem (r.T.total B2C.fs) ≤ 2 ^ 28 :=
    Nat.pow_le_pow_right (by decide) (logMemorySize_le_28 (e := r.exec) hr.size)
  refine Res.insts_down (Res.insts_total Res.fs_pos _ _) r.T _ r.hdr hv (fun J h ↦ h)
      (fun J rest he ↦ ?_)
  obtain ⟨J', rest', he', ht, -⟩ :=
      head_insts (fs := B2C.fs) (lp := coreProgram.loop) (H := B2C.H) r.T
    (0, r.T.block B2C.fs coreProgram.loop) r.hdr
  rw [he'] at he
  obtain ⟨rfl, -⟩ := List.cons.inj he
  rw [ht]
  omega

/-- `W.childDigest` is in the program, by its check. -/
theorem monoDigest_find (hO : MonoOk W) :
    coreProgram.find? W.childDigest = some (coreOf W.childDigest) := by
  have hD := hO.digest
  simp only [monoDigestB, Bool.and_eq_true, beq_iff_eq] at hD
  obtain ⟨i, -, hi, -, hf', hc', -⟩ := fn_of_idx hD.1.1.1.1.1
  rw [hc']; exact hf'

/-- **`W.childDigest`'s call of `W.mono`**: on its nonempty list's branch, its
arguments the digest's and `list_split`'s counts, not all `g^0`. -/
theorem monoDigest_of (hO : MonoOk W) (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {σI : Core.Val} {bufsI : List ℕ} {kidsI : List Tree}
    (hIt : I.t = .node W.childDigest σI bufsI kidsI) {es : List Ev} {vs : List V}
    (hw : walk σI (coreOf W.childDigest).body = .ret es vs) (hh : ∀ e ∈ es, e.Holds r.img.read σI)
    {c : Call} (hc : c ∈ calls es) (hcf : c.f = W.mono) :
    ∃ e reg base lim b g rr, c.args.map σI = [e, reg, base, lim, b, g, rr] ∧
    (b ≠ 1 ∨ g ≠ 1 ∨ rr ≠ 1) := by
  have hD := hO.digest
  simp only [monoDigestB, Bool.and_eq_true] at hD
  obtain ⟨⟨⟨⟨⟨-, hDs⟩, hDp⟩, hDl⟩, hDa1⟩, hDa2⟩ := hD
  have hs := Res.calls_sites hDs hw c hc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hcf, not_true_eq_false, false_or] at hs
  have hcw : c ∈ calls (walk σI (coreOf W.childDigest).body).evs := by rw [hw]; exact hc
  obtain ⟨ht, -⟩ := Res.onlyPath_taken _ _ hDp hcw (by simp [hcf])
  have hns : walk σI (coreOf W.childDigest).body ≠ .stuck := by rw [hw]; simp
  have hat0 : ∀ x ∈ pathAtoms (coreOf W.childDigest).body [], x.Holds r.img.read σI :=
      fun x hx => by
    have := Res.pathAtoms_evs _ _ hns (fun _ h => by simp at h) x hx
    rw [hw] at this
    exact hh _ this
  have h61 : σI (.n (valf% «child_claim_list_digest» "s1#1")) =
      σI (.n (valf% «child_claim_list_digest» "n_g")) + 1 := by
    rw [B1.Digest.add_sound hDa2 hat0, B1.Digest.const_sound hDa1 hat0, B1.word_one]
  have hne : σI (.n (valf% «child_claim_list_digest» "n_g")) + 1 ≠ 0 := by
    rw [← h61]; exact Res.taken_ne ht List.mem_cons_self
  -- `list_split`'s call
  obtain ⟨hns', hsub⟩ := Res.pathEnd_evs _ _ hns ht
  obtain ⟨rest, hrest⟩ : ∃ rest, pathEnd (coreOf W.childDigest).body pDigest =
      .call fn_idx% «list_split» [.n (valf% «child_claim_list_digest» "n_g")]
        [.n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
          .n (valf% «child_claim_list_digest» "rest")] :: rest := by
    exact isListSplitHead_spec hDl
  rw [hrest] at hns' hsub
  have hev := hsub _ (Res.call_head_evs hns')
  rw [hw] at hev
  obtain ⟨args, rets, hvI⟩ := inst_valid' hr hI hIt
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hk⟩ := hvI
  obtain rfl : fn' = coreOf W.childDigest := Option.some.inj (hf'.symm.trans (monoDigest_find hO))
  rw [hw] at hw'
  obtain ⟨rfl, -⟩ := Out.ret.inj hw'
  have hT :
      ∀ k ∈ kidsI, k.total B2C.fs < (Memory.Tree.node W.childDigest σI bufsI kidsI).total B2C.fs :=
    fun k hk' ↦ by
      have := Res.kid_total_lt (σ := σI) (bufs := bufsI) (f := W.childDigest) Res.fs_pos hk'
      omega
  have hls := (Res.kidsValid_kidRel σI kidsI (calls es) hk hT _ (mem_calls_of_call hev) rfl).rel
  obtain ⟨a, ha, b, hb, c', hc', hn, hrets⟩ :=
    B1.Digest.list_split_sound r.img.read (ref_memOk hr) _ _ hls
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrets
  obtain ⟨h13, h14, h15⟩ := hrets
  rw [hs]
  refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩
  by_contra hall
  simp only [ne_eq, not_or, not_not] at hall
  obtain ⟨h1, h2, h3⟩ := hall
  have ha0 : a = 0 := (LeanVM.Guest.Value.gen_pow_eq_one_iff (by omega)).mp (h13.symm.trans h1)
  have hb0 : b = 0 :=
      (LeanVM.Guest.Value.gen_pow_eq_one_iff (by simp only [B1.Digest.bigGroups] at hb; omega)).mp
    (h14.symm.trans h2)
  have hc0 : c' = 0 :=
      (LeanVM.Guest.Value.gen_pow_eq_one_iff (by simp only [B1.Digest.claimGroup] at hc'; omega)).mp
    (h15.symm.trans h3)
  apply hne
  rw [hn, ha0, hb0, hc0]
  simp only [mul_zero, add_zero, pow_zero]
  exact e_add_eq_zero_iff.mpr rfl

/-- **The gap walk passes down a call.** -/
theorem monoQ_step (hW : W ∈ listFnsAll) (hO : MonoOk W) (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
      (MonoQ W (refMem r.img) r.img.read) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ hhdr hname hval hph hQI
    f σ bufs kids hJt fn hfn
  have hF := Res.monoFacts W hW
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn', hfn', hpar, -⟩ := hJv
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hfnI : fnI ∈ coreProgram := List.mem_of_find?_eq_some hfI
  have hnI : fnI.id = fI := Program.id_of_find? hfI
  have hcall :
      Res.monoCallers.all (fun p => p.1 != c.f || fnI.id == p.2 || (fnI.id == c.f && fnI.loop)) =
      true := Res.calls_sites (hO.callers fnI hfnI) hw c hc
  -- the callers of the walk's functions
  have hcallp : ∀ p ∈ Res.monoCallersOf W, p.1 = f → fI = p.2 ∨ (fI = f ∧ fnI.loop = true) :=
      fun p hp hpf ↦ by
    have := List.all_eq_true.mp hcall p (Res.monoCallersOf_mem hW hp)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true, hnI, hcf] at this
    rcases this with (h | h) | h
    · exact absurd hpf h
    · exact Or.inl h
    · exact Or.inr h
  have hcaller : f ∈ monoLoops W ++ W.monoLast → fI = W.mono ∨ (fI = f ∧ fnI.loop = true) :=
    fun hm ↦ hcallp (f, W.mono) (List.mem_append_left _ (List.mem_map.mpr ⟨f, hm, rfl⟩)) rfl
  have hfm : coreProgram.find? W.mono = some (coreOf W.mono) := hF.find
  -- called by `W.mono`: its replay, the header, the cells
  have hP : fI = W.mono → f ∈ monoLoops W ++ W.monoLast →
      ∃ ch a bb L, MonoHdr (refMem r.img) J I.fp L ∧
      refMem r.img (I.fp + 3) = σI (.n (valf% «child_claim_list_mono» "region")) ∧
      refMem r.img (I.fp + 2) = σI (.n (valf% «child_claim_list_mono» "entries_ptr")) ∧
      σI (.n (valf% «child_claim_list_mono» "limit_g")) = gen ^ L ∧ a < 2 ^ 32 ∧ bb < 2 ^ 32 ∧
      (∀ q, q ≤ a + bb → ∃ O ≤ L, RecOk W.cells r.img.read (monoRecAt ch q)
        (σI (.n (valf% «child_claim_list_mono» "region")))
            (σI (.n (valf% «child_claim_list_mono» "entries_ptr"))) O) ∧
      (σI (.n (valf% «child_claim_list_mono» "bigs")) ≠ 1 ∨
          σI (.n (valf% «child_claim_list_mono» "groups")) ≠ 1 ∨
        σI (.n (valf% «child_claim_list_mono» "rest")) ≠ 1 →
            σI (.n (valf% «child_claim_list_mono» "region")) ≠ 0) ∧
      (c.f = W.monoLoop0 →
        c.args.map σI = [1, gen ^ a, ch, σI (.n (valf% «child_claim_list_mono» "base"))] ∧ 0 < a) ∧
      (c.f = W.monoLoop1 →
        c.args.map σI =
            [1, gen ^ bb, monoRecAt ch a,
              σI (.n (valf% «child_claim_list_mono» "base"))] ∧ 0 < bb) ∧
      (c.f ∈ W.monoLast → c.args.map σI =
          [monoRecAt ch (a + bb), σI (.n (valf% «child_claim_list_mono» "region")),
        σI (.n (valf% «child_claim_list_mono» "base")),
            σI (.n (valf% «child_claim_list_mono» "limit_g"))]) := by
    intro hfI' hm
    subst hfI'
    obtain rfl : fnI = coreOf W.mono := Option.some.inj (hfI.symm.trans hfm)
    have hO' := hO.origin
    simp only [Res.monoOriginB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
      Nat.blt_eq] at hO'
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hloop⟩, hps⟩, hc0⟩, hc1⟩, hc3⟩, h5⟩, hsites⟩ := hO'
    have hs := Res.calls_sites hsites hw c hc
    obtain ⟨args, rets, hvI⟩ := inst_valid' hr hI hIt
    have hT := inst_total hr I hI
    rw [hIt] at hT
    obtain ⟨es', vs', ch, a, bb, L, hw', -, -, ha, hbb, hL', hL, hrec, hreg, hcalls⟩ :=
      Res.mono_replay hW (ref_memOk hr) hvI hT hsites
    rw [hw] at hw'
    obtain ⟨rfl, -⟩ := Out.ret.inj hw'
    -- the header
    obtain ⟨s, hs'⟩ : ∃ s, siteOf W.mono c = some s :=
      Option.isSome_iff_exists.mp ((Res.monoSite_of hs).2.2.2 (by rw [hcf]; exact hm))
    have hH := B2C.H_eq_kidHdr hIt hO.idx hw i
    unfold kidHdr at hH
    rw [hci] at hH
    dsimp only at hH
    rw [ite_eq_right (by rw [hloop]; simp), hs'] at hH
    -- the cells
    have hfb := inst_fb hr hI hIt hO.idx
    have hF0 := inst_frame hr hI hIt hO.idx hw
    have hval' : ∀ u ∈ (coreOf W.mono).params, 2 ≤ cellJ W.mono u →
        cellJ W.mono u < fsN W.mono →
        I.fp + cellJ W.mono u < maxCells ∧
          refMem r.img (I.fp + cellJ W.mono u) = σI u := fun u hu h2 hlt ↦
      ref_read hr (by omega) (hF0.val u (List.mem_append_left _ (List.mem_append_left _ hu)) h2 hlt)
    obtain ⟨-, hm0⟩ :=
        hval' (.n (valf% «child_claim_list_mono» "entries_ptr")) (by rw [hps]; simp) (by omega)
      (by omega)
    obtain ⟨-, hm1⟩ := hval' (.n (valf% «child_claim_list_mono» "region")) (by rw [hps]; simp)
        (by omega) (by omega)
    obtain ⟨hlt5, hm3⟩ :=
        hval' (.n (valf% «child_claim_list_mono» "limit_g")) (by rw [hps]; simp) (by omega)
      (by omega)
    rw [hc0] at hm0
    rw [hc1] at hm1
    rw [hc3] at hm3 hlt5
    exact ⟨ch, a, bb, L, ⟨by rw [hhdr, hH], hlt5, by rw [hm3, hL], hL'⟩, hm1, hm0, hL, ha,
        hbb, hrec, hreg,
      hcalls c hc hct⟩
  refine ⟨fun hfl ↦ ?_, fun hfml ↦ ?_, fun hfo ↦ ?_⟩
  · -- a frame loop
    have hm : f ∈ monoLoops W ++ W.monoLast := List.mem_append_left _ hfl
    obtain ⟨fn0, hf0, hl, hend, -⟩ := hF.loops f hfl
    obtain rfl : fn = fn0 := Option.some.inj (hfn.symm.trans hf0)
    rcases hcaller hm with hfI' | ⟨hfe, hl'⟩
    · -- entered from `W.mono`
      obtain ⟨ch, a, bb, L, hH, h3, h2, -, ha, hbb, hrec, -, h0c, h1c, -⟩ := hP hfI' hm
      rw [hcf] at h0c h1c
      simp only [monoLoops, List.mem_cons, List.not_mem_nil, or_false] at hfl
      rcases hfl with rfl | rfl
      · obtain ⟨hargs, h1⟩ := h0c rfl
        refine ⟨I.fp, L, a, 0, ch, _, hH, by rw [hpar, hargs, pow_zero], h1, ha, fun q' _ hq2 ↦ ?_⟩
        rw [h3, h2]; exact hrec q' (by omega)
      · obtain ⟨hargs, h1⟩ := h1c rfl
        refine ⟨I.fp, L, bb, 0, monoRecAt ch a, _, hH, by rw [hpar, hargs, pow_zero], h1, hbb,
            fun q' _ hq2 ↦ ?_⟩
        rw [h3, h2, B1.Digest.monoRecAt_add]; exact hrec _ (by omega)
    · -- a tail call
      subst hfe
      obtain rfl : fn = fnI := Option.some.inj (hfn.symm.trans hfI)
      have hnc : ∀ x ∈ Stmt.blockCallees (loopBody fn), ¬fI = x := by
        have h0 : Res.monoLoopB fI = true := by
          simp only [monoLoops, List.mem_cons, List.not_mem_nil, or_false] at hfl
          rcases hfl with rfl | rfl
          · exact hO.loop0
          · exact hO.loop1
        simp only [Res.monoLoopB, hfn, Bool.not_eq_true'] at h0
        intro x hx hfx
        subst hfx
        rw [List.contains_iff_mem.mpr hx] at h0
        cases h0
      obtain ⟨-, e0, he0, hsh, -⟩ := progOk_guest.loop fI _ hfn hl'
      obtain rfl : e0 = none := Option.some.inj (he0.symm.trans hend)
      obtain ⟨p0, prest, c0, i0, es1, hps, hw1, hes, hi0, hc0⟩ := Res.loop_path hsh hw hh
      subst hes
      rw [Res.loop_calls, hnI] at hci
      have hi : i = (calls es1).length := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · rw [List.getElem?_append_left hlt] at hci
          have hc1 := walk_callees (σ := σI) (loopBody fn) (c := c)
            (by rw [hw1]; exact List.mem_of_getElem? hci)
          exact hnc _ hc1 hcf.symm
        · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega)] at hci
          cases hci
      subst hi
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hci
      simp only [List.getElem?_singleton, ↓reduceIte, Option.some.injEq] at hci
      subst hci
      obtain ⟨j, hj⟩ := B2C.idxOf_of_find hfn
      obtain ⟨i2, -, hi2, -, hf', hc', -⟩ := fn_of_idx hj
      have hcj : coreOf j = fn := by rw [hc']; exact Option.some.inj (hf'.symm.trans hfn)
      have hH := B2C.H_eq_kidHdr hIt hj (by rw [hcj]; exact hw) (calls es1).length
      unfold kidHdr at hH
      rw [Res.loop_calls, hnI, List.getElem?_append_right le_rfl, Nat.sub_self] at hH
      simp only [List.getElem?_singleton, ↓reduceIte] at hH
      rw [ite_eq_left (show (coreOf j).loop = true ∧
          _ from ⟨by rw [hcj]; exact hl', by simp⟩)] at hH
      obtain ⟨a, L, n, q, ch, mk, ⟨hh2, ha5, hm5, hL⟩, hpI, hqn, hn, hrec⟩ :=
          (hQI fI σI bufsI kidsI hIt fn hfn).1 hfl
      rw [hps] at hpI hpar
      simp only [List.map_cons, List.cons.injEq] at hpI hpar
      obtain ⟨hq0, hrest⟩ := hpI
      have hn1 : Res.endVal σI fn none = gen ^ n := by
        simp only [Res.endVal, hps]
        match prest, hrest with
        | p1 :: _, hrest => simp only [List.map_cons, List.cons.injEq] at hrest; exact hrest.1
      have hne : σI c0 ≠ 0 := by simpa using hct
      rw [hc0, hq0, hn1] at hne
      have hq1 : q + 1 ≠ n := by
        rintro rfl
        apply hne
        rw [← gen_pow_eq_ofK, ← pow_add]; exact e_add_eq_zero_iff.mpr rfl
      refine ⟨a, L, n, q + 1, ch, mk, ⟨by rw [hhdr, hH, hh2], ha5, hm5, hL⟩, ?_, by omega, hn,
        fun q' hq' hq'' ↦ hrec q' (by omega) hq''⟩
      rw [hps, List.map_cons, hpar.1, hpar.2, hi0, hq0, ← gen_pow_eq_ofK, ← pow_add, hrest]
  · -- the last claims
    have hm : f ∈ monoLoops W ++ W.monoLast := List.mem_append_right _ hfml
    rcases hcaller hm with hfI' | ⟨hfe, hl'⟩
    · obtain ⟨ch, a, bb, L, hH, h3, h2, hL, -, -, hrec, hreg, -, -, hmlc⟩ := hP hfI' hm
      have hargs := hmlc (by rw [hcf]; exact hfml)
      subst hfI'
      obtain rfl : fnI = coreOf W.mono := Option.some.inj (hfI.symm.trans hfm)
      obtain ⟨e, reg, base, lim, b, g, rr, hpm, hne⟩ :=
        (hQI W.mono σI bufsI kidsI hIt _ hfI).2.2 rfl
      rw [hF.params] at hpm
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpm
      obtain ⟨-, -, -, -, hb, hg, hrr, -⟩ := hpm
      have hreg' := hreg (by rw [hb, hg, hrr]; exact hne)
      obtain ⟨O, hOL, hRO⟩ := hrec (a + bb) le_rfl
      refine ⟨I.fp, L, O, monoRecAt ch (a + bb),
          σI (.n (valf% «child_claim_list_mono» "base")), hH, hOL,
        by rw [h3]; exact hreg', ?_, by rw [h3, h2]; exact hRO⟩
      rw [hpar, hargs, h3, hL]
    · -- the last claims are no loops
      subst hfe
      have h0 := hO.ml
      simp only [Res.monoMlB, List.all_eq_true] at h0
      have := h0 _ hfml
      rw [hfI] at this
      simp [hl'] at this
  · -- `W.mono`, called by `W.childDigest`
    subst hfo
    rcases hcallp (W.mono, W.childDigest) (by simp [Res.monoCallersOf])
      rfl with hfd | ⟨hfe, hl'⟩
    · subst hfd
      obtain rfl : fnI = coreOf W.childDigest :=
          Option.some.inj (hfI.symm.trans (monoDigest_find hO))
      obtain ⟨e, reg, base, lim, b, g, rr, hargs, hne⟩ := monoDigest_of hO hr hI hIt hw hh hc hcf
      exact ⟨e, reg, base, lim, b, g, rr, by rw [hpar, hargs], hne⟩
    · subst hfe
      obtain rfl : fnI = coreOf W.mono := Option.some.inj (hfI.symm.trans hfm)
      have hO' := hO.origin
      simp only [Res.monoOriginB, Bool.and_eq_true, Bool.not_eq_true'] at hO'
      rw [hO'.1.1.1.1.1.1.2] at hl'
      cases hl'

/-- A function of none of the walk's names carries nothing. -/
private theorem monoQ_other (hW : W ∈ listFnsAll) {M : ℕ → E} {rd : Reader} {J : Inst}
    (hm : ∀ f σ bufs kids, J.t = .node f σ bufs kids → f = fn_idx% «main») : MonoQ W M rd J := by
  intro f σ bufs kids hJt fn _
  have hn := hm _ _ _ _ hJt
  subst hn
  rcases ListFns.eq_of_mem hW with rfl | rfl <;>
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩

/-- **The gap walk at every honest instance.** -/
theorem monoQ_all (hW : W ∈ listFnsAll) (hO : MonoOk W) (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, MonoQ W (refMem r.img) r.img.read J :=
  insts_all hr (monoQ_step hW hO hr) fun _ hm ↦ monoQ_other hW hm

/-- **The last claims' region at every honest instance**: their parameter `1`, nonzero. -/
theorem nzVal_ml_of (hW : W ∈ listFnsAll) (hO : MonoOk W) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hfm : f ∈ W.monoLast)
    {v : V} (hv : fn.params[1]? = some v) : NzVal f v := by
  intro r hr I hI σ bufs kids ht
  obtain ⟨a, L, O, rc, mk, -, -, hne, hp, -⟩ :=
      (monoQ_all hW hO hr I hI f σ bufs kids ht fn hf).2.1 hfm
  have h1 := congrArg (·[1]?) hp
  simp only [List.getElem?_map, hv, Option.map_some, List.getElem?_cons_succ,
      List.getElem?_cons_zero,
    Option.some.injEq] at h1
  rw [h1]
  exact hne

end

end

end LeanVM.Guest.EndExec
