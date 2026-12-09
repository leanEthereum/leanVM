/-
  LeanVM.Guest.Emit.Cpl.Final

  A function's completeness (`B2C.CplOk`) from the pack's one-run check `emitOkK2C`.
-/

module

import LeanVM.Guest.Emit.Cpl.Run
public import LeanVM.Guest.Emit.CplK
public import LeanVM.Guest.Emit.Spec
public import LeanVM.Guest.B2C.CplOk
import LeanVM.Guest.Emit.Cpl.Plumbs
import LeanVM.Guest.SoundBase
import LeanVM.Guest.TrieExact
import Mathlib.Tactic.Set

/-!
# Completeness from the emitter's check

`cplOk_of_emitOkK2C`: a function whose pack decides `emitOkK2C` (the emitter's walk with the
completeness hooks, `fresh` on, against its plumbing data `plumbOf j`, no separately counted arms)
in a context and at choices `EmitAt` pins to the program, with its frame size `fsN j` and its callees'
self cells from their certificates, is complete (`CplOk`): the walk's induction (`run_blk`) on the
body from the walk's first state gives each path's run to the return within the companion's final
counts, at most `pmax`, and the path's call sites written fresh, so apart.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

theorem cellOf_mkT_eq {l : List ℕ} (h : l.length < 2 ^ indexDepth) (v : V) :
    cellOf (mkT indexDepth l) v = l.getD v.idx 0 := by
  rw [cellOf_mkT h]
  unfold cellOf
  rw [locTrieFrom_getF l 0 .nil v.idx (by omega)]
  by_cases hv : v.idx < l.length
  · simp [hv, List.getD_eq_getElem?_getD]
  · simp [hv, getF_eq, Trie.get, List.getD_eq_getElem?_getD]

/-- **A function's completeness from its pack's check.** -/
theorem cplOk_of_emitOkK2C {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < nFns) {X : Ctx} {A : Choices} {C : Cert}
    {ss : List Sig} {selfs : List (FnId × List ℕ)}
    (hX : CtxOf j X) (hl : A.locs = (certOf j).locs) (hfs : A.fs = fsN j)
    (hselfs : ∀ f o, o ∈ selfsOf selfs f → o ∈ selfCells f)
    (h : emitOkK2C X glob.jt (coreOf j) A (fnOf j).code true C ss (plumbOf j)
      (listElementOrDefault Data.cplArms j []) selfs = true) : CplOk j := by
  obtain ⟨hK2, hlast, hfp0, hfin⟩ := emitOkK2C_spec h
  obtain ⟨hn, hfo⟩ := emitOkK2_final hK2
  have hlen : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn; unfold indexDepth; omega
  set cl := cellOf (mkT indexDepth A.locs) with hcl
  set q := qOf (coreOf j) A (plumbOf j) selfs (listElementOrDefault Data.cplArms j []) with hq
  set H := hooks X cl (coreOf j).params.length q with hH
  set st0 := init (coreOf j).params.length X.main A.fp0 A.sites with hst0
  set c0 := c0Of (coreOf j) A X q with hc0
  have hrun : runKH H X (coreOf j) A c0 = walkLH H X cl q.fs (coreOf j).params.length (coreOf j).body (st0, c0) := rfl
  rw [hrun] at hfin
  set R := walkLH H X cl q.fs (coreOf j).params.length (coreOf j).body (st0, c0) with hR
  set fin := R.1 with hfinR
  have hfst : fin = walkL X cl A.fs (coreOf j).params.length (coreOf j).body st0 :=
    walkLH_fst H X cl A.fs (coreOf j).params.length (coreOf j).body (st0, c0)
  simp only [finalOk, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hfo
  rw [← hfst] at hfo
  obtain ⟨⟨hlock, htbl⟩, hbad⟩ := hfo
  rw [lockstepK_eq, revK_eq, List.append_nil] at hlock
  rw [tblOkK_eq] at htbl
  have hg0 : Adv st0 fin := by rw [hfst]; exact adv_walkL X cl A.fs _ _ st0
  have hnf : NoFail fin := fun w hw ↦ by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hw)
    obtain ⟨ins, -, hok⟩ := lockstep_get hlock (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
    cases ins <;> simp [instrOk] at hok
  have S : ∀ σ es vs, Memory.walk σ (coreOf j).body = .ret es vs → SEnv j X cl q fin σ es vs := fun σ es vs hw ↦ {
    code := ⟨hlock, by rw [hX.1]; exact guest_fetches (End.fnOf_mem hj2), hX.2.2.1⟩
    sfx := by
      obtain ⟨l, h1, h2⟩ := hg0.gr
      have e1 : st0.out = [] := rfl
      have e2 : st0.pc = 0 := rfl
      rw [e1, List.append_nil] at h1
      rw [e2, Nat.zero_add] at h2
      exact ⟨by rw [h1, h2], [], by simp⟩
    nofail := hnf
    bad := Nat.eq_of_beq_eq_true hbad
    tbl := fun p hp ↦ by
      have := List.all_eq_true.mp htbl p hp
      revert this
      cases hs : slotTgt X p.2 with
      | none => intro h; cases h
      | some pc => intro h; exact ⟨pc, rfl, by rw [← getF_eq]; simpa using h⟩
    ctx := hX
    cl := fun v ↦ by rw [hcl, cellOf_mkT_eq hlen, hl]; rfl
    fs := hfs
    stat := rfl
    sites := rfl
    arms := rfl
    chains := rfl
    nx := by rw [hq]; show nextCells A.locs A.fs _ = _; rw [hl, hfs]
    loop := rfl
    name := rfl
    selfs := hselfs
    acs := rfl
    walk := hw
    last := hlast
    j1 := hj1
    jn := hj2 }
  simp only [finalC, Bool.and_eq_true] at hfin
  obtain ⟨hok0, hle⟩ := hfin
  have hWf : Weak fin fin := ⟨Grows.refl _, le_refl _, TblLe.refl _⟩
  have hnm0 : NmOk (coreOf j).params [] c0.nm := fun i hi ↦ by
    rcases addN_bit (q := q) _ 0 i hi with h | ⟨v, hv, hn, rfl⟩
    · simp [bit_eq] at h
    · rw [← isN_eq hn]; simp [hv]
  have key : ∀ σ es vs (hw : Memory.walk σ (coreOf j).body = .ret es vs),
      ConclW j X σ es vs (costW q.acs σ (coreOf j).body) (st0, c0) R [] (.ret es vs) :=
    fun σ es vs hw ↦ run_blk (S σ es vs hw) (coreOf j).body st0 c0 [] [] (.ret es vs) hw (by simp) (by simp [Out.evs])
      (fun e v h ↦ by cases h; exact ⟨rfl, rfl⟩) (Grows.refl _) hnm0 hWf hok0
  have hT : CplRunT j := by
    intro P Dk κ L hκ hjt htab fp hfp σ es vs hw hev kfps hdr hfh ck hkr hown
    have SE := S σ es vs hw
    have M : MEnv j L fp σ es vs kfps hdr ck P Dk := ⟨hκ, hjt, htab, hfp, hev, hfh, hkr, hown⟩
    have hS := statOk_of (L := L) (fp := fp) SE.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (SE.fs ▸ hf)
    have hsc0 : ScOk X L fp st0.sc := by
      refine ⟨fun hh ↦ ?_, fun c o k h ↦ ?_, fun c b e w h ↦ ?_⟩
      · have := statFpg_sound hS (hfp0 hh)
        rwa [Nat.add_zero] at this
      · simp [hst0, init, getF_eq, Trie.get] at h
      · simp [hst0, init, getF_eq, Trie.get] at h
    obtain ⟨r, c', hr, hbd, hd⟩ := (key σ es vs hw).2.2 L fp kfps hdr ck M hsc0 _ ((at_reg rfl).mpr rfl)
    rcases hd with ⟨hd, -⟩ | ⟨⟨e, he⟩, -⟩
    swap
    · cases he
    refine ⟨r, c', hd.1, ?_, fun op ↦ ?_, hd.2⟩
    · have : reg X fp st0.pc = ⟨addressOfIndex (fnOf j).entryPc, addressOfIndex fp⟩ := by
        simp only [reg, hst0, init, Nat.add_zero, hX.1]
      rw [← this]; exact hr
    · have h1 := hbd op
      have h2 : Eff c0 st0 op = 0 := by
        show c0.cnt.f op + spanC st0 st0 op = 0
        rw [spanC_refl]; simp only [hc0, c0Of, OpCounts.zero_f]
      have h3 : Eff R.2 R.1 op = R.2.cnt.f op := eff_base (endW_pc (walkLH_end q.fs _ _ st0 c0) hWf SE.nofail) op
      have h4 := OpCounts.le_sound hle op
      have h5 := kS_le_sum ck (calls ([] ++ (Out.ret es vs).evs)).length op
      have h6 : (plumbOf j).pmax.getD (opIdx op) 0 + costW q.acs σ (coreOf j).body op = pathCount j σ op := by
        unfold pathCount; rfl
      have h7 : kS ck (calls []).length op = 0 := kS_zero ck op
      dsimp only at h1
      omega
  exact ⟨hT.cplRun, hlast, fun σ es vs hw ↦ sitesApart_of_nodup (key σ es vs hw).2.1.1, hT⟩
