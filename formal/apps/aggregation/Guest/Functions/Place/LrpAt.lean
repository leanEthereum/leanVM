/-
  Guest.Functions.Place.LrpAt

  `level_repeats` complete placed, with its pops: each repeat's hinted pair.
-/

module

public import Guest.Functions.Whir.LrpComplete
public import Guest.Functions.Whir.Facts
import Guest.Functions.Place.LoopAtE
import Guest.Functions.Da.LoopsComplete
public import Guest.Functions.Digest.LoopAtP
public import Guest.Functions.Place.HelperAtP

/-!
# `level_repeats`, placed with its pops

At a level of `n ≤ 2^κ` queries at `queries = g^eq`, with `R` repeats in memory (`LrpMem`), their
cells among the caller's words (`LrpReg`):

* `lrpLoop_completeAtEP`: the loop from the counter `1`, one frame per repeat and the tail of its
  last call, popping the repeats' pairs (`lrpPops`);
* `lrp_completeAtEP`: the function, its frame then the loop's words (the tail alone at `R = 0`, the
  call not entered: `guardedCall_completeAtEP`); `level_repeats_completeAtEP`: at the guest's
  function, in `lrpN` words.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The loop's block -/

/-- **What the placement reads of `level_repeats`' loop's block**: the next counter `x·g` and the
test `x·g + N` at its end, flat statements, atoms placing nothing, one hinted pair, and the loads
of the opener's and the repeat's marks, positions and folds. -/
theorem lrpPre_chk :
    genMulOk (atomsIn (lrpLoopA ++ osLoopTailA 19)) (.n (19 + 4)) (.n 0) = true ∧
      addOf (atomsIn (lrpLoopA ++ osLoopTailA 19)) (.n (19 + 2)) = some (.n (19 + 1), .n 1) ∧
      genMulOk (atomsIn (lrpLoopA ++ osLoopTailA 19)) (.n (19 + 1)) (.n 0) = true ∧
      (lrpLoopA ++ osLoopTailA 19).all Digest.Stmt.flat = true ∧
      (lrpLoopA ++ osLoopTailA 19).all isAtomS = true ∧
      (atomsIn (lrpLoopA ++ osLoopTailA 19)).all atomUnplaced = true ∧
      (lrpLoopA ++ osLoopTailA 19).filterMap Main.Stmt.popS =
        [some ("merkle_repeats", .stack [.n 4, .n 5])] ∧
      (lrpLoopA ++ osLoopTailA 19).filterMap Stmt.loadS =
        [(.n 13, qMark), (.n 12, qMark), (.n 13, 0), (.n 12, 0), (.n 13, qFold), (.n 12, qFold)] := by
  decide +kernel

/-- `level_repeats`' loop has a loop helper's shape, its block `lrpLoopA` and the step. -/
theorem lrpLoop_static {loop : FnId} {fn : Fn} (hps : fn.params = osParams 4)
    (hb : fn.body = lrpLoopBody loop) :
    loopShapeF fn loop = true ∧ loopPre fn = lrpLoopA ++ osLoopTailA 19 := by
  rw [lrpLoopBody_split] at hb
  obtain ⟨c1, c2, c3, cF, -⟩ := lrpPre_chk
  exact ⟨loopShapeF_of_body hb cF (by rw [hps]; decide) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) c1 c2 c3, Da.loopPre_of_body hb cF⟩

/-- **The cells `level_repeats` reads lie in `Rg`**: of each repeat and its opener, in the queries'
buffer at word `eq`, the position, the mark and the fold. -/
def LrpReg (Rg : ℕ → Prop) (eq R : ℕ) (other opener : ℕ → ℕ) : Prop :=
  ∀ r < R, ∀ off ∈ [0, qMark, qFold], Rg (eq + opener r + off) ∧ Rg (eq + other r + off)

/-- **The repeats' entries**: repeat `r`'s hinted pair, itself then its opener. -/
noncomputable def lrpPops (R : ℕ) (other opener : ℕ → ℕ) : List Pop :=
  (List.range R).map fun r ↦ ("merkle_repeats", [gen ^ other r, gen ^ opener r])

/-- **The loop's block at the counter `g^d`**, popping repeat `d`'s pair. -/
theorem lrp_blocks {fn : Fn} (hps : fn.params = osParams 4)
    (hpre : loopPre fn = lrpLoopA ++ osLoopTailA 19) {κ : ℕ} {Lin : Layout} {eq n R : ℕ}
    {other opener : ℕ → ℕ} (hn : n ≤ 2 ^ κ) (hlt : ∀ r < R, other r < n ∧ opener r < n)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → LrpMem rd (ofK (addressOfIndex eq)) R other opener)
    (hreg : LrpReg (RegionL Lin) eq R other opener) :
    ∀ d < R, LoopBlockInP κ fn Lin d (gen ^ R) [gen ^ (n - 1), ofK (addressOfIndex eq)]
      [("merkle_repeats", [gen ^ other d, gen ^ opener d])] := by
  intro d hd rd hlow hLin
  obtain ⟨h1, hm, ⟨x, hxo, hxr⟩, f, hfo, hfr⟩ := hmem rd hlow hLin d hd
  obtain ⟨e1, e2, -, -⟩ := lrpLoop_iter hlow hn (N := gen ^ R) (hlt d hd).1 (hlt d hd).2 h1 hm
    hxo hxr hfo hfr (C := coreProgram.Rel rd)
  obtain ⟨-, -, -, -, -, -, cP, cL⟩ := lrpPre_chk
  have key : ∀ j off : ℕ, RegionL Lin (eq + j + off) → ∃ i,
      (ofK (addressOfIndex eq) * gen ^ j).limb 0 * addressOfIndex off = addressOfIndex i ∧
        RegionL Lin i :=
    fun j off h ↦ ⟨_, by rw [ofK_addr_mul_gen_pow, Main.addr_ofK], h⟩
  refine ⟨Val.ofArgs (lrpVals rd (ofK (addressOfIndex eq)) (gen ^ R) n d (other d) (opener d) x f),
    by rw [hps]; exact e1, by rw [hpre]; exact allOk_atoms e2, ?_, ?_⟩
  · rw [hpre, cL]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key (opener d) qMark (hreg d hd qMark (by simp)).1
    · exact key (other d) qMark (hreg d hd qMark (by simp)).2
    · exact key (opener d) 0 (hreg d hd 0 (by simp)).1
    · exact key (other d) 0 (hreg d hd 0 (by simp)).2
    · exact key (opener d) qFold (hreg d hd qFold (by simp)).1
    · exact key (other d) qFold (hreg d hd qFold (by simp)).2
  · rw [hpre]
    unfold blockPops
    rw [cP]
    rfl

/-! ## The loop and the function -/

/-- **`level_repeats`' loop is complete, placed, with its pops**: from the counter `1`, by a tree of
exactly one frame per repeat and the tail of its last call. -/
theorem lrpLoop_completeAtEP {loop : FnId} (hloop : FnIs loop (osParams 4) (lrpLoopBody loop))
    {κ : ℕ} {Lin : Layout} {eq n R : ℕ} {other opener : ℕ → ℕ} (hn : n ≤ 2 ^ κ) (hR : R < 2 ^ 34)
    (hR0 : 0 < R) (hlt : ∀ r < R, other r < n ∧ opener r < n)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → LrpMem rd (ofK (addressOfIndex eq)) R other opener)
    (hreg : LrpReg (RegionL Lin) eq R other opener) :
    CompleteAtEP fs cert κ loop Lin [1, gen ^ R, gen ^ (n - 1), ofK (addressOfIndex eq)]
      (Returns []) (R * fs loop + fs (tailKey loop)) (fun _ ↦ lrpPops R other opener) := by
  obtain ⟨fn, hf, hps, hb⟩ := hloop
  obtain ⟨hshape, hpre⟩ := lrpLoop_static hps hb
  obtain ⟨-, -, -, -, cA, cU, -⟩ := lrpPre_chk
  have h := loopA_completeAtEP fs cert hf hshape (by rw [hpre]; exact cA) (by rw [hpre]; exact cU)
    (Lin := Lin) (κ := κ) (N := gen ^ R) (rest := [gen ^ (n - 1), ofK (addressOfIndex eq)]) (m := R)
    rfl hR (lrp_blocks hps hpre hn hlt hmem hreg) 0 hR0
  rw [pow_zero, Nat.sub_zero, ← List.range_eq_range', ← List.map_eq_flatMap] at h
  exact h

/-- **`level_repeats` is complete, placed, with its pops**: at `queries = g^eq`, `R` repeats and
`n ≤ 2^κ` queries, by a tree of exactly its frame and the loop's words, popping the repeats'
pairs. -/
theorem lrp_completeAtEP {name loop : FnId} (hf : FnIs name (osParams 3) (lrpBody loop))
    (hloop : FnIs loop (osParams 4) (lrpLoopBody loop)) {κ : ℕ} {Lin : Layout} {eq n R : ℕ}
    {other opener : ℕ → ℕ} (hn : n ≤ 2 ^ κ) (hR : R < 2 ^ 34)
    (hlt : ∀ r < R, other r < n ∧ opener r < n)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → LrpMem rd (ofK (addressOfIndex eq)) R other opener)
    (hreg : LrpReg (RegionL Lin) eq R other opener) :
    CompleteAtEP fs cert κ name Lin [ofK (addressOfIndex eq), gen ^ R, gen ^ (n - 1)] (Returns [])
      (fs name + (R * fs loop + fs (tailKey loop))) (fun _ ↦ lrpPops R other opener) := by
  -- the two functions differ: their parameters do
  have hne : loop ≠ name := by
    rintro rfl
    obtain ⟨fn, h1, p1, -⟩ := hf
    obtain ⟨fl, h2, p2, -⟩ := hloop
    rw [h1] at h2
    cases h2
    exact absurd (p1.symm.trans p2) (by decide)
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  have hg0 : gw 0 = 1 := by rw [Whir.gw_eq (by decide), pow_zero]
  refine guardedCall_completeAtEP fs cert hfind hne
    (pre := [osCst 3 (gw 0), osAdd 4 3 1, osCst 5 (gw 0)]) (c := .n 4)
    (cargs := [.n 5, .n 1, .n 2, .n 0]) (by rw [hbody]; rfl) rfl rfl rfl rfl rfl rfl
    (σ := Val.ofArgs [ofK (addressOfIndex eq), gen ^ R, gen ^ (n - 1), 1, 1 + gen ^ R, 1])
    (congrArg _ hps) (fun rd a ha ↦ ?_) ?_
    (fun h0 ↦ lrpLoop_completeAtEP fs cert hloop hn hR
      (Nat.pos_of_ne_zero fun h ↦ h0 ((one_add_gen_pow_eq_zero hR).mpr h)) hlt hmem hreg)
    (fun h0 ↦ ?_)
  · have ha' : a ∈ [Atom.const (.n 3) (gw 0), .add (.n 4) (.n 3) (.n 1), .const (.n 5) (gw 0)] := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl
    · rw [holds_const, hg0]
      rfl
    · rw [holds_add]
      rfl
    · rw [holds_const, hg0]
      rfl
  · have := isInK_add (gen_pow_isInK 0) (gen_pow_isInK R)
    rwa [pow_zero] at this
  · obtain rfl := (one_add_gen_pow_eq_zero hR).mp h0
    simp [lrpPops]

/-- `level_repeats`' words at `R` repeats: its frame, the loop's `R` frames and the tail of its last
call (of the call not entered, at `R = 0`). -/
def lrpN (R : ℕ) : ℕ := fs levelRepeatsName + (R * fs lrpLoop + fs (tailKey lrpLoop))

/-- **The guest's `level_repeats` is complete, placed, with its pops**, by a tree of exactly `lrpN`
words. -/
theorem level_repeats_completeAtEP {κ : ℕ} {Lin : Layout} {eq n R : ℕ} {other opener : ℕ → ℕ}
    (hn : n ≤ 2 ^ κ) (hR : R < 2 ^ 34) (hlt : ∀ r < R, other r < n ∧ opener r < n)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → LrpMem rd (ofK (addressOfIndex eq)) R other opener)
    (hreg : LrpReg (RegionL Lin) eq R other opener) :
    CompleteAtEP fs cert κ levelRepeatsName Lin [ofK (addressOfIndex eq), gen ^ R, gen ^ (n - 1)]
      (Returns []) (lrpN fs R) (fun _ ↦ lrpPops R other opener) :=
  lrp_completeAtEP fs cert lrp_fn.1 lrp_fn.2 hn hR hlt hmem hreg

end
end LeanVM.Guest.Functions
