/-
  LeanVM.Guest.B1.Sig.XmssPops

  `verify_lean_xmss` inline in `main_loop2`, completely: its statements hold of the honest words and
  pop the signature's witness pushes.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.B1.Sig.XmssComplete
public import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.B1.Sig.XmssLinks
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
-- Read by the decided facts; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

/-!
# `verify_lean_xmss`, its pops

`xSeg`'s top level is atoms and `match`es whose arms pop alike (`x_topOk`, decided: each group's arm
pops its four chains' hinted values, each window's arm its eight siblings'), so under a valuation
taking an arm at each dispatch it falls through popping its items (`topOkC_splicePops`): the claim's
cells, the index's shifts, the windows, the stream, `R`'s hinted value, the digit groups, then the
chains' and the siblings' hinted values (`x_topItems`), whose words are the names' (`x_terms`,
`xmss_fallPops`). The honest words pop the signature's hints, each hinted value with no words
(`xh_pops`: `xmssPops`), which match them (`xmssPops_match`), and with `xmssRef_honest`,
`verify_lean_xmss_complete`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `verify_lean_xmss`'s pops -/

/-- The first values of the witness hints' runs in `main_loop2`: the claim's cells, the index's
shifts, the windows, the stream, the digit groups. -/
abbrev xvC : ℕ := val% «main_loop2» "c[0]"
abbrev xvHis : ℕ := val% «main_loop2» "his[0]"
abbrev xvWin : ℕ := val% «main_loop2» "windows[0]"
abbrev xvSt : ℕ := val% «main_loop2» "stream[0]"
abbrev xvGrp : ℕ := val% «main_loop2» "groups[0]"

/-- A run of `n` frame cells from `base`. -/
def xRun (base n : ℕ) : Dest := .stack ((List.range n).map fun i => .n (base + i))

/-- The items `verify_lean_xmss` pops, at top level: the claim's cells, the index's shifts, the
windows, the stream, `R`'s hinted value, the digit groups, then each group's four chains' and each
window's eight siblings' hinted values. -/
def xItems : List (String × Dest) :=
  [("lx_claim", xRun xvC 8), ("lx_index", xRun xvHis 4), ("lx_windows", xRun xvWin 4),
    ("lx_stream", xRun xvSt 83), ("lx_rand", .stack []), ("lx_digits", xRun xvGrp 18)] ++
    List.replicate 72 ("wots_chain", .stack []) ++ List.replicate 32 ("lx_sib", .stack [])

/-- The dispatches: the groups', then the windows'. -/
def xMatchVals : List (V × ℕ) :=
  (List.range 18).map (fun g => (.n (xvGrp + g), 256)) ++ (List.range 4).map fun w => (.n (xvWin + w), 256)

/-- The words those values take, as the names' terms. -/
def xWitTerms : List (ℕ × Tm XName) :=
  (List.range 8).map (fun i => (xvC + i, .v (.c i))) ++
    (List.range 4).map (fun w => (xvHis + w, .v (.his w))) ++
    (List.range 4).map (fun w => (xvWin + w, .v (.win w))) ++
    (List.range 83).map (fun m => (xvSt + m, stCell m)) ++
    (List.range 18).map (fun g => (xvGrp + g, .v (.grp g)))

theorem x_topOk : topOkC xSeg = true := by decide +kernel

theorem x_topItems : topItems xSeg = xItems.map some := by decide +kernel

theorem x_topMatches : topMatchesC xSeg = xMatchVals := by decide +kernel

theorem x_terms : termsOk xMap xWitTerms = true := by decide +kernel

/-- **The entries `verify_lean_xmss` pops**, from the names' words, each hinted value's with none. -/
def xSegPops (ρ : XName → E) : List Pop :=
  [("lx_claim", (List.range 8).map fun i => ρ (.c i)),
    ("lx_index", (List.range 4).map fun w => ρ (.his w)),
    ("lx_windows", (List.range 4).map fun w => ρ (.win w)),
    ("lx_stream", (List.range 83).map fun m => (stCell m).eval ρ), ("lx_rand", []),
    ("lx_digits", (List.range 18).map fun g => ρ (.grp g))] ++
    List.replicate 72 ("wots_chain", []) ++ List.replicate 32 ("lx_sib", [])

theorem x_terms_range : (xWitTerms.all fun p => xLo ≤ p.1 && p.1 < xHi) = true := by decide

section Mem
open List
theorem mem_c {i : ℕ} (h : i < 8) : (xvC + i, .v (.c i)) ∈ xWitTerms :=
  mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
    (mem_map.mpr ⟨i, mem_range.mpr h, rfl⟩))))
theorem mem_his {w : ℕ} (h : w < 4) : (xvHis + w, .v (.his w)) ∈ xWitTerms :=
  mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _
    (mem_map.mpr ⟨w, mem_range.mpr h, rfl⟩))))
theorem mem_win {w : ℕ} (h : w < 4) : (xvWin + w, .v (.win w)) ∈ xWitTerms :=
  mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_map.mpr ⟨w, mem_range.mpr h, rfl⟩)))
theorem mem_st {k : ℕ} (h : k < 83) : (xvSt + k, stCell k) ∈ xWitTerms :=
  mem_append_left _ (mem_append_right _ (mem_map.mpr ⟨k, mem_range.mpr h, rfl⟩))
theorem mem_grp {g : ℕ} (h : g < 18) : (xvGrp + g, .v (.grp g)) ∈ xWitTerms :=
  mem_append_right _ (mem_map.mpr ⟨g, mem_range.mpr h, rfl⟩)
end Mem

/-- **`verify_lean_xmss` pops its items**: under a valuation agreeing below `xHi` with
`xPatch σ ρ`, the dispatches each taking an arm, the statements fall through popping `xSegPops ρ`. -/
theorem xmss_fallPops {rd : Reader} {σ σ'' : Val} {ρ : XName → E}
    (hag : AgreeBelow xHi (xPatch σ ρ) σ'')
    (hgrp : ∀ g < 18, ∃ k < 256, ρ (.grp g) = ofK (addressOfIndex k))
    (hwin : ∀ w < 4, ∃ k < 256, ρ (.win w) = ofK (addressOfIndex k)) :
    FallPops rd σ'' xSeg (xSegPops ρ) := by
  have hv : ∀ k t, (k, t) ∈ xWitTerms → σ'' (.n k) = t.eval ρ := by
    intro k t hk
    have hb : xLo ≤ k ∧ k < xHi := by
      simpa using List.all_eq_true.mp x_terms_range _ hk
    rw [← hag k hb.2, xPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
    exact termsOk_sound x_terms ρ hk
  have h := topOkC_splicePops (rd := rd) (σ := σ'') xSeg [] x_topOk
    (by rw [x_topItems, ← List.append_nil (xItems.map some), nCalls_some_append]; rfl) (by
      rw [x_topMatches]
      intro p hp
      simp only [xMatchVals, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨g, hg, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨k, hk, e⟩ := hgrp g hg
        exact ⟨k, hk, by omega, by rw [hv _ _ (mem_grp hg)]; exact e⟩
      · obtain ⟨k, hk, e⟩ := hwin w hw
        exact ⟨k, hk, by omega, by rw [hv _ _ (mem_win hw)]; exact e⟩)
  rw [x_topItems, itemPops_some] at h
  refine fallPops_of_splicePops (h.congr_pops ?_)
  have hrun : ∀ (base n : ℕ) (f : ℕ → Tm XName), (∀ i < n, (base + i, f i) ∈ xWitTerms) →
      (xRun base n).words rd σ'' = (List.range n).map fun i => (f i).eval ρ := by
    intro base n f hf
    simp only [xRun, Dest.words, List.map_map]
    exact List.map_congr_left fun i hi => hv _ _ (hf i (List.mem_range.mp hi))
  simp only [xItems, xSegPops, List.map_append, List.map_cons, List.map_nil, List.map_replicate, itemPop,
    hrun _ _ _ fun _ h => mem_c h, hrun _ _ _ fun _ h => mem_his h, hrun _ _ _ fun _ h => mem_win h,
    hrun _ _ _ fun _ h => mem_st h, hrun _ _ _ fun _ h => mem_grp h]
  rfl

/-! ## The honest pushes -/

/-- The streams of a leanXMSS signature's `KECCAK` hinted values. -/
def xFreeStreams : List String := ["lx_rand", "wots_chain", "lx_sib"]

/-- **A leanXMSS signature's hints as the guest pops them**: each hinted value's with no words. -/
def xmssPops (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields) : List Pop :=
  freeMute xFreeStreams (Prover.xmssHints pk m sig)

/-- **They match the hints**, entry by entry. -/
theorem xmssPops_match (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields) :
    PopsMatch (xmssPops pk m sig) (Prover.xmssHints pk m sig) := by
  refine freeMute_match fun q hq hc => ?_
  unfold Prover.xmssHints at hq
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_nil_iff, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩) | ⟨l, -, rfl⟩
  rotate_left 4
  · exact valueCells_length _
  rotate_left 1
  · exact valueCells_length _
  · exact valueCells_length _
  all_goals simp (config := { decide := true }) only [xFreeStreams, List.contains_cons, List.contains_nil] at hc

theorem xmssPops_sameStreams (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields) :
    SameStreams (xmssPops pk m sig) (Prover.xmssHints pk m sig) :=
  (xmssPops_match pk m sig).sameStreams

section HonestPushes

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

theorem xh_claim_cells : (List.range 8).map (fun i => xHonest read pk m sig p (.c i)) =
    Node.LeanXmssClaim.cells (pk.toPublicKey, m) := by
  simp only [xHonest]
  rfl

theorem xh_stream : (List.range 83).map (fun k => (stCell k).eval (xHonest read pk m sig p)) =
    Prover.wotsStream (xhEnds pk m sig) :=
  stream_cells (by rw [xhEnds, List.length_map, List.length_finRange]; rfl) _ fun _ _ => rfl

theorem xh_digits : (List.range 18).map (fun g => xHonest read pk m sig p (.grp g)) =
    (Prover.digitHints Prover.digitGroup ((List.finRange LeanXmss.chainCount).map fun i ↦
      (HashSig.digestDigits (xhD pk m sig) i : HashSig.WinternitzDigit).val)).flatten := by
  rw [← digits_groups (n := LeanXmss.chainCount) rfl]
  rfl

/-- **The honest words pop the signature's hints**, each hinted value's with no words. -/
theorem xh_pops : xSegPops (xHonest read pk m sig p) = xmssPops pk m sig := by
  rw [xSegPops, xh_claim_cells, xh_stream, xh_digits]
  simp only [xmssPops, freeMute, Prover.xmssHints, List.map_append, List.map_cons, List.map_nil, List.map_map,
    xFreeStreams]
  simp (config := { decide := true }) only [List.contains_cons, List.contains_nil, ↓reduceIte, Function.comp_def]
  rw [List.map_const', List.map_const', List.length_finRange, List.length_finRange]
  rfl

end HonestPushes

/-! ## `verify_lean_xmss`, complete -/

/-- **`verify_lean_xmss` is complete**: on the free reader of a memory holding its first `256`
words and, at the pointer, the claim of `(pk, m)`, when `sig` verifies `m` under `pk`, its
statements hold of `xPatch σ (xHonest ..)`, which changes `σ` only on `xLo ..< xHi`, and under any
valuation agreeing with it below `xHi` they pop exactly `xmssPops pk m sig` (`xmssPops_match`: the
signature's hints). -/
theorem verify_lean_xmss_complete {C : CallRel} {read : K → Option E} {σ : Val}
    {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message} {sig : LeanXmss.SignatureFields}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hc : XClaimAt read (σ xSigner) (Node.LeanXmssClaim.toClaim (pk.toPublicKey, m)))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Completes C (Reader.freeOf read) xLo xHi xSeg σ fun σ' =>
      σ' = xPatch σ (xHonest read pk m sig (σ xSigner)) ∧
        ∀ σ'', AgreeBelow xHi σ' σ'' → FallPops (Reader.freeOf read) σ'' xSeg (xmssPops pk m sig) := by
  refine (xmss_complete_of_sat (xmssRef_honest hm hc hv) rfl).mono le_rfl le_rfl fun σ' h =>
    ⟨h, fun σ'' hag => ?_⟩
  subst h
  rw [← xh_pops (read := read) (p := σ xSigner)]
  exact xmss_fallPops hag (fun g _ => ⟨_, xhByte_lt g, LeanVM.Guest.Value.gen_pow_eq_ofK _⟩)
    (fun w _ => ⟨_, xhWin_lt w, LeanVM.Guest.Value.gen_pow_eq_ofK _⟩)

end
end LeanVM.Guest.B1.Sig
