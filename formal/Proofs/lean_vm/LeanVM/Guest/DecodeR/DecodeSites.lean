module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.DecodeR.Main
public import LeanVM.Guest.DecodeR.Whir
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Bytecode
public import LeanVM.Guest.DecodeR.Bytes
public import LeanVM.Protocol.OpenDecodeFast

/-!
# The walk, a pass a level

`skelBytesF` is `skelBytes` with a phase's bytes computed a level at a time (`prunedOfOpeningsF`):
**`skelBytesF_eq`**, and `decoderBytesF_eq` for the deferring verifier's walk.
-/

@[expose] public section

namespace LeanVM.Guest.DecodeR

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1

/-- **The proof's bytes along a skeleton, a pass a level** (`skelBytes`). -/
def skelBytesF :
    List Op → List (Digest256 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes × Bytes
  | [], _, _, _ => ([], [])
  | .read :: sk, roots, x :: xs, os =>
    (x.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .sample :: sk, roots, xs, os => skelBytesF sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os =>
    (n.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    (digestBytes (digestFromHalves (x0, x1)) ++
        (skelBytesF sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).1,
      (skelBytesF sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).2)
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (_, h, _, r) =>
      ((skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2 ++ prunedOfOpeningsF h r phase)
    | none => ([], [])
  | _, _, _, _ => ([], [])

/-- **The walk a pass a level is the walk.** -/
theorem skelBytesF_eq (H : Bytes → Digest256) : ∀ (sk : List Op)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)),
    skelBytesF sk roots xs os = skelBytes H sk roots xs os := by
  intro sk
  induction sk with
  | nil => intro roots xs os; rw [skelBytesF, skelBytes]
  | cons op sk ih =>
    intro roots xs os
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | sample => rw [skelBytesF, skelBytes, ih]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF, skelBytes]
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes]
        rcases roots[i]? with _ | ⟨root, ht, w, r⟩
        · rfl
        · dsimp only
          rw [prunedOfOpeningsF_eq H root, ih]

/-- `decoderBytes`, a pass a level. -/
def decoderBytesF (bytecode : List K) (xs : List E) (os : List (List Opening)) : Bytes :=
  (skelBytesF (decoderSkel bytecode xs) [] xs os).1 ++
    (skelBytesF (decoderSkel bytecode xs) [] xs os).2

theorem decoderBytesF_eq (bytecode : List K) (xs : List E) (os : List (List Opening)) :
    decoderBytesF bytecode xs os = decoderBytes bytecode xs os := by
  rw [decoderBytesF, decoderBytes, skelBytesF_eq keccak256]

end LeanVM.Guest.DecodeR

end

/-!
# The fast decoder, its readers off the sites

`decodeSites` is `decodeR` (`DecodeR/Decode.lean`) with `End.decode`'s readers replaced by readers
that take the dictionary as an argument and read every frame word at the sites' cells
(`DecodeR/Cells.lean`), never through the frame map's closure nor the table of every function's
cells: the IV and the statement (`decIvR`, `decStmtR`), the witness (`decWitR`: the children, the
raw leanXMSS and leanSPHINCS signatures, the raw leanPCS statement's claims, the merge's claim
hashes, the direct DA check, the batching's hints).

A child's walk is computed once (`kidOutR`: what its `verify_sub` frame read, `vsPiR`, then the
walk of the verifier's skeleton a pass a level, `decoderBytesF`): its bytes are the child's proof
(`decKidR`).

* `decWitR_eq`: off a dictionary whose logarithm is a logarithm, `decWitR` of the children's walks
  is `decWitN` at the frame map `framesR` (what `decodeR` reads);
* `decodeSites_eq_decodeR`: on a lane table of `2^9` to `2^63` powers, `decodeSites = decodeR`;
* **`decodeSites_eq`**: on a valid execution of the guest, `decodeSites` is `End.decode`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Located LeanVM.Node LeanVM.Protocol.Compile

@[expose] public section

variable {κ : ℕ}

/-! ## The children -/

/-- The words of child `c`'s `verify_sub` call (`subArgs`). -/
def subArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : ℕ) : List E :=
  let pi := (mw T d L (val% «main» "child_pi")).limb 0
  [wordR d L (pi * addressOfIndex (2 * c)), wordR d L (pi * addressOfIndex (2 * c + 1)),
    mw T d L (val% «main» "fiat_shamir_iv[0]"), mw T d L (val% «main» "fiat_shamir_iv[1]"),
    mw T d L (val% «main» "g_squares"), mw T d L (val% «main» "child_fresh") * gen ^ (24 * c)]

/-- The walk of what a `verify_sub` frame read, a pass a level (`decoderBytes`). -/
def readOut (bytecode : List K) (r : Read) : Bytes := decoderBytesF bytecode r.scalars r.openings

/-- **Child `c`'s walk**: of what its `verify_sub` frame read (`vsPiR`). -/
def kidOutR (T : CellTabs) (W : WhirTabs) (bytecode : List K) (d : Dict) (L : MemoryImage κ)
    (dl₀ : K → Option ℕ) (c : ℕ) : Bytes :=
  readOut bytecode (vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) []))

/-- The walks of children `c, c + 1, …`, `n` of them. -/
def kidOutsR (T : CellTabs) (W : WhirTabs) (bytecode : List K) (d : Dict) (L : MemoryImage κ)
    (dl₀ : K → Option ℕ) : ℕ → ℕ → List Bytes
  | 0, _ => []
  | n + 1, c => kidOutR T W bytecode d L dl₀ c :: kidOutsR T W bytecode d L dl₀ n (c + 1)

/-- **Child `c`** (`decKid`): its statement, its proof's claim, its proof the bytes of its walk
`o`. -/
def decKidR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts tp : Array ℕ × Array ℕ) (o : Bytes) (c : ℕ) : Child :=
  ⟨kidStmtR T d L dl₀ tx ts tp c,
    fixedOfCells (wordsFromR d L
      ((mw T d L (val% «main» "child_fresh")).limb 0 * addressOfIndex (24 * c)) 24),
    o⟩

/-- The children of the walks `os`, the first one child `c`. -/
def kidsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts tp : Array ℕ × Array ℕ) : List Bytes → ℕ → List Child
  | [], _ => []
  | o :: os, c => decKidR T d L dl₀ tx ts tp o c :: kidsR T d L dl₀ tx ts tp os (c + 1)

/-! ## The witness -/

/-- **`main`'s witness** (`decWitN`), the dictionary an argument, its children of the walks
`outs`, the raw checks (`rawXmssR`, `rawSphincsR`), the raw leanPCS statement's claims
(`rawLeanPcsClaimsR`, its mark after the raw signatures'), the merge's claim hashes (`mergeOptR`, its
mark after the raw statement's). -/
def decWitR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (outs : List Bytes) : NodeWitness :=
  let rg := regionsR T d L dl₀
  { children := kidsR T d L dl₀ rg.1 rg.2.1 rg.2.2 outs 0
    xmssSignatures := rawXmssR T d L (rawXArgsR T d L)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[2]"))) 1
    sphincsSignatures := rawSphincsR T d L (rawSArgsR T d L)
      (gLogR d dl₀ (mw T d L (val% «main» "meta[5]"))) 1
    leanPcsClaims := rawLeanPcsClaimsR T d L dl₀ rg.2.2
      (gLogR d dl₀ (mw T d L (val% «main» "meta[2]")) +
        gLogR d dl₀ (mw T d L (val% «main» "meta[5]")))
    leanPcsMerge := mergeOptR T d L dl₀ rg.2.2
      (gLogR d dl₀ (mw T d L (val% «main» "meta[2]")) +
        gLogR d dl₀ (mw T d L (val% «main» "meta[5]")) + gLogR d dl₀ (mw T d L (val% «main» "meta[8]")))
    daMatrix := daOptR T d L dl₀
    batchingHints := aggHintsR T d L (frR d (fn_idx% aggregate_claims)
      (mwList T d L [val% «main» "n_children", val% «main» "child_pi", val% «main» "child_fresh",
        val% «main» "child_carried", val% «main» "defer_stmt"]) []) }

theorem subArgsR_eq (d : Dict) (L : MemoryImage κ) (c : ℕ) :
    subArgsR cellTabs d L c = subArgs (rdR d L) (End.mainValWith (rdR d L)) c := by
  simp only [subArgsR, subArgs, mw_eq d L, cellAt_eq d L]

/-- **A child's walk off the sites is `decoderBytes`** of what `vsPiOfN` reads at the frame map
`framesR`. -/
theorem kidOutR_eq {d : Dict} (hls : Lanes256 d) (dl₀ : K → Option ℕ) (L : MemoryImage κ)
    (bytecode : List K) (c : ℕ) :
    kidOutR cellTabs whirTabs bytecode d L dl₀ c =
      decoderBytes bytecode
        (vsPiOfN (rdR d L) (framesR d L (fn_idx% verify_sub)
          (subArgs (rdR d L) (End.mainValWith (rdR d L)) c) []) (framesR d L)
          (cursorLenWith (dlR d dl₀))).scalars
        (vsPiOfN (rdR d L) (framesR d L (fn_idx% verify_sub)
          (subArgs (rdR d L) (End.mainValWith (rdR d L)) c) []) (framesR d L)
          (cursorLenWith (dlR d dl₀))).openings := by
  rw [kidOutR, readOut, subArgsR_eq, vsPiR_eq d hls, decoderBytesF_eq]

section Witness

variable {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀)) (hls : Lanes512 d)
  (L : MemoryImage κ)
include hdl hls

theorem decKidR_eq (bytecode : List K) (c : ℕ) :
    decKidR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).1 (regionsR cellTabs d L dl₀).2.1
        (regionsR cellTabs d L dl₀).2.2 (kidOutR cellTabs whirTabs bytecode d L dl₀ c) c =
      decKid (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ kidBytesN bytecode (rdR d L) (framesR d L (fn_idx% verify_sub) args [])
          (framesR d L) (cursorLenWith (dlR d dl₀))) c := by
  have hp : kidOutR cellTabs whirTabs bytecode d L dl₀ c =
      kidBytesN bytecode (rdR d L) (framesR d L (fn_idx% verify_sub)
        (subArgs (rdR d L) (End.mainValWith (rdR d L)) c) []) (framesR d L)
        (cursorLenWith (dlR d dl₀)) := by
    rw [kidOutR_eq hls.lanes256]
    rfl
  rw [decKidR, decKid, kidStmtR_eq hdl L, hp, readCells_eq d L, limb0_mul_gen_pow, mw_eq d L]

theorem kidsR_eq (bytecode : List K) : ∀ n c,
    kidsR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).1 (regionsR cellTabs d L dl₀).2.1
        (regionsR cellTabs d L dl₀).2.2 (kidOutsR cellTabs whirTabs bytecode d L dl₀ n c) c =
      (List.range' c n).map (decKid (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ kidBytesN bytecode (rdR d L) (framesR d L (fn_idx% verify_sub) args [])
          (framesR d L) (cursorLenWith (dlR d dl₀))))
  | 0, _ => rfl
  | n + 1, c => by
    rw [kidOutsR, kidsR, kidsR_eq bytecode n (c + 1), List.range'_succ, List.map_cons,
      decKidR_eq hdl hls]

omit hdl hls in
theorem rawXmssR_eq (la : List E) : ∀ n k,
    rawXmssR cellTabs d L la n (gen ^ k) =
      (List.range' k n).map fun j ↦ xmssCheckR cellTabs d L (frR d (fn_idx% main_loop3) (gen ^ j :: la) [])
  | 0, _ => rfl
  | n + 1, k => by rw [rawXmssR, B1.gen_pow_mul_gen, rawXmssR_eq la n (k + 1), List.range'_succ, List.map_cons]

omit hdl hls in
theorem rawSphincsR_eq (la : List E) : ∀ n k,
    rawSphincsR cellTabs d L la n (gen ^ k) =
      (List.range' k n).map fun j ↦
        sphincsCheckR cellTabs d L (frR d (fn_idx% main_loop4) (gen ^ j :: la) [])
  | 0, _ => rfl
  | n + 1, k => by
    rw [rawSphincsR, B1.gen_pow_mul_gen, rawSphincsR_eq la n (k + 1), List.range'_succ, List.map_cons]

/-- **The raw leanPCS statement's claims off the sites are `rawLeanPcsClaims`'s** at the frame map
`framesR`. -/
theorem rawLeanPcsClaimsR_eq :
    rawLeanPcsClaimsR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).2.2
        (gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[2]")) +
          gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[5]"))) =
      rawLeanPcsClaims (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ LeanPcs.leanPcsWitOf (rdR d L)
          (framesR d L (fn_idx% «verify_lean_pcs_statement») args []) (framesR d L)) := by
  rw [regionsR_eq hdl L]
  simp only [rawLeanPcsClaimsR, rawLeanPcsClaims, rawLeanPcsSlot, leanPcsArgs, tabsR, tabsW, nRawX, nRawS, nRawP,
    slotIn_regionR (regionsR_thd hdl L), mw_eq d L, gLogR_eq hdl, leanPcsWitR_eq d hls L hdl]
  -- by `rw`: as a reduction, the kernel removes the mark's `+ 0` by evaluating the logarithms
  rw [Nat.add_zero]
  rfl

/-- **The merge's claim hashes off the sites are `decWit`'s** at the frame map `framesR`. -/
theorem mergeOptR_eq :
    mergeOptR cellTabs d L dl₀ (regionsR cellTabs d L dl₀).2.2
        (gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[2]")) +
          gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[5]")) +
          gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[8]"))) =
      leanPcsMergeOf (rdR d L) (End.mainValWith (rdR d L)) (fun args ↦
        B1.LeanPcs.mergeHashesOf (rdR d L) (framesR d L (fn_idx% «merge_lean_pcs_statements») args [])) := by
  rw [regionsR_eq hdl L]
  simp only [mergeOptR, leanPcsMergeOf, mergeArgs, mergeArgsAt, mergeSlot, tabsR, tabsW, nRawX, nRawS, nRawP, nMerge,
    slotIn_regionR (regionsR_thd hdl L), mw_eq d L, gLogR_eq hdl, mergeHashesR_eq d hls L]
  rfl

/-- **The witness off the sites is `decWitN`'s** at the frame map `framesR`. -/
theorem decWitR_eq (bytecode : List K) :
    decWitR cellTabs d L dl₀ (kidOutsR cellTabs whirTabs bytecode d L dl₀
        (gLogR d dl₀ (mw cellTabs d L (val% «main» "n_children"))) 0) =
      decWitN bytecode (End.mainValWith (rdR d L)) (rdR d L) (framesR d L)
        (cursorLenWith (dlR d dl₀)) := by
  have h1 : (1 : E) = gen ^ 0 := (pow_zero _).symm
  unfold decWitR decWitN decWit
  dsimp only
  rw [h1, rawXmssR_eq, rawSphincsR_eq, ← List.range_eq_range', ← List.range_eq_range']
  simp only [xmssCheckR_eq]
  simp only [sphincsCheckR_eq hls.lanes256]
  rw [NodeWitness.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kidsR_eq hdl hls L, mw_eq d L, gLogR_eq hdl, ← List.range_eq_range']
    rfl
  · simp only [rawXArgsR, mwList_eq d L, mw_eq d L, gLogR_eq hdl]
    rfl
  · simp only [rawSArgsR, tabsR, mwList_eq d L, mw_eq d L, gLogR_eq hdl]
    rfl
  · exact rawLeanPcsClaimsR_eq hdl hls L
  · exact mergeOptR_eq hdl hls L
  · unfold daOptR
    simp only [tabsR, mw_eq d L, gLogR_eq hdl, dvWitR_eq hdl]
    rfl
  · rw [aggHintsR_eq, mwList_eq d L]
    rfl

end Witness

/-! ## The decoder -/

/-- **The fast decoder, its readers off the sites** (`decodeR`): the tables, the replay filing
the entries, the children's walks, then the readers, the dictionary an argument of each. -/
noncomputable def decodeSites (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram)
    (L : MemoryImage κ) (S : ℕ) : Node.Decoding :=
  let d := replayR prog L genPows S (tablesR d κ prog) Registers.initial
  let outs := kidOutsR cellTabs whirTabs (bytecodeWords prog) d L dl₀
    (gLogR d dl₀ (mw cellTabs d L (val% «main» "n_children"))) 0
  ⟨decIvR cellTabs d L, decStmtR cellTabs d L dl₀, decWitR cellTabs d L dl₀ outs⟩

/-- **On a lane table of `2^9` to `2^63` powers, `decodeSites` is `decodeR`.** -/
theorem decodeSites_eq_decodeR {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (prog : LeanIsaProgram) (L : MemoryImage κ)
    (S : ℕ) (hm : max κ prog.logSize < 64) (h9 : 9 ≤ prog.logSize) :
    decodeSites d dl₀ prog L S = decodeR d dl₀ prog L S := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show max κ prog.logSize ≤ 63 by omega)
    omega
  obtain ⟨h0, hc0, -⟩ := tablesR_ok hl he hN
  have hd := (tables_replayR prog L genPows S Registers.initial h0 hc0).1
  unfold decodeSites decodeR
  dsimp only
  have h512 : 512 ≤ 2 ^ max κ prog.logSize :=
    Nat.pow_le_pow_right (show 0 < 2 by omega) (show 9 ≤ max κ prog.logSize by omega)
  rw [decIvR_eq, decStmtR_eq (dlR_spec hd hN hdl),
    decWitR_eq (dlR_spec hd hN hdl) ⟨_, hd, hN, h512⟩]

/-- **On a valid execution of the guest, `decodeSites` is `End.decode`**, for any fallback logarithm
and any dictionary whose two tables are empty. -/
theorem decodeSites_eq {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    decodeSites d dl₀ guestProgram t.memory t.stepCount = End.decode t.memory := by
  have hκ30 : t.logMemorySize ≤ 30 := hv.1.2.1
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  rw [decodeSites_eq_decodeR hl he hdl _ _ _ (by omega) (by omega), decodeR_eq hl he hdl hv]

end

end LeanVM.Guest.DecodeR
