module

public import Guest.DecodeR.Main
public import Guest.DecodeR.Whir
import Guest.ValRef
import Guest.Data.ValNames.«main»

/-!
# The fast decoder, its readers off the sites

`decodeSites` is `decodeR` (`DecodeR/Decode.lean`) with `End.decode`'s readers replaced by readers
that take the dictionary as an argument and read every frame word at the sites' cells
(`DecodeR/Cells.lean`), never through the frame map's closure nor the table of every function's
cells: the IV and the statement (`decIvR`, `decStmtR`), the witness (`decWitR`: the
children with their proofs (`decKidR`, `vsPiR`), the raw leanXMSS and leanSPHINCS signatures, the
direct DA check, the batching's hints).

* `decWitR_eq`: off a dictionary whose logarithm is a logarithm, `decWitR` is `decWitN` at the
  frame map `framesR` (what `decodeR` reads);
* `decodeSites_eq_decodeR`: on a lane table of `2^8` to `2^63` powers, `decodeSites = decodeR`;
* **`decodeSites_eq`**: on a valid execution of the guest, `decodeSites` is `End.decode`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
  Common.Parameters
open LeanVM.Ram LeanVM.Guest.Functions LeanVM.Guest.Functions.Main LeanVM.Protocol
  LeanVM.Protocol.Verifier Common.Parameters Cost.Ram
open LeanVM.Guest.Located LeanVM.Node

@[expose] public section

variable {κ : ℕ}

/-! ## The witness -/

/-- The words of child `c`'s `verify_sub` call (`subArgs`). -/
def subArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : ℕ) : List E :=
  let pi := (mw T d L (val% «main» "child_pi")).limb 0
  [wordR d L (pi * addressOfIndex (2 * c)), wordR d L (pi * addressOfIndex (2 * c + 1)),
    mw T d L (val% «main» "fiat_shamir_iv[0]"), mw T d L (val% «main» "fiat_shamir_iv[1]"),
    mw T d L (val% «main» "g_squares"), mw T d L (val% «main» "child_fresh") * gen ^ (24 * c)]

/-- **Child `c`** (`decKid`): its statement, its proof's claim, its proof off its `verify_sub`
frame. -/
def decKidR (T : CellTabs) (W : WhirTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts : Array ℕ × Array ℕ) (c : ℕ) : Child :=
  ⟨kidStmtR T d L dl₀ tx ts c,
    fixedOfCells (wordsFromR d L
      ((mw T d L (val% «main» "child_fresh")).limb 0 * addressOfIndex (24 * c)) 24),
    vsPiR T W d L dl₀ (frR d (fn_idx% verify_sub) (subArgsR T d L c) [])⟩

/-- Children `c, c + 1, …`, `n` of them. -/
def kidsR (T : CellTabs) (W : WhirTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ)
    (tx ts : Array ℕ × Array ℕ) : ℕ → ℕ → List Child
  | 0, _ => []
  | n + 1, c => decKidR T W d L dl₀ tx ts c :: kidsR T W d L dl₀ tx ts n (c + 1)

/-- **`main`'s witness** (`decWitN`), the dictionary an argument. -/
def decWitR (T : CellTabs) (W : WhirTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) :
    NodeWitness :=
  let rg := regionsR T d L dl₀
  let nx := gLogR d dl₀ (mw T d L (val% «main» "meta[2]"))
  ⟨kidsR T W d L dl₀ rg.1 rg.2 (gLogR d dl₀ (mw T d L (val% «main» "meta[6]"))) 0,
    rawXmssR T d L rg.1 (l2ArgsR T d L) ((mw T d L (val% «main» "lx_table")).limb 0) nx
      1 0,
    rawSphincsR T d L rg.2 (mw T d L (val% «main» "lean_sphincs_table"))
      (mw T d L (val% «main» "byte_bits")) nx (gLogR d dl₀ (mw T d L (val% «main» "meta[5]"))) 0,
    daOptR T d L dl₀,
    aggHintsR T d L (frR d (fn_idx% aggregate_claims)
      (mwList T d L [val% «main» "meta[6]", val% «main» "child_pi", val% «main» "child_fresh",
        val% «main» "child_carried", val% «main» "defer_stmt", val% «main» "s63.e.s0#1"]) [])⟩

section Witness

variable {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀)) (hls : Lanes256 d)
  (L : MemoryImage κ)
include hdl hls

theorem decKidR_eq (c : ℕ) :
    decKidR cellTabs whirTabs d L dl₀ (regionsR cellTabs d L dl₀).1
        (regionsR cellTabs d L dl₀).2 c =
      decKid (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ vsPiOfN (rdR d L) (framesR d L (fn_idx% verify_sub) args []) (framesR d L)
          (cursorLenWith (dlR d dl₀))) c := by
  have hs : subArgsR cellTabs d L c = subArgs (rdR d L) (End.mainValWith (rdR d L)) c := by
    simp only [subArgsR, subArgs, mw_eq, cellAt_eq]
  rw [decKidR, decKid, kidStmtR_eq hdl L, hs, vsPiR_eq d hls, readCells_eq, limb0_mul_gen_pow,
    mw_eq]

theorem kidsR_eq : ∀ n c,
    kidsR cellTabs whirTabs d L dl₀ (regionsR cellTabs d L dl₀).1
        (regionsR cellTabs d L dl₀).2 n c =
      (List.range' c n).map (decKid (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ vsPiOfN (rdR d L) (framesR d L (fn_idx% verify_sub) args []) (framesR d L)
          (cursorLenWith (dlR d dl₀))))
  | 0, _ => rfl
  | n + 1, c => by
    rw [kidsR, kidsR_eq n (c + 1), List.range'_succ, List.map_cons, decKidR_eq hdl hls]

theorem rawXmssR_eq : ∀ n k,
    rawXmssR cellTabs d L (regionsR cellTabs d L dl₀).1 (l2ArgsR cellTabs d L)
        ((mw cellTabs d L (val% «main» "lx_table")).limb 0) n (gen ^ k) k =
      (List.range' k n).map (rawXmss (rdR d L) (End.mainValWith (rdR d L))
        (fun args ↦ xmssSigOfN (framesR d L (fn_idx% main_loop2) args [])))
  | 0, _ => rfl
  | n + 1, k => by
    rw [rawXmssR, gen_pow_succ, rawXmssR_eq n (k + 1), List.range'_succ, List.map_cons,
      regionsR_eq hdl L, slotIn_regionR (regionsR_fst hdl L), mw_eq, ← xmssAt_eq, l2ArgsR,
      mwList_eq, xmssSigR_eq hls]
    unfold rawXmss l2Args
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_map,
      Function.comp_def]

theorem rawSphincsR_eq : ∀ n j,
    rawSphincsR cellTabs d L (regionsR cellTabs d L dl₀).2
        (mw cellTabs d L (val% «main» "lean_sphincs_table"))
        (mw cellTabs d L (val% «main» "byte_bits"))
        (gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[2]"))) n j =
      (List.range' j n).map (rawSphincs (rdR d L) (End.mainValWith (rdR d L))
        (fun p ↦ sphincsSigOfN (framesR d L (fn_idx% verify_sig_lean_sphincs)
          [p, End.mainValWith (rdR d L) (.n (val% «main» "byte_bits"))] []) (framesR d L)))
  | 0, _ => rfl
  | n + 1, j => by
    rw [rawSphincsR, rawSphincsR_eq n (j + 1), List.range'_succ, List.map_cons]
    rw [regionsR_eq hdl L, slotIn_regionR (regionsR_snd hdl L), mw_eq, mw_eq,
      ← sphincsAt_eq, ← Value.gen_pow_eq_ofK, sphincsSigR_eq hls, gLogR_eq hdl, mw_eq]
    rfl

/-- **The witness off the sites is `decWitN`'s** at the frame map `framesR`. -/
theorem decWitR_eq :
    decWitR cellTabs whirTabs d L dl₀ =
      decWitN (End.mainValWith (rdR d L)) (rdR d L) (framesR d L) (cursorLenWith (dlR d dl₀)) := by
  unfold decWitR decWitN decWit
  dsimp only
  rw [NodeWitness.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [kidsR_eq hdl hls L, mw_eq, gLogR_eq hdl, ← List.range_eq_range']
    rfl
  · have h := rawXmssR_eq hdl hls L (gLogR d dl₀ (mw cellTabs d L (val% «main» "meta[2]"))) 0
    rw [pow_zero, ← List.range_eq_range'] at h
    rw [h, mw_eq, gLogR_eq hdl]
    rfl
  · rw [rawSphincsR_eq hdl hls L, ← List.range_eq_range', mw_eq,
      gLogR_eq hdl]
    rfl
  · unfold daOptR
    simp only [mw_eq, gLogR_eq hdl, dvWitR_eq hdl]
    rfl
  · rw [aggHintsR_eq, mwList_eq]
    rfl

end Witness

/-! ## The decoder -/

/-- **The fast decoder, its readers off the sites** (`decodeR`): the tables, the replay filing
the entries, then the readers, the dictionary an argument of each. -/
noncomputable def decodeSites (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram)
    (L : MemoryImage κ) (S : ℕ) : Node.Decoding :=
  let d := replayR dl₀ prog L genPows S (tablesR d κ prog) Registers.initial
  ⟨decIvR cellTabs d L, decStmtR cellTabs d L dl₀, decWitR cellTabs whirTabs d L dl₀⟩

/-- **On a lane table of `2^8` to `2^63` powers, `decodeSites` is `decodeR`.** -/
theorem decodeSites_eq_decodeR {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) (prog : LeanIsaProgram) (L : MemoryImage κ)
    (S : ℕ) (hm : max κ prog.logSize < 64) (h8 : 8 ≤ prog.logSize) :
    decodeSites d dl₀ prog L S = decodeR d dl₀ prog L S := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show max κ prog.logSize ≤ 63 by omega)
    omega
  obtain ⟨h0, hc0, -⟩ := tablesR_ok hl he hN
  have hd := (tables_replayR dl₀ prog L genPows S Registers.initial h0 hc0).1
  unfold decodeSites decodeR
  dsimp only
  have h256 : 256 ≤ 2 ^ max κ prog.logSize :=
    Nat.pow_le_pow_right (show 0 < 2 by omega) (show 8 ≤ max κ prog.logSize by omega)
  rw [decIvR_eq, decStmtR_eq (dlR_spec hd hN hdl),
    decWitR_eq (dlR_spec hd hN hdl) ⟨_, hd, hN, h256⟩]

/-- **On a valid execution of the guest, `decodeSites` is `End.decode`**, for any fallback logarithm
and any dictionary whose two tables are empty. -/
theorem decodeSites_eq {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) (hlim : WithinLimits t) :
    decodeSites d dl₀ guestProgram t.memory t.stepCount = End.decode t.memory := by
  have hκ30 : t.logMemorySize ≤ 30 := hlim.2
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  rw [decodeSites_eq_decodeR hl he hdl _ _ _ (by omega) (by omega), decodeR_eq hl he hdl hv hlim]

end

end LeanVM.Guest.DecodeR
