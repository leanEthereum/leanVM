/-
  LeanVM.Guest.B1.Sig.XmssSegPops

  The witness-stream entries leanXMSS's check inline in `main_loop2` pops: on every valuation
  holding the values its completeness hints (`XSegVals`), the leaf index's shifts and windows, the
  randomizer, the digit words, the chains' starts and the siblings (`xSegPops`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegComplete
public import LeanVM.Guest.B1.Sig.XmssWinPops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# The check's pops

* `sCodewordT_pops`: the codeword pops its digit words, then each group's chains' starts in the arm
  its digits take;
* `sCore_pops`: the check after its digest pops its digit words, its `64` starts and its `32`
  siblings (`corePops`);
* `sPrologue_pops`, `sDigest_pops`: the shifts and windows, the randomizer;
* `xSeg_pops`, `verify_lean_xmss_complete_pops_of`: the check pops `xSegPops` on every valuation
  agreeing below its end with the completing one.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-! ## The codeword -/

theorem lxChains_flatMap {α : Type} (F : Nat → α) :
    (List.range 16).flatMap (fun q => (List.range 4).map fun t => F (4 * q + t)) =
      (List.range 64).map F := by
  have h : (List.range 16).flatMap (fun q => (List.range 4).map fun t => 4 * q + t) = List.range 64 := by
    decide
  rw [← h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem lxLevels_flatMap {α : Type} (F : Nat → α) :
    (List.range 4).flatMap (fun w => (List.range 8).map fun r => F (8 * w + r)) =
      (List.range 32).map F := by
  have h : (List.range 4).flatMap (fun w => (List.range 8).map fun r => 8 * w + r) = List.range 32 := by
    decide
  rw [← h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- **The codeword pops its digit words, then its chains' starts** in the arms its digits `K` take. -/
theorem sCodewordT_pops {W : WotsT} (hW : StepQuiet W) (target : E) (d0 : V) (dg : Nat) {σ : Val}
    {K : Nat → Nat} (hK : ∀ p < 16, K p < 256)
    (hx : ∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (K q))) :
    FallPops rd σ (sCodewordT W target d0 dg).1
      (("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (K q))) ::
        (List.range 16).flatMap fun q => (List.range 4).map fun t =>
          startPop (σ (sgPos W (dg + 75) K q t))) := by
  rw [sCodewordT_fst]
  have e : (runV dg 16).map σ = (List.range 16).map fun q => ofK (addressOfIndex (K q)) := by
    rw [runV, List.map_map]
    exact List.map_congr_left fun q hq => hx q (List.mem_range.mp hq)
  have hh : FallPops rd σ [hintW "lx_digits" (runV dg 16)]
      [("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (K q)))] := by
    rw [← e]
    exact FallPops.atom _
  have hm : FallPops rd σ ((List.range 16).map fun q => sgMatch W dg (dg + 75) q)
      ((List.range 16).flatMap fun q => (List.range 4).map fun t => startPop (σ (sgPos W (dg + 75) K q t))) :=
    fallPops_map _ _ _ fun q hq => by
      have hq' := List.mem_range.mp hq
      have hkq : K q < 4 ^ 4 := hK q hq'
      obtain ⟨hl, he⟩ := groupArmsT_getElem W (q == 0) (sSt W (dg + 75) q).1 (sSt W (dg + 75) q).2.1
        (sSt W (dg + 75) q).2.2 (first := 4 * q) hkq
      refine FallPops.match_ hl (by have := hK q hq'; omega) (hx q hq') ?_
      rw [he]
      exact armT_pops hW σ _ _ _ _ _ _ _ _ _ _
  have hc : quiet (sDigitChecks dg) = true := quiet_flatMap _ (fun _ => rfl) _
  -- A generic shape: `simp` on the instantiated pops leaves the kernel unfolding the arms.
  have e : ∀ {α : Type} (x : α) (F : List α), [x] ++ ([] ++ ([] ++ (F ++ []))) = x :: F := by
    intros; simp only [List.nil_append, List.append_nil, List.singleton_append]
  exact FallPops.congr_pops (hh.append ((fallPops_quiet σ hc).append ((fallPops_quiet σ rfl).append
    (hm.append (fallPops_quiet σ rfl))))) (e _ _)

/-! ## The check after its digest -/

/-- The check's pops after its digest: its digit words (the groups of `N`), its chains' starts
`vals`, its siblings `sibs`. -/
def corePops (N : Nat) (vals sibs : Nat → E) : List Pop :=
  (("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (lxK N q))) ::
    (List.range 64).map fun i => startPop (vals i)) ++ lxPathPops 32 sibs

theorem sW_quiet (b : Nat) : StepQuiet (sW b) := fun i _ _ _ _ => by
  show quiet (if i = 0 then _ else _) = true
  split <;> rfl

/-- **The check after its digest pops its digit words, its starts and its siblings**, from any
valuation holding them. -/
theorem sCore_pops {b : Nat} {σ : Val} {L N : Nat}
    (hwin : ∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w)))
    (hd : ∀ q < 16, σ (.n (sA b + 6 + q)) = ofK (addressOfIndex (lxK N q))) {vals sibs : Nat → E}
    (hs : ∀ i < 64, σ (sStart (sW b) σ (sA b + 6) (sA b + 6 + 75) i) = vals i)
    (hp : ∀ l < 32, sSibAt σ b l = sibs l) :
    FallPops rd σ (sCore b) (corePops N vals sibs) := by
  have hcw := sCodewordT_pops (rd := rd) (sW_quiet b) xTarget (sD0 b) (sA b + 6)
    (fun p _ => lxK_lt N p) hd
  have hst : ((List.range 16).flatMap fun q => (List.range 4).map fun t =>
      startPop (σ (sgPos (sW b) (sA b + 6 + 75) (lxK N) q t))) =
      (List.range 64).map fun i => startPop (vals i) := by
    rw [← lxChains_flatMap]
    refine List.flatMap_congr fun q hq => List.map_congr_left fun t ht => ?_
    have hq' := List.mem_range.mp hq
    have ht' := List.mem_range.mp ht
    have hi : 4 * q + t < 64 := by omega
    rw [← hs _ hi, sStart_eq_sgPos (sW b) σ (fun p _ => lxK_lt N p) hd hi,
      show (4 * q + t) / 4 = q by omega, show (4 * q + t) % 4 = t by omega]
  rw [hst, show sCodewordT (sW b) xTarget (sD0 b) (sA b + 6) = sCw b from rfl] at hcw
  have hkw : ∀ w < 4, sKw σ w = lxWin L w := fun w hw => logG_eq (lxWin_lt L w) (by norm_num) (hwin w hw)
  have hpath := lxWindowsT_pops (rd := rd) hwin (fun w r => sibs (8 * w + r)) 4 0 (.n (sLeafK b).2.2)
    (sLeafK b).2.1 (by omega) (fun j hj r hr => by
      have := hp (8 * j + r) (by omega)
      unfold sSibAt at this
      rw [show (8 * j + r) / 8 = j by omega, show (8 * j + r) % 8 = r by omega, hkw j hj] at this
      simp only [Nat.zero_add]
      exact this)
  have epath : ((List.range 4).flatMap fun j => lxPathPops 8 fun r => sibs (8 * (0 + j) + r)) =
      lxPathPops 32 sibs := by
    simp only [lxPathPops, Nat.zero_add]
    exact lxLevels_flatMap fun l => (("lx_path", [sibs l]) : Pop)
  rw [epath, show lxWindowsT 4 0 (.n (sLeafK b).2.2) (sLeafK b).2.1 = xPath b from rfl] at hpath
  have ha : quiet (xStepAddrs (sHis 0) (sA b)) = true := quiet_flatMap _ (fun _ => rfl) _
  have hm : quiet (sLeafAddr b) = true := rfl
  have hk : quiet (sLeafK b).1 = true := kMsg_quiet _ _ _ _ _ _ _
  unfold sCore
  exact FallPops.congr_pops ((fallPops_quiet σ ha).append (hcw.append ((fallPops_quiet σ hm).append
    ((fallPops_quiet σ hk).append hpath)))) (by simp only [corePops, List.nil_append, List.cons_append])

/-! ## The prologue and the digest -/

theorem sPrologue_pops {σ : Val} {his win : Nat → E} (hh : ∀ v < 4, σ (sHis v) = his v)
    (hw : ∀ w < 4, σ (sWin w) = win w) :
    FallPops rd σ sPrologue [("lx_index", (List.range 4).map his), ("lx_windows", (List.range 4).map win)] := by
  have e1 : (runV (val% «main_loop2» "his[0]") 4).map σ = (List.range 4).map his := by
    rw [runV, List.map_map]; exact List.map_congr_left fun v hv => hh v (List.mem_range.mp hv)
  have e2 : (runV (val% «main_loop2» "windows[0]") 4).map σ = (List.range 4).map win := by
    rw [runV, List.map_map]; exact List.map_congr_left fun v hv => hw v (List.mem_range.mp hv)
  have h1 : FallPops rd σ [hintW "lx_index" (runV (val% «main_loop2» "his[0]") 4)] [("lx_index", (List.range 4).map his)] := by
    rw [← e1]; exact FallPops.atom _
  have h2 : FallPops rd σ [hintW "lx_windows" (runV (val% «main_loop2» "windows[0]") 4)] [("lx_windows", (List.range 4).map win)] := by
    rw [← e2]; exact FallPops.atom _
  have hc : FallPops rd σ ((List.range 13).map (fun s => cst ((val% «main_loop2» "powers[0]") + s) (word (2 ^ s) 0))) [] :=
    fallPops_quiet σ rfl
  rw [sPrologue_split]
  exact FallPops.congr_pops ((h1.append h2).append hc).cons_atom rfl

theorem sDigest_pops (σ : Val) : FallPops rd σ (sDigest (val% «main_loop2» "rho")) [("randomizer", [σ (.n (val% «main_loop2» "rho"))])] := by
  have h : FallPops rd σ [hintW "randomizer" [.n (val% «main_loop2» "rho")]] [("randomizer", [σ (.n (val% «main_loop2» "rho"))])] := FallPops.atom _
  rw [sDigest_split]
  exact FallPops.congr_pops (h.append (fallPops_quiet σ rfl)) rfl

/-! ## The check -/

/-- **The check's pops** for the signature `sig` of `m` under `pk`: the leaf index's shifts and
windows, the randomizer, the digit words, the chains' starts and the siblings. -/
def xSegPops (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) : List Pop :=
  [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
    ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
    (("randomizer", [cellOf128 sig.randomizer]) ::
      corePops (xDigestN pk m sig) (xVals sig) (xSibs sig))

/-- **The check pops `xSegPops`** on a valuation holding the values it hints. -/
theorem xSeg_pops {pk : HashSig.PublicKey} {m : HashSig.Message} {sig : LeanXmss.Signature} {σ : Val}
    (h : XSegVals pk m sig σ) : FallPops rd σ xSeg (xSegPops pk m sig) := by
  obtain ⟨hh, hw, r0, d0, s0, p0⟩ := h
  rw [xSeg_split]
  have hd0 := sDigest_pops (rd := rd) σ
  rw [show σ (.n (val% «main_loop2» "rho")) = _ from r0] at hd0
  have ht : quiet [loadS (.n xEnd) sSigner 0, .atom (.assertEq (.n xRoot) (.n xEnd))] = true := rfl
  exact FallPops.congr_pops ((sPrologue_pops (rd := rd) hh hw).append
    ((hd0.append (sCore_pops (rd := rd) (b := (val% «main_loop2» "rho")) hw d0 s0 p0)).append (fallPops_quiet σ ht))) (by
    simp only [xSegPops, List.cons_append, List.nil_append, List.append_nil])

/-- **`verify_lean_xmss` completes popping `xSegPops`**, given the path windows' completeness: on
every valuation agreeing below its end with the completing one. -/
theorem verify_lean_xmss_complete_pops_of (hW : LxWindowsC) (C : CallRel) (rd : Reader) (σ : Val)
    (pk : HashSig.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) (hm : MemOK rd 256)
    (hat : ClaimAt rd (σ sSigner) (cellOf128 pk.root) (cellOf128 pk.parameter)
      (cellOf128 (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128)))
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    Completes C rd (val% «main_loop2» "pp") (xEnd + 1) xSeg σ
      (fun σ' => ∀ σ'', AgreeBelow (xEnd + 1) σ' σ'' → FallPops rd σ'' xSeg (xSegPops pk m sig)) :=
  (verify_lean_xmss_complete_vals_of hW C rd σ pk m sig hm hat hv).mono le_rfl le_rfl
    fun _ h σ'' hag => xSeg_pops (h σ'' hag)

end
end LeanVM.Guest.B1.Sig
