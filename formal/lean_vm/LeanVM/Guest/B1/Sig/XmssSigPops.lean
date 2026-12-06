/-
  LeanVM.Guest.B1.Sig.XmssSigPops

  The witness-stream entries leanXMSS's check inline in `main_loop2` pops are the honest hint
  generator's pushes for the signature (`Hints.xmssHints`), stream by stream.
-/

module

public import LeanVM.Guest.B1.Sig.BlockPops
public import LeanVM.Guest.B1.Sig.XmssSegWinSpec
public import LeanVM.Guest.B1.Sig.XmssSegComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.B1.Sig.XmssSegPathC
public import LeanVM.Guest.B1.Sig.XmssSegCoreC
import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.Hints
import LeanVM.Protocol.Verifier.Load
import LeanVM.Guest.B1.Sig.XmssSegDigestC
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.WithHashBridge

/-!
## The pops of the leanXMSS path in `main_loop2` (`lx_levels`, `lean_ethereum.py`): the path's windows pop the `"lx_path"` entries of the siblings their arms hint, in level order.
-/

/-!
# The path's pops

* `lxLevelT_pops`, `lxLevelsT_pops`, `lxArmT_pops`, `lxWindowT_pops`: each level of the arm a window's selector takes pops its sibling, from any valuation;
* `lxWindowsT_pops`: windows back to back pop each window's siblings when their arms hint them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory

@[expose] public section

variable {rd : Reader}

/-- The `"lx_path"` entries of the siblings `sibs`, in level order. -/
def lxPathPops (n : Nat) (sibs : Nat → E) : List Pop := (List.range n).map fun l => ("lx_path", [sibs l])

/-! ## A window -/

theorem lxLevelT_pops (σ : Val) (w k r : Nat) (cur : V) (outO : Option Nat) (b : Nat) :
    FallPops rd σ (lxLevelT w k r cur outO b).1 [("lx_path", [σ (.n (lxSibCell w r b))])] := by
  have h := fallPops_atoms (rd := rd) σ (lxLevelT_atoms w k r cur outO b)
  convert h using 1
  unfold lxLevelT lxSibCell
  by_cases hw : w + 1 = 4
  · simp [hw, atomsPops, hintW, cst, k64, kecS, Atom.pops, Hint.pops, Dest.words]
  · by_cases hr : r + 1 = 8
    · simp [hw, hr, atomsPops, hintW, cst, addS, k64, kecS, Atom.pops, Hint.pops, Dest.words]
    · simp [hw, hr, atomsPops, hintW, cst, addS, mulS, k64, kecS, Atom.pops, Hint.pops, Dest.words]

theorem lxLevelsT_pops (σ : Val) {w k : Nat} {outO : Option Nat} {b0 : Nat} :
    ∀ m r (cur : V) b, r + m = 8 → b = b0 + lxStride w * r →
      FallPops rd σ (lxLevelsT w k outO m r cur b).1 ((List.range m).map fun j => ("lx_path", [lxSibF σ w b0 (r + j)]))
  | 0, _, _, _, _, _ => FallPops.nil
  | m + 1, r, cur, b, hrm, hb => by
      simp only [lxLevelsT]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← List.singleton_append]
      refine FallPops.append ?_ ?_
      · have := lxLevelT_pops (rd := rd) σ w k r cur outO b
        rwa [lxSibF, Nat.add_zero, ← hb]
      · by_cases hm : m = 0
        · subst hm
          exact FallPops.nil
        · have ih := lxLevelsT_pops σ (k := k) (outO := outO) m (r + 1) (lxLevelT w k r cur outO b).2.2 (lxLevelT w k r cur outO b).2.1
            (by omega) (by rw [lxLevelT_next (by omega), hb]; ring)
          convert ih using 2
          funext j
          show (("lx_path", [lxSibF σ w b0 (r + (j + 1))]) : Pop) = ("lx_path", [lxSibF σ w b0 (r + 1 + j)])
          rw [show r + (j + 1) = r + 1 + j by omega]

theorem lxArmT_pops (σ : Val) (w k : Nat) (cur : V) (outO : Option Nat) (b : Nat) :
    FallPops rd σ (lxArmT w k cur outO b).1 (lxPathPops 8 (lxSibF σ w b)) := by
  have hl := lxLevelsT_pops (rd := rd) σ (w := w) (k := k) (outO := outO) (b0 := b) 8 0 cur b rfl (by simp)
  simp only [Nat.zero_add] at hl
  rw [lxPathPops, ← List.append_nil ((List.range 8).map _)]
  unfold lxArmT
  split_ifs
  · exact hl.append (FallPops.atom _)
  · exact hl.append (FallPops.atom _)
  · exact hl.append ((FallPops.atom _).append ((FallPops.atom _).append (FallPops.atom _)))

/-- **A window pops the siblings of the arm its selector takes**, in level order. -/
theorem lxWindowT_pops {σ : Val} {w k : Nat} (hk : k < 256) (hx : σ (sWin w) = ofK (addressOfIndex k)) (cur : V)
    (b : Nat) : FallPops rd σ (lxWindowT w cur b).1 (lxPathPops 8 (lxSibF σ w (lxArmB w 0 k (b + 5)))) := by
  dsimp only [lxWindowT]
  rw [← List.nil_append (lxPathPops 8 _)]
  have hr : FallPops rd σ (rangeS (sWin w) bound255 b) [] := by
    have h := fallPops_atoms (rd := rd) σ (ss := rangeS (sWin w) bound255 b) (by simp [rangeS, cst, atomsOnly])
    simpa [atomsPops, rangeS, cst, Atom.pops] using h
  refine FallPops.append hr ?_
  rw [← List.nil_append (lxPathPops 8 _)]
  refine FallPops.cons_atom (a := .const (.n (b + 4)) closeLane) ?_
  have hlen : k < (lxArmsT w cur (lxOut0 w (b + 5)) 256 0 (b + 5)).1.length := by rw [lxArmsT_length]; exact hk
  refine FallPops.match_ hlen (by omega) hx ?_
  rw [lxArmsT_getElem]
  simpa using lxArmT_pops (rd := rd) σ w k cur _ (lxArmB w 0 k (b + 5))

/-- **Windows `w ..< w + m` pop their siblings**: `sibs (w + j)` of window `w + j` when the arm its
selector takes hints them. -/
theorem lxWindowsT_pops {σ : Val} {L : Nat}
    (hwin : ∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) (sibs : Nat → Nat → E) :
    ∀ (m w : Nat) (cur : V) (b : Nat), w + m ≤ 4 →
      (∀ j < m, ∀ r < 8, lxSibOf σ (w + j) (lxWin L (w + j)) (lxWinIn j w cur b).1 r = sibs (w + j) r) →
      FallPops rd σ (lxWindowsT m w cur b).1 ((List.range m).flatMap fun j => lxPathPops 8 (sibs (w + j)))
  | 0, _, _, _, _, _ => FallPops.nil
  | m + 1, w, cur, b, hwm, h => by
      have e : (List.range (m + 1)).flatMap (fun j => lxPathPops 8 (sibs (w + j))) =
          lxPathPops 8 (sibs w) ++ (List.range m).flatMap fun j => lxPathPops 8 (sibs (w + 1 + j)) := by
        rw [List.range_succ_eq_map (n := m), List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        refine congrArg (_ ++ ·) (List.flatMap_congr fun j _ => ?_)
        simp only [Nat.succ_eq_add_one, show w + (j + 1) = w + 1 + j by omega]
      have p := lxWindowT_pops (rd := rd) (lxWin_lt L w) (hwin w (by omega)) cur b
      have q : lxPathPops 8 (lxSibF σ w (lxArmB w 0 (lxWin L w) (b + 5))) = lxPathPops 8 (sibs w) :=
        List.map_congr_left fun r hr => by
          rw [show lxSibF σ w (lxArmB w 0 (lxWin L w) (b + 5)) r = sibs w r from
            h 0 (by omega) r (List.mem_range.mp hr)]
      have ih := lxWindowsT_pops hwin sibs m (w + 1) (.n (lxWindowT w cur b).2.2) (lxWindowT w cur b).2.1
        (by omega) (fun j hj r hr => by
          have := h (j + 1) (by omega) r hr
          rwa [show w + (j + 1) = w + 1 + j by omega] at this)
      simp only [lxWindowsT]
      rw [e, ← q]
      exact p.append ih

end
end LeanVM.Guest.B1.Sig

/-!
## The witness-stream entries leanXMSS's check inline in `main_loop2` pops: on every valuation holding the values its completeness hints (`XSegVals`), the leaf index's shifts and windows, the randomizer, the digit words, the chains' starts and the siblings (`xSegPops`).
-/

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
def xSegPops (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) : List Pop :=
  [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
    ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
    (("randomizer", [cellOf128 sig.randomizer]) ::
      corePops (xDigestN pk m sig) (xVals sig) (xSibs sig))

/-- **The check pops `xSegPops`** on a valuation holding the values it hints. -/
theorem xSeg_pops {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
    {sig : LeanXmss.SignatureFields} {σ : Val}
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
    (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)
    (hm : MemOK rd 256)
    (hat : ClaimAt rd (σ sSigner) (cellOf128 pk.root) (cellOf128 pk.parameter)
      (msgLo m) (msgHi m))
    (hv : LeanXmss.verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Completes C rd (val% «main_loop2» "pp") (xEnd + 1) xSeg σ
      (fun σ' => ∀ σ'', AgreeBelow (xEnd + 1) σ' σ'' → FallPops rd σ'' xSeg (xSegPops pk m sig)) :=
  (verify_lean_xmss_complete_vals_of hW C rd σ pk m sig hm hat hv).mono le_rfl le_rfl
    fun _ h σ'' hag => xSeg_pops (h σ'' hag)

end
end LeanVM.Guest.B1.Sig

/-!
## The hint generator's cells are the guest's: a cell of a cell's bytes, and of a 128-bit value.
-/

/-!
# The hint generator's cells

* `cellOfBytes_cellBytes`: `Hints.cellOfBytes` of a cell's bytes is the cell;
* `cell128_eq`: `Hints.cell128` is `cellOf128`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader}

theorem cellOfBytes_cellBytes (x : E) : Hints.cellOfBytes (cellBytes x) = x := by
  have hl : ∀ a : K, (K.toBytes a).length = 8 := fun a => by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  conv_rhs => rw [eq_ofLimbs x]
  rw [Hints.cellOfBytes, cellBytes, kOfBytes_kBytes_append, List.drop_left' (hl _),
    ← List.append_nil (K.toBytes (x.limb 1)), kOfBytes_kBytes_append]

/-- The hint generator's cell of a 128-bit value is the guest's. -/
theorem cell128_eq (v : BitVec 128) : Hints.cell128 v = cellOf128 v := by
  conv_lhs => rw [← cellVal_cellOf128 v]
  rw [Hints.cell128, bytesLE_cellVal, cellOfBytes_cellBytes]

end
end LeanVM.Guest.B1.Sig

/-!
# A leanXMSS signature's pops are its hints

* `xmssHints_eq`: the signature's pushes are its shifts' and windows', its siblings', then its
  randomizer's, its digit words' (`lxK` of its digest) and its starts';
* `xSegPops_sameStreams`: the check's pops are `xmssHints`', the siblings moved after the rest;
* `verify_lean_xmss_complete_pops`: `verify_lean_xmss` completes popping, on every valuation
  agreeing below its end, entries that are `xmssHints pk m sig`, stream by stream.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The scheme over Keccak-f[1600] -/

theorem messageDigest_keccak (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (M : HashSig.Message) (R : HashSig.Randomizer) :
    Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 P key M R) =
      @LeanXmss.Verification.messageDigestWithHash Id _ ⟨Node.keccakBits⟩ P key M R := by
  rw [← keccakHash_keccakF1600]; rfl

/-! ## Lists -/

theorem map_finRange_val {α : Type} (n : Nat) (f : Nat → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

theorem flatten_map_singleton {α β : Type} (l : List α) (f : α → β) : (l.map fun i => [f i]).flatten = l.map f := by
  induction l <;> simp_all

theorem take_drop_map_range (d : Nat → Nat) (a j n : Nat) :
    (((List.range n).map d).drop a).take j = (List.range' a (min j (n - a))).map d := by
  have ht : ∀ m, List.take j (List.range' a m) = List.range' a (min j m) := fun m =>
    List.ext_getElem (by simp) (fun _ _ _ => by simp [List.getElem_range'])
  rw [← List.map_drop, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one, ← List.map_take, ht]

theorem foldr_digits (N : Nat) : ∀ j a, ((List.range' a j).map fun i => N / 4 ^ i % 4).foldr (· + 4 * ·) 0 =
    N / 4 ^ a % 4 ^ j
  | 0, a => by simp [Nat.mod_one]
  | j + 1, a => by
      rw [List.range'_succ, List.map_cons, List.foldr_cons, foldr_digits N j (a + 1),
        show N / 4 ^ (a + 1) = N / 4 ^ a / 4 by rw [pow_succ, Nat.div_div_eq_div_mul],
        show (4 : Nat) ^ (j + 1) = 4 * 4 ^ j from pow_succ' 4 j, Nat.mod_mul]

theorem count_eq {n : Nat} (_h : n < 2 ^ 64) : Hints.count n = ofK (addressOfIndex n) := by
  rw [Hints.count, LeanVM.Protocol.Verifier.gpow, gen_pow_eq_ofK]

/-- **A digest's digit words**: its base-4 digits four at a time, in the exponent, are the groups
`lxK` of its number. -/
theorem digitHints_lx (D : HashSig.Digest) :
    (Hints.digitHints Hints.lxDigitGroup ((List.finRange LeanXmss.chainCount).map fun i =>
      (HashSig.digestDigits D i).val)).flatten = (List.range 16).map fun q => ofK (addressOfIndex (lxK D.toNat q)) := by
  have hd : ((List.finRange LeanXmss.chainCount).map fun i => (HashSig.digestDigits D i).val) =
      (List.range 64).map fun i => D.toNat / 4 ^ i % 4 := by
    rw [← map_finRange_val]
    exact List.map_congr_left fun i _ => digit_val D i
  rw [hd, Hints.digitHints, flatten_map_singleton]
  simp only [List.length_map, List.length_range, Hints.lxDigitGroup]
  refine List.map_congr_left fun q hq => ?_
  have hq' : q < 16 := List.mem_range.mp hq
  have hn : min 4 (64 - 4 * q) = 4 := by omega
  rw [take_drop_map_range, foldr_digits, hn]
  exact count_eq (lt_of_lt_of_le (lxK_lt _ q) (by norm_num))

/-! ## The signature -/

/-- **The signature's pushes**: its shifts and windows, its siblings, then its randomizer, its
digit words and its starts. -/
theorem xmssHints_eq (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) :
    Hints.xmssHints pk m sig =
      [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
        ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
      (lxPathPops 32 (xSibs sig) ++ (("randomizer", [cellOf128 sig.randomizer]) ::
        ("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ::
          (List.range 64).map fun i => startPop (xVals sig i))) := by
  have hi : ((List.range 4).map fun v => sig.leafIndex.val / 2 ^ (8 * v)).map (fun x => word x 0) =
      (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v)) := by
    rw [List.map_map]
    exact List.map_congr_left fun v _ => by
      simp only [Function.comp_apply, word_eq_eOfNat, Nat.shiftRight_eq_div_pow]
  have hw : ((List.range 4).map fun v => sig.leafIndex.val / 2 ^ (8 * v)).map (fun x => Hints.count (x % 2 ^ 8)) =
      (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)) := by
    rw [List.map_map]
    exact List.map_congr_left fun w _ => by
      simp only [Function.comp_apply, lxWin, Nat.shiftRight_eq_div_pow]
      exact count_eq (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  have hs : (List.finRange LeanXmss.logLifetime).map (fun l => (("lx_path" : String),
      [Hints.cell128 (sig.authenticationPath l)])) = lxPathPops 32 (xSibs sig) := by
    refine List.ext_getElem (by simp [lxPathPops, LeanXmss.logLifetime]) fun i h1 h2 => ?_
    have hi : i < 32 := by simpa [lxPathPops] using h2
    simp only [List.getElem_map, List.getElem_finRange, lxPathPops, List.getElem_range, xSibs, hi, dite_true]
    exact congrArg (fun c => (("lx_path" : String), [c])) (cell128_eq _)
  have hst : (List.finRange LeanXmss.chainCount).map (fun i => (("chain_starts" : String),
      [Hints.cell128 (sig.chainValues i)])) = (List.range 64).map fun i => startPop (xVals sig i) := by
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, List.length_map, List.length_range]; rfl)
      fun i h1 h2 => ?_
    have hi : i < 64 := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, xVals, hi, dite_true]
    exact congrArg (fun c => (("chain_starts" : String), [c])) (cell128_eq _)
  simp only [Hints.xmssHints, show Hints.lxWindow = 8 from rfl,
    show LeanXmss.logLifetime / 8 = 4 from rfl]
  rw [hi, hw, hs, hst, messageDigest_keccak, digitHints_lx,
    show Hints.cell128 sig.randomizer = cellOf128 sig.randomizer from cell128_eq _]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- **The check's pops are `xmssHints`'**, stream by stream. -/
theorem xSegPops_sameStreams (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) :
    SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig) := by
  have e : xSegPops pk m sig =
      [("lx_index", (List.range 4).map fun v => eOfNat (sig.leafIndex.val >>> (8 * v))),
        ("lx_windows", (List.range 4).map fun w => ofK (addressOfIndex (lxWin sig.leafIndex.val w)))] ++
      ((("randomizer", [cellOf128 sig.randomizer]) ::
        ("lx_digits", (List.range 16).map fun q => ofK (addressOfIndex (lxK (xDigestN pk m sig) q))) ::
          (List.range 64).map fun i => startPop (xVals sig i)) ++ lxPathPops 32 (xSibs sig)) := rfl
  rw [xmssHints_eq, e]
  refine SameStreams.append (a := [_, _]) (b := [_, _]) (fun _ => rfl)
    (sameStreams_append_comm fun p hp q hq => ?_)
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨i, -, rfl⟩
  · exact (by decide : ("randomizer" : String) ≠ "lx_path")
  · exact (by decide : ("lx_digits" : String) ≠ "lx_path")
  · exact (by decide : ("chain_starts" : String) ≠ "lx_path")

/-- **`verify_lean_xmss` completes popping its hints**: on every valuation agreeing below its end
with the completing one, the check pops `xSegPops`, which are `xmssHints pk m sig`, stream by
stream. -/
theorem verify_lean_xmss_complete_pops (C : CallRel) (rd : Reader) (σ : Val)
    (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)
    (hm : MemOK rd 256)
    (hat : ClaimAt rd (σ sSigner) (cellOf128 pk.root) (cellOf128 pk.parameter)
      (msgLo m) (msgHi m))
    (hv : LeanXmss.verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Completes C rd (val% «main_loop2» "pp") (xEnd + 1) xSeg σ (fun σ' => ∀ σ'', AgreeBelow (xEnd + 1) σ' σ'' →
      FallPops rd σ'' xSeg (xSegPops pk m sig) ∧ SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig)) :=
  (verify_lean_xmss_complete_pops_of lxWindowsC C rd σ pk m sig hm hat hv).mono le_rfl le_rfl
    fun _ h σ'' hag => ⟨h σ'' hag, xSegPops_sameStreams pk m sig⟩

end
end LeanVM.Guest.B1.Sig
