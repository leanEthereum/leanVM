/-
  LeanVM.Guest.B1.Pcs.FoldRoundsAtGrind

  The fold rounds' loop helper where the level grinds, placed, by trees exact at every node: an
  iteration keeps the run of the state left in its frame and stores its pointer in the chain's
  next pair.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRoundsAtFn
public import LeanVM.Guest.B1.Pcs.FoldRoundsAtGrindChk
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.B1.Pcs.FoldRoundsAtGrindVal
import LeanVM.Guest.B1.KeccakGkr.LoopRuns
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.LitRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The loop helper where the level grinds, placed and exact

Iteration `k` of `pcs_fold_rounds__L{bits}_loop0`, `bits ≠ 0`, inlines a grinding round: it reads
the chain's pair `k` and the round's three words, permutes the sponge into a run of its own frame
(the value `54`), checks the proof of work through the window table, and stores the run's pointer
and the folded claim in the pair `k + 1`, the challenge at `alphas·g^k`. Its frames are consecutive,
but the pair is named as a demand, as at zero bits, so that the function reads one interface.

Its tree is the node of the honest valuation `grindVal`. That node is exact: the window hints of
the inlined `grind_check` are the honest windows (`gcInline_exact_of_vals`), and every other
computed hint is pinned by the atoms around it (`grindLoop_pins`).

* `grindLoopA_winExact`, `grindNode_exact`: the block's window hints are exact where the inlined
  grind's atoms are, so a valid node at such a valuation is exact.
* `grindLoop_loadsAt`: the iteration's loads lie in its words, at the honest pointers.
* `grindLoop_stepAt`: iteration `k` on the rest of the loop (`loop_stepDemK`), exact at every
  node.
* `grindLoop_at`: the helper placed at every round (`FoldLoopAt`), by induction on the rounds
  left.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add ptr_limb ptr_mul_gen_limb cellsList_length)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The block's atoms -/

/-- An atom that is no window hint. -/
def atomNoWin : Stmt → Bool
  | .atom a => a.noWin
  | _ => false

theorem of_atomNoWin {ss : List Stmt} (h : ss.all atomNoWin = true) {s : Stmt} (hs : s ∈ ss) :
    ∃ a, s = .atom a ∧ a.noWin = true := by
  have := List.all_eq_true.mp h s hs
  cases s with
  | atom a => exact ⟨a, rfl, this⟩
  | _ => exact absurd this Bool.false_ne_true

/-- **The block's window hints are exact where the inlined grind's atoms are**: every statement of
`grindLoopA` is an atom, and one that is a window hint is an atom of the inlined grind. -/
theorem grindLoopA_winExact {bits : ℕ} {σ : Val}
    (hQ : ∀ s ∈ gcInlineT bits 74 (.n 70) (.n 4), ∃ a, s = .atom a ∧ ∀ rd, a.Exact rd σ) :
    ∀ s ∈ grindLoopA bits, ∃ a, s = .atom a ∧ (a.noWin = false → ∀ rd, a.Exact rd σ) := by
  intro s hs
  have hA : (grindRoundHead ⧺ grindRoundFs).all atomNoWin = true := rfl
  have hT : (grindRoundTail (grindEnd bits)).all atomNoWin = true := rfl
  simp only [grindLoopA, List.mem_append] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · obtain ⟨a, rfl, ha⟩ := of_atomNoWin hA (List.mem_append_left _ hs)
    exact ⟨a, rfl, fun h ↦ absurd (ha.symm.trans h) (by decide)⟩
  · obtain ⟨a, rfl, ha⟩ := of_atomNoWin hA (List.mem_append_right _ hs)
    exact ⟨a, rfl, fun h ↦ absurd (ha.symm.trans h) (by decide)⟩
  · obtain ⟨a, rfl, ha⟩ := hQ s hs
    exact ⟨a, rfl, fun _ ↦ ha⟩
  · obtain ⟨a, rfl, ha⟩ := of_atomNoWin hT hs
    exact ⟨a, rfl, fun h ↦ absurd (ha.symm.trans h) (by decide)⟩

/-- An atom on the path of atoms before a guarded call is one of the atoms. -/
theorem atom_of_flEvs {σ : Val} {a : Atom} {pre : List Stmt} {c0 : V} {f : FnId} {args : List V}
    (hat : ∀ s ∈ pre, ∃ b, s = .atom b)
    (h : Ev.atom a ∈ (pre ++ [Stmt.callIf c0 f args]).flatMap (flEvs σ)) : Stmt.atom a ∈ pre := by
  obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨b, rfl⟩ := hat s hs
    have hb : Ev.atom a ∈ [Ev.atom b] := ha
    rw [List.mem_singleton, Ev.atom.injEq] at hb
    rw [hb]
    exact hs
  · rw [List.mem_singleton] at hs
    subst hs
    have hb : Ev.atom a ∈ [Ev.inK c0, if σ c0 = 0 then Ev.skip f args else Ev.call f args []] := ha
    by_cases hc : σ c0 = 0 <;> simp [hc] at hb

/-- The window table at `tabs`, from the exponent table's words. -/
theorem winTabs_of_expTab {rd : Reader} {sqE : ℕ} (h : ReadsAt rd (ptr sqE) expTabAllWords) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hall : ∀ o < lit% expTabN, LoadHolds rd (ptr sqE) o (expTabWord o) := fun o ho ↦ by
    have := h o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  obtain ⟨-, hw, -⟩ := (expTabAll_iff rd (ptr sqE)).mpr hall
  intro n hn
  rw [loadHolds_mul_gen_pow]
  exact hw n hn

/-! ## The node -/

/-- **A valid node of a grinding helper at a valuation whose inlined grind's atoms are exact is
exact at every node**, its rest's tree exact: its other computed hints are pinned. -/
theorem grindNode_exact {bits : ℕ} {loop : FnId} {fn : Fn}
    (hf : coreProgram.find? loop = some fn) (hbody : fn.body = grindLoopBody bits loop)
    (hpin : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll []
      (grindLoopBody bits loop) = true)
    (hF : (grindLoopA bits).all LeanVM.Guest.Core.Stmt.flat = true)
    (hD : (grindLoopA bits).all Tables.gwNoDisp = true) {rd : Reader} {σ : Val}
    {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node loop σ [] ks).Valid coreProgram rd args rets)
    (hQ : ∀ s ∈ gcInlineT bits 74 (.n 70) (.n 4), ∃ a, s = .atom a ∧ ∀ rd, a.Exact rd σ)
    {Ts : List (Memory.Tree → Prop)} (hTs : ∀ T ∈ Ts, ∀ t, T t → exT rd t)
    (hK : ∀ es vs', walk σ fn.body = .ret es vs' →
      KidsT (calls es) Ts ks ∧ (calls es).length ≤ Ts.length) :
    exT rd (Memory.Tree.node loop σ [] ks) := by
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := id hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨hKT, hlen⟩ := hK es vs hw
  have hst' : (grindLoopA bits ++ [Stmt.callIf (.n (grindEnd bits + 10)) loop
      [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5]]).all
      LeanVM.Guest.Core.Stmt.flat = true := by
    rw [List.all_append, hF]
    rfl
  have hwf : walk σ fn.body = .ret ((grindLoopA bits ++ [Stmt.callIf (.n (grindEnd bits + 10))
      loop [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5]]).flatMap (flEvs σ)) [] := by
    rw [hbody, grindLoopBody, show grindLoopA bits ⧺ [Stmt.callIf (.n (grindEnd bits + 10)) loop
      [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5], .ret []] =
      (grindLoopA bits ++ [Stmt.callIf (.n (grindEnd bits + 10)) loop
        [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5]]) ++ [.ret []] by
      rw [List.append_assoc]
      rfl]
    exact walk_flat σ [] _ hst' fun s hs ↦ by
      rcases List.mem_append.mp hs with hs | hs
      · exact Tables.gw_dispOk hD s hs
      · rw [List.mem_singleton.mp hs]
        trivial
  rw [hwf, Out.ret.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hwin := grindLoopA_winExact hQ
  have hpin' : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] fn.body = true := by
    rw [hbody]
    exact hpin
  refine every_node_of_exact hf hwf (exact_of_pins_except (p2 := isWin) hpin' hwf hes
    fun a ha hwa ↦ ?_) hv hlen hTs hKT
  obtain ⟨b, hb', hex⟩ := hwin _ (atom_of_flEvs (fun s hs ↦ (hwin s hs).imp fun _ h ↦ h.1) ha)
  rw [Stmt.atom.injEq] at hb'
  subst hb'
  refine hex ?_ rd
  have hwa' : (!a.noWin) = true := hwa
  simpa using hwa'

/-- **A grinding iteration's loads lie in its words**, at a valuation whose pointers are the
honest ones: the caller's (`Lin`: the chain's pair, the sponge's run, the round's words, the
challenge, the exponent table) or the chain's next pair `(chE + 2 (k + 1), d)`. -/
theorem grindLoop_loadsAt {bits : ℕ} (hb : bits ∈ grindBitsDeployed) {rd : Reader} {σ : Val}
    {k chE curE alE sqE a : ℕ} {S : KeccakState} {claim c w : E} {r : E × E × E}
    {W as d : List E} {Lin : Main.Layout}
    (hLd : ((grindLoopA bits).filterMap Stmt.loadS).all (grindLoadOk bits) = true)
    (mPairL : (chE + 2 * k, [ptr a, claim]) ∈ Lin) (mSL : (a, cellsList S) ∈ Lin)
    (mWL : (curE + 3 * k, r.1 :: r.2.1 :: r.2.2 :: W) ∈ Lin) (mAL : (alE + k, c :: as) ∈ Lin)
    (mTL : (sqE, expTabAllWords) ∈ Lin) (hd : 2 ≤ d.length)
    (s7 : σ (.n 7) = ptr chE * (gen ^ k * gen ^ k)) (s8 : σ (.n 8) = ptr a)
    (s11 : σ (.n 11) = ptr curE * (gen ^ k * gen ^ k * gen ^ k))
    (sA : σ (.n (grindEnd bits + 7)) = ptr alE * gen ^ k)
    (G : ∀ j, 2 ≤ j → j < gcLen bits → σ (.n (74 + j - 2)) =
      gcVals rd bits w (ptr sqE * gen ^ winTabAt) j) :
    ∀ q ∈ (grindLoopA bits).filterMap Stmt.loadS, ∃ i,
      (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL [(chE + 2 * (k + 1), d)] i) := by
  obtain ⟨hT1, hT11, hsum⟩ := gc_shape bits hb
  have hwt : winTabAt + 2 ^ 11 ≤ expTabAllWords.length := by
    rw [length_expTabAllWords]
    decide
  intro q hq
  have hg := List.all_eq_true.mp hLd q hq
  obtain ⟨v, off⟩ := q
  simp only [grindLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at hg
  have hwin : ∀ e, e < 2 ^ 11 →
      (ptr sqE * gen ^ winTabAt * gen ^ e).limb 0 * addressOfIndex 0 =
        addressOfIndex (sqE + (winTabAt + e) + 0) ∧
      RegionL Lin (sqE + (winTabAt + e) + 0) := fun e he ↦ by
    refine ⟨?_, regionL_within mTL le_rfl le_rfl (by omega)
      (show sqE + (winTabAt + e) + 0 < sqE + expTabAllWords.length by omega)⟩
    rw [mul_assoc, ← pow_add]
    exact ptr_mul_gen_limb _ _ 0
  rcases hg with ((((⟨rfl, h2⟩ | ⟨rfl, h2⟩) | ⟨rfl, h2⟩) | ⟨rfl, h2⟩) | ⟨rfl, h2⟩) |
    ⟨h2, i, hi, rfl⟩
  · -- the chain's two pairs
    have e7 : ptr chE * (gen ^ k * gen ^ k) = ptr chE * gen ^ (2 * k) := by ring
    refine ⟨chE + 2 * k + off, by
      show (σ (.n 7)).limb 0 * addressOfIndex off = _
      rw [s7, e7]
      exact ptr_mul_gen_limb _ _ off, ?_⟩
    by_cases ho2 : off < 2
    · exact Or.inl (regionL_within mPairL le_rfl le_rfl (Nat.le_add_right _ _)
        (show chE + 2 * k + off < chE + 2 * k + 2 by omega))
    · exact Or.inr (regionL_within (List.mem_singleton_self _) le_rfl
        (Nat.add_le_add_left hd _) (show chE + 2 * (k + 1) ≤ chE + 2 * k + off by omega)
        (show chE + 2 * k + off < chE + 2 * (k + 1) + 2 by omega))
  · -- the round's three words
    have e11 : ptr curE * (gen ^ k * gen ^ k * gen ^ k) = ptr curE * gen ^ (3 * k) := by ring
    exact ⟨curE + 3 * k + off, by
      show (σ (.n 11)).limb 0 * addressOfIndex off = _
      rw [s11, e11]
      exact ptr_mul_gen_limb _ _ off, Or.inl (regionL_within mWL le_rfl
        (Nat.add_le_add_left (show 3 ≤ _ by simp only [List.length_cons]; omega) _)
        (Nat.le_add_right _ _) (show curE + 3 * k + off < curE + 3 * k + 3 by omega))⟩
  · -- the sponge's capacity
    exact ⟨a + off, by
      show (σ (.n 8)).limb 0 * addressOfIndex off = _
      rw [s8]
      exact ptr_limb _ off, Or.inl ⟨_, mSL, Nat.le_add_right _ _, by
        show a + off < a + (cellsList S).length
        rw [cellsList_length]
        omega⟩⟩
  · -- the challenge's cell
    subst h2
    exact ⟨alE + k + 0, by
      show (σ (.n (grindEnd bits + 7))).limb 0 * addressOfIndex 0 = _
      rw [sA]
      exact ptr_mul_gen_limb alE k 0, Or.inl (regionL_within mAL le_rfl
        (Nat.add_le_add_left (show 1 ≤ _ by simp only [List.length_cons]; omega) _)
        (show alE + k ≤ alE + k + 0 by omega) (show alE + k + 0 < alE + k + 1 by omega))⟩
  · -- the top window's table read
    subst h2
    have hv := G (gcW bits + 7) (by omega) (by unfold gcLen; omega)
    rw [show 74 + (gcW bits + 7) - 2 = 72 + (gcW bits + 7) by omega, gv_top_ptr] at hv
    obtain ⟨e1, e2⟩ := hwin (gcV bits w 0)
      (lt_of_lt_of_le (gcV_zero_lt hsum _) (Nat.pow_le_pow_right (by norm_num) hT11))
    exact ⟨_, by
      show (σ (.n (72 + (gcW bits + 7)))).limb 0 * addressOfIndex 0 = _
      rw [hv]
      exact e1, Or.inl e2⟩
  · -- a window's table read
    subst h2
    have hv := G (gcW bits + 9 * (i + 1) + 6) (by omega) (by unfold gcLen; omega)
    rw [show 74 + (gcW bits + 9 * (i + 1) + 6) - 2 = 72 + (gcW bits + 9 * (i + 1) + 6) by omega,
      gv_iter (by omega) (by omega) (by omega)] at hv
    obtain ⟨e1, e2⟩ := hwin (gcV bits w (i + 1) % 2 ^ 11)
      (Nat.mod_lt _ (by norm_num))
    exact ⟨_, by
      show (σ (.n (72 + (gcW bits + 9 * (i + 1) + 6)))).limb 0 * addressOfIndex 0 = _
      rw [hv]
      exact e1, Or.inl e2⟩

/-! ## One iteration -/

/-- **Iteration `k` of a grinding helper on the rest of the loop**, by a tree exact at every node:
on the round `r` and the rounds `rest` after it, the rest complete when entered. -/
theorem grindLoop_stepAt (hfit : Lift.RunsFit fs cert) {κ : ℕ} (hκ : 11 ≤ κ) {bits : ℕ}
    (hb : bits ∈ grindBitsDeployed) (hb0 : bits ≠ 0) {loop : FnId} {fn : Fn}
    (hf : coreProgram.find? loop = some fn) (hps : fn.params = osParams 6)
    (hbody : fn.body = grindLoopBody bits loop) (hl : coreProgram.loop loop = true)
    (hpin : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll []
      (grindLoopBody bits loop) = true) {n : ℕ}
    (hn : n < 2 ^ 32) (chE curE alE sqE : ℕ) (r : E × E × E) (rest : List (E × E × E))
    (k a : ℕ) (S : KeccakState) (claim : E) (out : List E × E × KeccakState)
    (hk : k + (rest.length + 1) = n) (hrun : foldRun bits (r :: rest) S claim = some out)
    (htail : rest ≠ [] → ∀ (a' : ℕ) (S' : KeccakState) (claim' : E)
      (out' : List E × E × KeccakState), foldRun bits rest S' claim' = some out' →
      CompleteAtLRDem fs cert κ loop
        (fun _ ↦ foldLoopLin bits chE curE alE sqE (k + 1) a' rest S' claim' out'.1)
        [gen ^ (k + 1), gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
        (fun _ ↦ FoldLoopOut chE (k + 1) rest.length out') exT
        (rest.length * fs loop + fs (tailKey loop))
        (· ≤ rest.length * fs loop + fs (tailKey loop))) :
    CompleteAtLRDem fs cert κ loop
      (fun _ ↦ foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim out.1)
      [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
      (fun _ ↦ FoldLoopOut chE k (rest.length + 1) out) exT
      ((rest.length + 1) * fs loop + fs (tailKey loop))
      (· ≤ (rest.length + 1) * fs loop + fs (tailKey loop)) := by
  obtain ⟨c, S', t, hstep, ht, rfl⟩ := foldRun_cons_eq_some hrun
  set claim' := r.1 + c * (claim + (1 + c) * r.2.1) with hclaim'
  set W := foldWords bits rest with hW
  have hRL : roundLen bits = 3 := ite_eq_right hb0
  have hRW : roundWords bits r = [r.1, r.2.1, r.2.2] := ite_eq_right hb0
  have hWl : W.length = 3 * rest.length := by rw [hW, length_foldWords, hRL]
  have hFW : foldWords bits (r :: rest) = r.1 :: r.2.1 :: r.2.2 :: W := by
    rw [foldWords_cons, hRW]
    rfl
  have hchk := List.all_eq_true.mp grindLoop_chk bits hb
  simp only [grindLoopChk, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hF, hNL⟩, hD⟩, hA⟩, hAd⟩, hCs⟩, hLd⟩ := hchk
  -- the frame run: in the body, fitting the frame
  have hrunS : Stmt.atom (.frameAddr (.n (grindEnd bits + 6)) (vRun 54 13)) ∈ grindLoopA bits := by
    simp only [grindLoopA, List.mem_append]
    exact Or.inr (by simp [grindRoundTail, addrT])
  have hfitR : cert loop (.n 54) + 13 ≤ fs loop := by
    have h54 := hrunS
    rw [vRun_13] at h54
    have hm : Atom.frameAddr (.n (grindEnd bits + 6)) (.n 54 :: vRun 55 12) ∈
        Lift.blockAtoms fn.body := by
      rw [hbody, grindLoopBody]
      exact Lift.mem_blockAtoms (List.mem_append_left _ h54)
    simpa using hfit _ _ hf _ _ _ hm
  set tk := decide (rest ≠ []) with htk
  set c54 := cert loop (.n 54) with hc54
  have hBeq : (fs loop + if tk then rest.length * fs loop + fs (tailKey loop)
      else fs (tailKey loop)) = (rest.length + 1) * fs loop + fs (tailKey loop) := by
    rcases rest with _ | ⟨r', rest'⟩
    · simp [htk]
    · simp only [htk, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
      rw [Nat.succ_mul (List.length (r' :: rest'))]
      omega
  have hL := loop_stepDemK (fs := fs) (cert := cert) hf hl κ
    (fun _ ↦ foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1))
    [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
    (pre := grindLoopA bits) (c0 := .n (grindEnd bits + 10))
    (args' := [.n (grindEnd bits + 12), .n 1, .n 2, .n 3, .n 4, .n 5]) (vs := [])
    (by rw [hbody]; rfl) hF hNL (fun fp _ ↦ [(fp + c54, cellsList S')]) (fun _ _ ↦ [])
    (fun fp _ q hq ↦ by
      rw [List.append_nil, List.mem_singleton] at hq
      subst hq
      exact ⟨by simp, by rw [cellsList_length]; omega⟩)
    (fun _ _ ↦ by simp [DisjL]) (fun _ ↦ []) [] 0 exT (fun _ ↦ trivial) (fun _ ↦ le_rfl) tk
    (fun _ _ _ _ ↦ [gen ^ (k + 1), gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE])
    (fun fp _ _ _ _ ↦ foldLoopLin bits chE curE alE sqE (k + 1) (fp + c54) rest S' claim' t.1)
    (fun _ ↦ FoldLoopOut chE (k + 1) rest.length t) (fun _ _ _ _ h ↦ h.1)
    (rest.length * fs loop + fs (tailKey loop)) (· ≤ rest.length * fs loop + fs (tailKey loop))
    (fun h fp _ _ _ ↦ htail (by simpa [htk] using h) (fp + c54) _ _ _ ht)
    (· ≤ (rest.length + 1) * fs loop + fs (tailKey loop))
    (fun x h1 h2 y hy ↦ by
      show _ ≤ (rest.length + 1) * fs loop + fs (tailKey loop)
      rw [Nat.succ_mul]
      rcases rest with _ | ⟨r', rest'⟩
      · have := h2 (by simp [htk])
        simp only [List.length_nil, Nat.zero_mul]
        omega
      · have := h1 (by simp [htk])
        omega)
    (fun _ _ _ _ _ ↦ [])
    (fun fp _ _ _ rest' ↦ [(chE + 2 * (k + 1),
      ptr (fp + c54) :: claim' :: if tk then demWords rest'.2 else [])])
    (fun _ ↦ FoldLoopOut chE k (rest.length + 1) (c :: t.1, t.2))
    (fun _ _ _ σ ↦ ∀ s ∈ gcInlineT bits 74 (.n 70) (.n 4), ∃ a, s = .atom a ∧ ∀ rd, a.Exact rd σ)
    ?_
  · -- the node is exact: its window hints the honest ones, its other hints pinned
    rw [hBeq] at hL
    exact hL.monoV fun rd t' rets hv ⟨fp, fps, σ, ks, hQ, ht', hK⟩ ↦ by
      subst ht'
      exact grindNode_exact hf hbody hpin hF hD hv hQ (fun T hT t h ↦ by
        simp only [List.map_nil, List.nil_append, List.mem_singleton] at hT
        subst hT
        exact h) hK
  -- the honest valuation
  intro fp fps outs dems ⟨R1, R2⟩ hl1 hl2 ho hrest
  obtain rfl : fps = [] := List.length_eq_zero_iff.mp hl1
  obtain rfl : dems = [] := List.length_eq_zero_iff.mp hl2
  obtain rfl : outs = [] := by
    rcases outs with _ | ⟨o, os⟩
    · rfl
    · simp [atAllD, OutsOk] at ho
  set q0 := fp + c54 with hq0
  -- the words of the caller
  have mPairL : (chE + 2 * k, [ptr a, claim]) ∈
      foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
    simp [foldLoopLin]
  have mSL : (a, cellsList S) ∈
      foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
    simp [foldLoopLin]
  have mWL : (curE + 3 * k, r.1 :: r.2.1 :: r.2.2 :: W) ∈
      foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
    have : (curE + roundLen bits * k, foldWords bits (r :: rest)) ∈
        foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
      simp [foldLoopLin]
    rwa [hRL, hFW] at this
  have mAL : (alE + k, c :: t.1) ∈
      foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
    simp [foldLoopLin]
  have mTL : (sqE, expTabAllWords) ∈
      foldLoopLin bits chE curE alE sqE k a (r :: rest) S claim (c :: t.1) := by
    simp [foldLoopLin, hb0]
  -- the next iteration's words: the pair it reads, its run, its words, its challenges, the table
  have hLT : ∀ q ∈ foldLoopLin bits chE curE alE sqE (k + 1) q0 rest S' claim' t.1,
      q = (chE + 2 * (k + 1), [ptr q0, claim']) ∨ q = (q0, cellsList S') ∨
        q = (curE + 3 * k + 3, W) ∨ q = (alE + k + 1, t.1) ∨ q = (sqE, expTabAllWords) := by
    intro q hq
    have e : curE + roundLen bits * (k + 1) = curE + 3 * k + 3 := by
      rw [hRL]
      ring
    simpa [foldLoopLin, hb0, e, Nat.add_assoc] using hq
  refine ⟨?_, fun rd hlow hRL' hLin hDem _ hR1 ↦ ?_⟩
  · -- what it returns and demands
    by_cases hr0 : rest = []
    · subst hr0
      obtain rfl : t = ([], claim', S') := (Option.some.inj ht).symm
      refine ⟨rfl, [ptr q0, claim'], q0, [], ?_, rfl, ?_, rfl, rfl⟩
      · simp [htk, hq0]
      · simp [htk, hq0]
    · obtain ⟨_, -, ws', q', Lmid', hd', hwl', hLo', hq', hcl'⟩ := hrest (by simp [htk, hr0])
      subst hd' hLo'
      have hm : 0 < rest.length := List.length_pos_iff.mpr hr0
      refine ⟨rfl, ptr q0 :: claim' :: ws', q', (q0, cellsList S') :: Lmid', ?_, ?_, ?_, ?_, ?_⟩
      · simp [htk, hr0, demWords, hq0]
      · rw [List.length_cons, List.length_cons, hwl']
        ring
      · simp [htk, hr0, hq0]
      · rw [show 2 * (rest.length + 1) - 2 = (2 * rest.length - 2) + 1 + 1 by omega,
          List.getD_cons_succ, List.getD_cons_succ]
        exact hq'
      · rw [show 2 * (rest.length + 1) - 1 = (2 * rest.length - 1) + 1 + 1 by omega,
          List.getD_cons_succ, List.getD_cons_succ]
        exact hcl'
  -- the memory
  have mPair : ReadsAt rd (ptr (chE + 2 * k)) [ptr a, claim] :=
    hLin (chE + 2 * k, [ptr a, claim]) mPairL
  have mS : ReadsAt rd (ptr a) (cellsList S) := hLin (a, cellsList S) mSL
  have mW : ReadsAt rd (ptr (curE + 3 * k)) (r.1 :: r.2.1 :: r.2.2 :: W) :=
    hLin (curE + 3 * k, r.1 :: r.2.1 :: r.2.2 :: W) mWL
  have mA : ReadsAt rd (ptr (alE + k)) (c :: t.1) := hLin (alE + k, c :: t.1) mAL
  have mT : ReadsAt rd (ptr sqE) expTabAllWords := VerifySub.memL_entry hLin mTL
  have mD : ReadsAt rd (ptr (chE + 2 * (k + 1)))
      (ptr q0 :: claim' :: if tk then demWords R2 else []) := hDem _ (List.mem_singleton_self _)
  have mQ : ReadsAt rd (ptr q0) (cellsList S') :=
    hRL' _ (List.mem_append_left _ (List.mem_singleton_self _))
  have mD2 := (readsAt_append (xs := [ptr q0, claim'])
    (ys := if tk then demWords R2 else [])).mp mD
  have mW2 := (readsAt_append (xs := [r.1, r.2.1, r.2.2]) (ys := W)).mp mW
  have mA2 := (readsAt_append (xs := [c]) (ys := t.1)).mp mA
  -- the round's honest memory
  have c0 : LoadHolds rd (ptr chE) (2 * k) (ptr a) := by
    have := mPair 0 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow] at this
  have c1 : LoadHolds rd (ptr chE) (2 * k + 1) claim := by
    have := mPair 1 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow] at this
  have c2 : LoadHolds rd (ptr chE) (2 * k + 2) (ptr q0) := by
    have := mD 0 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow, show 2 * (k + 1) + 0 = 2 * k + 2 by ring] at this
  have c3 : LoadHolds rd (ptr chE) (2 * k + 3) claim' := by
    have := mD 1 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at this
  have la : LoadHolds rd (ptr alE) k c := by
    have := mA 0 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow] at this
  have hcurR : ReadsAt rd (ptr curE * gen ^ (roundLen bits * k)) (roundWords bits r) := by
    rw [hRL, hRW, ← ptr_add]
    exact mW2.1
  have hheld : RoundHeld bits rd (ptr chE) (ptr curE) (ptr alE) k (ptr a) claim S r c S'
      (ptr q0) :=
    ⟨c0, c1, ptrAt_of_reads mS, hstep, hcurR, la, c2, c3, stateAt_of_readsAt mQ⟩
  obtain ⟨σ, hpar, hHolds, s7, s8, s11, sR, sA, sg, sargs, G, hQ⟩ :=
    grindLoop_valAt (C := fun _ _ _ ↦ True) hκ hlow hb hb0 (n := n) (winTabs_of_expTab mT) hheld
  have hkn : k + 1 < n ↔ rest ≠ [] := by
    rw [← List.length_pos_iff]
    omega
  refine ⟨fun q hq ↦ absurd hq (by simp [atAllD, Kid.lins]), fun htk' ↦ ?_,
    by simp [atAllD, RegionsOk], fun htk' i hi ↦ ?_, σ, ?_, Tables.gw_dispOk hD, ?_, hA, ?_,
    fun i hi ↦ ⟨(.n 54, 13), List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n (grindEnd bits + 6))
      (vRun 54 13)), List.mem_flatMap.mpr ⟨_, hrunS, List.mem_singleton_self _⟩, rfl⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the next iteration's words and the rest's demand
    obtain ⟨_, -, ws', q', Lmid', hd', -⟩ := hrest htk'
    subst hd'
    intro q hq
    rw [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · rcases hLT q hq with rfl | rfl | rfl | rfl | hq5
      · exact mD2.1
      · exact mQ
      · have := mW2.2
        rwa [← ptr_add] at this
      · have := mA2.2
        rwa [← ptr_add] at this
      · exact hLin q (by rw [hq5]; exact mTL)
    · have := mD2.2
      rw [← ptr_add] at this
      simpa [htk', demWords, Nat.add_assoc, Nat.mul_add] using this
  · -- the next iteration's words' regions
    obtain ⟨_, -, ws', q', Lmid', hd', hwl', -, -, -⟩ := hrest htk'
    subst hd'
    obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · rcases hLT q hq with rfl | rfl | rfl | rfl | hq5
      · dsimp only at h1 h2
        exact Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) le_rfl
          (by simp only [List.length_cons, List.length_nil]; omega) h1 h2))
      · exact Or.inr (Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
          h1, h2⟩))
      · dsimp only at h1 h2
        exact Or.inl (regionL_within mWL (by omega) (by simp only [List.length_cons]; omega) h1
          h2)
      · dsimp only at h1 h2
        exact Or.inl (regionL_within mAL (by omega) (by simp only [List.length_cons]; omega) h1
          h2)
      · exact Or.inl ⟨q, by rw [hq5]; exact mTL, h1, h2⟩
    · dsimp only at h1 h2
      refine Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) (by omega) ?_ h1 h2))
      simp only [htk', ↓reduceIte, demWords, List.headD_cons, List.length_cons]
      omega
  · -- the parameters
    rw [hps]
    exact hpar
  · -- the body holds
    rw [hbody, grindLoopBody, holdsList_append]
    refine hHolds ?_
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_nil]
    refine ⟨?_, fun _ ↦ trivial, trivial⟩
    rw [sg]
    exact isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1))
      (gen_pow_isInK _)
  · -- the run's address
    rw [hAd]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact sR
  · -- the run's cells
    obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.append_nil, List.mem_singleton] at hq
    subst hq
    simp only [cellsList_length] at h2
    exact ⟨h1, h2⟩
  · -- no call
    unfold flatCalls
    rw [Tables.gw_callSF hD, hCs]
    simp [atAllD, CallsMatch]
  · -- the guard of the next iteration
    rw [sg, htk, decide_eq_true_iff, ← hkn]
    constructor
    · intro h
      by_contra hc
      rw [← pow_succ, show k + 1 = n by omega] at h
      exact h (e_add_self _)
    · exact fun h ↦ VerifySub.gen_succ_add_ne h (by omega)
  · show [σ (.n (grindEnd bits + 12)), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] = _
    rw [sargs, pow_succ gen k]
  · -- the loads
    intro q hq
    obtain ⟨i, h1, h2 | h2⟩ := grindLoop_loadsAt
      (d := ptr q0 :: claim' :: if tk then demWords R2 else []) hb hLd mPairL mSL mWL mAL mTL
      (by simp only [List.length_cons]; omega) s7 s8 s11 sA G q hq
    · exact ⟨i, h1, Or.inl h2⟩
    · exact ⟨i, h1, Or.inr (Or.inl h2)⟩
  · -- the inlined grind's atoms are exact at the honest valuation
    exact hQ

/-- **A grinding loop helper is placed**, at every round, by trees exact at every node, by
induction on the rounds left. -/
theorem grindLoop_at (hfit : Lift.RunsFit fs cert) {κ : ℕ} (hκ : 11 ≤ κ) {e : ℕ × FnId × FnId}
    (he : FoldRoundsIs e) (hb : e.1 ∈ grindBitsDeployed) (hb0 : e.1 ≠ 0)
    (hl : coreProgram.loop e.2.2 = true) (hpin : grindPinChk e = true) :
    FoldLoopAt fs cert κ e exT := by
  obtain ⟨bits, name, loop⟩ := e
  obtain ⟨-, fn, hf, hps, hbody⟩ := he
  dsimp only at hb hb0 hl hbody
  rw [foldLoopBody, ite_eq_right hb0] at hbody
  have hpin' : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll []
      (grindLoopBody bits loop) = true := by
    have h : (bits == 0 || Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll []
        (grindLoopBody bits loop)) = true := hpin
    rw [Bool.or_eq_true, beq_iff_eq] at h
    exact h.resolve_left hb0
  have hwords : ∀ m, foldLoopWords fs (bits, name, loop) m = m * fs loop + fs (tailKey loop) :=
    fun m ↦ by
      show m * (fs loop + if bits = 0 then fs fn_idx% «plain_round» else 0) + _ = _
      rw [ite_eq_right hb0, Nat.add_zero]
  intro n hn chE curE alE sqE rounds
  induction rounds with
  | nil => exact fun _ _ _ _ _ h ↦ absurd rfl h
  | cons r rest ih =>
    intro k a S claim out _ hk hrun
    rw [hwords]
    exact grindLoop_stepAt hfit hκ hb hb0 hf hps hbody hl hpin' hn chE curE alE sqE r rest k a S
      claim out hk hrun fun hne a' S' claim' out' h ↦ by
        have := ih (k + 1) a' S' claim' out' hne (by
          rw [List.length_cons] at hk
          omega) h
        rwa [hwords] at this

end
end LeanVM.Guest.B1.Pcs
