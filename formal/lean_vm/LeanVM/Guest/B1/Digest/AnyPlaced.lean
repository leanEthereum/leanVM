/-
  LeanVM.Guest.B1.Digest.AnyPlaced

  `child_claim_list_any` complete, placed, by a tree of honest shape (`anyHonest`) popping its claims'
  indices, within `anyB`, on a free reader holding a child's claims.
-/

module

public import LeanVM.Guest.B1.Digest.AnyBody
public import LeanVM.Guest.B1.Digest.AnyLoopPlaced
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Digest.KidsEvery
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import Mathlib.Tactic.Ring

/-!
# `child_claim_list_any`, placed

On a memory holding a child's `n` claims at slots `o j` (`ChildMem`, marks `base · g^j`), the chain
buffer defined, the reference function's meaning holds with the first frame's offsets `g^(o j)`
(`anyAtO_of`); the map's valuation of it runs the branch the split selects, its callees the loops
(`AnyLoopPlaced`) and the last claims (`ChildLastPlaced`), each popping its claims' indices, so the
tree pops `idxPops o 0 n` (`child_claim_list_any_completeAtTB`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs LowDef)

@[expose] public section

/-- Claims `S ..< S + G`'s offsets. -/
noncomputable def offsOf (o : ℕ → ℕ) (S G : ℕ) : List E := (List.range G).map fun j => gen ^ o (S + j)

/-- Claims `S ..< S + G`'s cells. -/
noncomputable def cellsOf (cells : List E) (S G : ℕ) : List E :=
  (List.range (claimCells * G)).map fun i => cells.getD (claimCells * S + i) 0

/-- The first frame's claims: `CLAIM_BIG` after a big frame, `CLAIM_GROUP` after a group, none when
fresh. -/
def firstG (n : ℕ) : ℕ := if bigsOf n = 0 then (if groupsOf n = 0 then 0 else claimGroup) else claimBig

/-! ## The memory's meaning -/

section Mem

variable {rd : Reader}

theorem anyFirstAt_of {κ : ℕ} (hlow : LowDef κ rd) {G nb c0 eP rg L N : ℕ} {o : ℕ → ℕ} {cells : List E}
    {base : E} (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j)) (hN : G ≤ N)
    (hL : L ≤ 2 ^ κ) (hbuf : BufDef rd c0 (keccakState + fsToken + 1)) :
    AnyFirstAt G nb rd (gen ^ c0) (gen ^ eP) (gen ^ rg) base (gen ^ (L - 1)) (offsOf o 0 G)
      (cellsOf cells 0 G) := by
  obtain ⟨t, ht⟩ := hbuf (keccakState + fsToken) (by omega)
  have h := childClaimAt_of hlow hmem (S := 0) (k := G) (by omega) hL
  rw [pow_zero, mul_one] at h
  exact ⟨by simp [offsOf], by simp [cellsOf], h, 0, 0, t, ChainR.free hlow.free_eq _ _ _ _ _, ht⟩

theorem anyTail_of {κ : ℕ} (hlow : LowDef κ rd) {f c0 eP rg L N S r : ℕ} {o : ℕ → ℕ} {cells : List E}
    {base : E} (hr : r < claimGroup) (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j))
    (hSr : S + r ≤ N) (hL : L ≤ 2 ^ κ) (htok : ∃ t, LoadHolds rd (gen ^ c0) fsToken t) (d0 d1 : E) :
    AnyTailM f rd (gen ^ c0) (gen ^ eP) (gen ^ rg) (base * gen ^ S) (gen ^ (L - 1)) (gen ^ r) d0 d1 := by
  obtain ⟨tok, htok⟩ := htok
  refine ⟨r, hr, gen_pow_eq_ofK r, if f = 1 then none else some tok, ?_, offsOf o S r, cellsOf cells S r,
    by simp [offsOf], by simp [cellsOf], childClaimAt_of hlow hmem hSr hL, ChainR.free hlow.free_eq _ _ _ _ _⟩
  unfold TokOk
  split_ifs
  · rfl
  · exact ⟨tok, rfl, htok⟩

theorem anyCall_of {f : FnId} {G nb : ℕ}
    (hiff : ∀ rd k n c e r b l, coreProgram.Rel rd f [gen ^ k, n, c, e, r, b, l] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → CaFrameM G nb rd c e r b l (gen ^ j))
    {κ : ℕ} (hlow : LowDef κ rd) {k0 M c0 eP rg L N I0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hk0 : k0 ≤ M) (hM : M < 2 ^ 34) (hN : I0 + G * M ≤ N) (hL : L ≤ 2 ^ κ)
    (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j))
    (hbuf : BufDef rd c0 (keccakState * (M + 1))) :
    AnyCallM rd f (gen ^ k0) (gen ^ M) (gen ^ c0) (gen ^ eP) (gen ^ rg) (base * gen ^ I0) (gen ^ (L - 1)) := by
  refine ⟨isInK_gen_add _ _, fun hne => (hiff rd k0 _ _ _ _ _ _).mpr ⟨M, ?_, rfl, fun j _ hj h => ?_,
    fun j _ hj => ⟨_, _, caFrameAt_of hlow hmem ?_ hL fun i hi => hbuf i ?_⟩⟩⟩
  · rcases Nat.lt_or_ge k0 M with h | h
    · exact h
    · exact absurd (e_add_eq_zero_iff.mpr (by rw [show k0 = M by omega])) hne
  · exact absurd (gen_pow_inj' (by omega) hM h) (by omega)
  · have := Nat.mul_le_mul_left G (show j + 1 ≤ M by omega); omega
  · have := Nat.mul_le_mul_left keccakState (show j + 2 ≤ M + 1 by omega); omega

theorem pow_chain (x a b : ℕ) : gen ^ x * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState =
    gen ^ (x + keccakState * (a + b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem pow_marks (base : E) (a b : ℕ) : base * (gen ^ a) ^ claimBig * (gen ^ b) ^ claimGroup =
    base * gen ^ (claimBig * a + claimGroup * b) := by
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring

/-- **`child_claim_list_any`'s meaning on its honest memory**: the claims at `g^eP` and their marks
at `g^rg` (`ChildMem`), the chain buffer at `g^c0` defined, any digest (a free reader); the first
frame's offsets `g^(o j)`. -/
theorem anyAtO_of (hlow : LowDef 23 rd) {n c0 eP rg L : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hbuf : BufDef rd c0 (keccakState * frames n)) (d0 d1 : E) :
    ChildAnyAtO rd (gen ^ (L - 1)) (gen ^ c0) (offsOf o 0 (firstG n)) (cellsOf cells 0 (firstG n))
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set c := n % claimGroup with hc
  have hn' : n = claimBig * a + claimGroup * b + c := by
    simp only [ha, hb, hc, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hc17 : c < claimGroup := by simp only [hc, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hmem 0 hn0).1
  have hL' : L ≤ 2 ^ 23 := hL.le
  have hlim : gen ^ L = gen ^ (L - 1) * gen := by rw [← pow_succ, Nat.sub_add_cancel hL0]
  have htail : ∀ f, AnyTailM f rd (gen ^ c0 * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState) (gen ^ eP)
      (gen ^ rg) (base * (gen ^ a) ^ claimBig * (gen ^ b) ^ claimGroup) (gen ^ (L - 1)) (gen ^ c) d0 d1 := by
    intro f
    rw [pow_chain, pow_marks]
    refine anyTail_of hlow hc17 hmem (by omega) hL' ?_ d0 d1
    obtain ⟨t, ht⟩ := hbuf (keccakState * (a + b) + fsToken) (by rw [hfr]; simp only [keccakState, fsToken]; omega)
    exact ⟨t, by rw [pow_add, loadHolds_mul_gen_pow]; exact ht⟩
  have hbuf1 : a + b ≠ 0 → BufDef rd c0 (keccakState + fsToken + 1) := fun h i hi =>
    hbuf i (by rw [hfr]; simp only [keccakState, fsToken] at hi ⊢; omega)
  obtain ⟨tb, htb⟩ := load_gpow23 hlow ha'
  obtain ⟨tg, htg⟩ := load_gpow23 hlow (show b < 2 ^ 23 by omega)
  refine ⟨hlim, gen_isInK_one a, fun h0 => ⟨gen_isInK_one b, fun _ => htail 1, fun hb0 => ⟨?_, ?_, htail 0⟩⟩,
    fun h0 => ⟨?_, ?_, ?_, htail 0⟩, ⟨tb, htb⟩, ⟨tg, htg⟩⟩
  · have ha0 : a = 0 := (gen_add_one_eq_zero (by omega)).mp h0
    have hb0' : b ≠ 0 := fun h => hb0 ((gen_add_one_eq_zero (by omega)).mpr h)
    have hG : firstG n = claimGroup := by simp only [firstG, ← ha, ← hb, ha0, hb0', ↓reduceIte]
    rw [hG]
    exact anyFirstAt_of hlow hmem (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL' (hbuf1 (by omega))
  · have ha0 : a = 0 := (gen_add_one_eq_zero (by omega)).mp h0
    have := anyCall_of (f := fn_idx% «child_claim_list_any_loop0»)
      child_claim_list_any_loop0_iff hlow (k0 := 1) (M := b) (c0 := c0) (I0 := 0) (by
        have hb0' : b ≠ 0 := fun h => hb0 ((gen_add_one_eq_zero (by omega)).mpr h); omega)
      (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL' hmem
      (fun i hi => hbuf i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
    rwa [pow_zero, mul_one, pow_one] at this
  · have ha0 : a ≠ 0 := fun h => h0 ((gen_add_one_eq_zero (by omega)).mpr h)
    have hG : firstG n = claimBig := by simp only [firstG, ← ha, ha0, ↓reduceIte]
    rw [hG]
    exact anyFirstAt_of hlow hmem (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL' (hbuf1 (by omega))
  · have ha0 : a ≠ 0 := fun h => h0 ((gen_add_one_eq_zero (by omega)).mpr h)
    have := anyCall_of (f := fn_idx% «child_claim_list_any_loop1»)
      child_claim_list_any_loop1_iff hlow (k0 := 1) (M := a) (c0 := c0) (I0 := 0) (by omega)
      (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL' hmem
      (fun i hi => hbuf i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
    rwa [pow_zero, mul_one, pow_one] at this
  · have e1 : gen ^ c0 * (gen ^ a) ^ keccakState = gen ^ (c0 + keccakState * a) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm a]
    have e2 : base * (gen ^ a) ^ claimBig = base * gen ^ (claimBig * a) := by rw [← pow_mul, Nat.mul_comm a]
    have := anyCall_of (f := fn_idx% «child_claim_list_any_loop2»)
      child_claim_list_any_loop2_iff hlow (k0 := 0) (M := b) (c0 := c0 + keccakState * a)
      (I0 := claimBig * a) (by omega) (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL' hmem
      (fun i hi => hbuf.drop (keccakState * a) i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
    rw [pow_zero] at this
    rwa [e1, e2]

end Mem

/-! ## Placed -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTBR kidsBoundL CompleteAtDTBR Returns flatCalls bufL OutsOk)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append spliceS)
open LeanVM.Guest.Budget (NodeHonest)

/-- The run on `n` claims. -/
noncomputable def anSelOf (n : ℕ) : List Stmt :=
  if bigsOf n = 0 then (if groupsOf n = 0 then anSel0 else anSel1) else anSel2

/-- The last claims' callee on `n` claims. -/
noncomputable def anLastF (n : ℕ) : FnId := cclNames.getD (lastIdx n) 0

theorem cclNames_getElem! : ∀ i < 34, cclNames[i]! = cclNames.getD i 0 := by decide +kernel

/-- `child_claim_list_any`'s callees on `n` claims, its chain buffer at `g^c0` (all zeros), its digest
`[d0, d1]`: each reads the caller's words and the buffer. -/
noncomputable def anKids (Lin : Layout) (eP rg L n c0 : ℕ) (base d0 d1 : E) : List Kid :=
  let L' := Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]
  let tl : Kid := ⟨anLastF n, true, [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)), gen ^ eP, gen ^ rg,
    base * gen ^ (claimBig * bigsOf n + claimGroup * groupsOf n), gen ^ (L - 1)], L', Returns [d0, d1]⟩
  if bigsOf n = 0 then
    if groupsOf n = 0 then [tl]
    else [⟨fn_idx% «child_claim_list_any_loop0», decide (groupsOf n ≠ 1), [gen ^ 1, gen ^ groupsOf n, gen ^ c0,
        gen ^ eP, gen ^ rg, base * gen ^ 0, gen ^ (L - 1)], L', Returns []⟩, tl]
  else [⟨fn_idx% «child_claim_list_any_loop1», decide (bigsOf n ≠ 1), [gen ^ 1, gen ^ bigsOf n, gen ^ c0,
      gen ^ eP, gen ^ rg, base * gen ^ 0, gen ^ (L - 1)], L', Returns []⟩,
    ⟨fn_idx% «child_claim_list_any_loop2», decide (groupsOf n ≠ 0), [gen ^ 0, gen ^ groupsOf n,
      gen ^ (c0 + keccakState * bigsOf n), gen ^ eP, gen ^ rg, base * gen ^ (claimBig * bigsOf n), gen ^ (L - 1)],
      L', Returns []⟩, tl]

/-- The callees' pops: their claims' indices. -/
noncomputable def anPss (o : ℕ → ℕ) (n : ℕ) : List (List Pop) :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then [idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)]
    else [idxPops o (0 + claimGroup * 1) (claimGroup * (groupsOf n - 1)),
      idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)]
  else [idxPops o (0 + claimBig * 1) (claimBig * (bigsOf n - 1)),
    idxPops o (claimBig * bigsOf n + claimGroup * 0) (claimGroup * (groupsOf n - 0)),
    idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)]

/-- The callees' bounds. -/
noncomputable def anBs (fs : FnId → ℕ) (n : ℕ) : List ℕ :=
  if bigsOf n = 0 then
    if groupsOf n = 0 then [fs (anLastF n)]
    else [walkLoopB fs fn_idx% «child_claim_list_any_loop0» 1 (groupsOf n), fs (anLastF n)]
  else [walkLoopB fs fn_idx% «child_claim_list_any_loop1» 1 (bigsOf n),
    walkLoopB fs fn_idx% «child_claim_list_any_loop2» 0 (groupsOf n), fs (anLastF n)]

theorem an_kidsBound (fs : FnId → ℕ) (Lin : Layout) (eP rg L n c0 : ℕ) (base d0 d1 : E) :
    fs fn_idx% «child_claim_list_any» + [keccakState * frames n].sum +
      kidsBoundL fs (anKids Lin eP rg L n c0 base d0 d1) (anBs fs n) = anyB fs n := by
  unfold anKids anBs anyB walkB anLastF walkLoopB
  split_ifs <;> simp [kidsBoundL] <;> (try split_ifs) <;> simp_all

theorem anKids_lin {Lin : Layout} {eP rg L n c0 : ℕ} {base d0 d1 : E} :
    ∀ k ∈ anKids Lin eP rg L n c0 base d0 d1, k.Lin = Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))] := by
  unfold anKids; split_ifs <;> simp

theorem kidsT_true : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, (∀ T ∈ Ts, ∀ t, T t) →
    KidsT cs Ts ks
  | _ :: _, T :: _, _ :: _, h => ⟨fun _ => h T List.mem_cons_self _, kidsT_true fun T' hT' => h T' (List.mem_cons_of_mem _ hT')⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

theorem idxPops_zero (o : ℕ → ℕ) (s : ℕ) : idxPops o s 0 = [] := rfl

theorem an_flatCalls {σ : Val} {n : ℕ}
    (hr : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ (n % claimGroup))
    (h0 : bigsOf n = 0 → groupsOf n ≠ 0 →
      decide (σ (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#1")) ≠ 0) = decide (groupsOf n ≠ 1))
    (h1 : bigsOf n ≠ 0 → decide (σ (.n (val% «child_claim_list_any» "s7.t.s2#1")) ≠ 0) = decide (bigsOf n ≠ 1) ∧
      decide (σ (.n (val% «child_claim_list_any» "s7.t.s3#1")) ≠ 0) = decide (groupsOf n ≠ 0)) :
    flatCalls (anSelOf n) σ = anyCalls n σ := by
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hlog : logG (σ (.n (val% «child_claim_list_any» "rest"))) = n % claimGroup := by
    rw [hr, logG_gen_pow (by omega)]
  obtain ⟨s0, s1, s2⟩ := anSel_split
  obtain ⟨n0, n0', n1, n1', n2, n2'⟩ := anSel_noDisp
  obtain ⟨d0, d1, d2⟩ := anSel_disp
  obtain ⟨c0, c0', c1, c1', c2, c2'⟩ := anSel_calls
  have key : ∀ l, l = dPre l ++ dStmt l :: dPost l → (dPre l).all notDisp = true → (dPost l).all notDisp = true →
      l.filterMap (Stmt.callSF σ) = (dPre l).filterMap Main.Stmt.callS ++
        ((Stmt.callSF σ (dStmt l)).toList ++ (dPost l).filterMap Main.Stmt.callS) := by
    intro l hl ha hb
    conv_lhs => rw [hl]
    rw [List.filterMap_append, List.filterMap_cons, filterMap_callSF _ ha, filterMap_callSF _ hb]
    cases Stmt.callSF σ (dStmt l) <;> simp
  unfold flatCalls anSelOf anyCalls anyLast
  split_ifs with ha hb
  · rw [key _ s0 n0 n0', c0, c0', d0]
    have hi : lastIdx n = 17 + n % claimGroup := by simp only [lastIdx, ha, hb, and_self, ↓reduceIte]
    rw [hi, cclNames_getElem! (17 + n % claimGroup) (by omega)]
    simp only [Stmt.callSF, hlog, (cclNames_take _ hr17).2, Option.toList, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, Main.mkCall]
  · rw [key _ s1 n1 n1', c1, c1', d1]
    have hi : lastIdx n = n % claimGroup := by simp [lastIdx, ha, hb]
    rw [hi, cclNames_getElem! (n % claimGroup) (by omega)]
    simp only [Stmt.callSF, hlog, (cclNames_take _ hr17).1, Option.toList, List.nil_append, List.append_nil,
      List.cons_append, List.map_cons, List.map_nil, Main.mkCall, h0 ha hb]
  · rw [key _ s2 n2 n2', c2, c2', d2]
    have hi : lastIdx n = n % claimGroup := by simp [lastIdx, ha]
    rw [hi, cclNames_getElem! (n % claimGroup) (by omega)]
    simp only [Stmt.callSF, hlog, (cclNames_take _ hr17).1, Option.toList, List.nil_append, List.append_nil,
      List.cons_append, List.map_cons, List.map_nil, Main.mkCall, (h1 ha).1, (h1 ha).2]

/-- **The callees are complete** within their bounds, by trees popping their claims' indices. -/
theorem an_kidsDTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E) :
    KidsDTBR fs cert 23 (anKids Lin eP rg L n c0 base d0 d1)
      (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p) (anBs fs n) := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb, hr, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have hmK : ∀ rd, MemL rd (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]) →
      BufDef rd c0 (keccakState * frames n) ∧ ChildMem rd rg eP L n o cells (fun j => base * gen ^ j) :=
    fun rd h => ⟨bufDef_zero (Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _)),
      hmem rd (memL_append.mp h).1⟩
  have hRb : ∀ i < keccakState * frames n,
      RegionL (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]) (c0 + i) := fun i hi =>
    ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_add_right _ _, by simp; omega⟩
  have hRl : ∀ i, RegionL Lin i → RegionL (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))]) i :=
    fun i ⟨q, hq, h⟩ => ⟨q, List.mem_append_left _ hq, h⟩
  have hlast : ∀ f, f < 2 → lastIdx n = claimGroup * f + r →
      CompleteAtDTBR fs cert 23 (anLastF n) (Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))])
        [gen ^ (c0 + keccakState * (a + b)), gen ^ eP, gen ^ rg, base * gen ^ (claimBig * a + claimGroup * b),
          gen ^ (L - 1)] (Returns [d0, d1])
        (fun rd t => t.pops coreProgram rd = idxPops o (claimBig * a + claimGroup * b) r) (fs (anLastF n)) := by
    intro f hf hi
    unfold anLastF
    rw [hi]
    refine ccl_completeAtBP fs cert (k := r) (stP := c0 + keccakState * (a + b)) hr17 hf (N := n) (S := claimBig * a + claimGroup * b) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL.le (fun rd h => ⟨?_, (hmK rd h).2⟩)
      (by rw [Nat.add_assoc]; exact hRb _ (by rw [hfr]; simp only [keccakState, fsToken]; omega))
      (fun j hj => hRl _ (hR2 _ (by omega)))
      (fun j hj c hc => hRl _ (hR3 _ (by omega) c hc)) d0 d1
    obtain ⟨t, ht⟩ := (hmK rd h).1 (keccakState * (a + b) + fsToken) (by rw [hfr]; simp only [keccakState, fsToken]; omega)
    exact ⟨t, by rw [pow_add, loadHolds_mul_gen_pow]; exact ht⟩
  unfold anKids anBs anPss
  simp only []
  split_ifs with h0 h1
  · refine ⟨fun _ => hlast 1 (by decide) ?_, trivial⟩
    unfold lastIdx
    split_ifs with hh
    · simp only [hr, claimGroup]
    · exact absurd ⟨h0, h1⟩ hh
  · refine ⟨fun ht => ?_, ⟨fun _ => hlast 0 (by decide) ?_, trivial⟩⟩
    swap
    · unfold lastIdx
      split_ifs with hh
      · exact absurd hh.2 h1
      · simp only [hr, claimGroup]; omega
    simp only [decide_eq_true_eq] at ht
    exact anyLoop0_completeAtBP fs cert (c0 := c0) (I0 := 0) (M := b) (k0 := 1) (by omega) (by omega)
      (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL.le
      (fun rd h => ⟨fun i hi => (hmK rd h).1 i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega), (hmK rd h).2⟩)
      (fun i hi => hRb i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega)) (fun j hj => hRl _ (hR2 j hj))
      (fun j hj c hc => hRl _ (hR3 j hj c hc))
  · refine ⟨fun ht => ?_, ⟨fun ht => ?_, ⟨fun _ => hlast 0 (by decide) ?_, trivial⟩⟩⟩
    rotate_left 2
    · unfold lastIdx
      split_ifs with hh
      · exact absurd hh.1 h0
      · simp only [hr, claimGroup]; omega
    · simp only [decide_eq_true_eq] at ht
      exact anyLoop1_completeAtBP fs cert (c0 := c0) (I0 := 0) (M := a) (k0 := 1) (by omega) (by omega)
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL.le
        (fun rd h => ⟨fun i hi => (hmK rd h).1 i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega), (hmK rd h).2⟩)
        (fun i hi => hRb i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega)) (fun j hj => hRl _ (hR2 j hj))
        (fun j hj c hc => hRl _ (hR3 j hj c hc))
    · simp only [decide_eq_true_eq] at ht
      have := anyLoop2_completeAtBP fs cert (Lin := Lin ++ [(c0, List.replicate (keccakState * frames n) (0 : E))])
        (c0 := c0 + keccakState * a) (I0 := claimBig * a) (M := b) (k0 := 0) (base := base) (o := o)
        (cells := cells) (eP := eP) (rg := rg) (L := L) (N := n) (by omega) (by omega)
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hL.le
        (fun rd h => ⟨fun i hi => (hmK rd h).1.drop (keccakState * a) i
          (by rw [hfr]; simp only [keccakState] at hi ⊢; omega), (hmK rd h).2⟩)
        (fun i hi => by rw [Nat.add_assoc]; exact hRb _ (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
        (fun j hj => hRl _ (hR2 j hj)) (fun j hj c hc => hRl _ (hR3 j hj c hc))
      exact this

/-- What the tree's valuation exposes: the honest words (`anyQ`), the branch conditions, its calls, and its
skeleton's entries, the first frame's claims' indices then the callees'. -/
def AnQ (o : ℕ → ℕ) (n : ℕ) (rd : Reader) (σ : Val) : Prop :=
  anyQ n σ ∧ σ anC = gen ^ bigsOf n + 1 ∧ σ anC2 = gen ^ groupsOf n + 1 ∧
    flatCalls (anSelOf n) σ = anyCalls n σ ∧ ∀ ks : List (List Pop),
      spliceS rd σ ((anSelOf n).filterMap popSD) ks =
        idxPops o 0 (firstG n) ++ ((List.range (anPss o n).length).map fun i => ks.getD i []).flatten

theorem anSelOf_parts (n : ℕ) : (anSelOf n).all Core.Stmt.flat = true ∧
    (anSelOf n).filterMap Main.Stmt.addrS = [] ∧
    (anSelOf n).filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_any» "chain"), .inr (.n (val% «child_claim_list_any» "chain~4")))] ∧
    (anSelOf n).all B1.noLoadIte = true ∧ (anSelOf n).all flatND = true := by
  obtain ⟨f0, f1, f2⟩ := anSel_flat
  obtain ⟨a0, a1, a2⟩ := anSel_addrs
  obtain ⟨b0, b1, b2⟩ := anSel_allocs
  obtain ⟨l0, l1, l2⟩ := anSel_noLoadIte
  obtain ⟨d0, d1, d2⟩ := anSel_flatND
  unfold anSelOf; split_ifs
  exacts [⟨f0, a0, b0, l0, d0⟩, ⟨f1, a1, b1, l1, d1⟩, ⟨f2, a2, b2, l2, d2⟩]

theorem lastIdx_lt34 (n : ℕ) : lastIdx n < 34 := by
  unfold lastIdx; split_ifs <;> omega

/-- **The valuation of the honest memory**: the map's of `anyRef`'s names at `anRho`, the first frame at
the claims' offsets. -/
theorem an_sigma {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n)
    (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E) {rd : Reader}
    (hlow : LowDef 23 rd) (hcm : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hz : BufDef rd c0 (keccakState * frames n)) (outs : List (List E × Layout))
    (ho : OutsOk (anKids Lin eP rg L n c0 base d0 d1) outs) :
    ∃ σ : Val, (fn% «child_claim_list_any»).params.map σ =
        [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] ∧
      walk σ (fn% «child_claim_list_any»).body = .ret ((anSelOf n).flatMap (flEvs σ))
        [.n (val% «child_claim_list_any» "s10#0"), .n (val% «child_claim_list_any» "s10#0[1]")] ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (fn% «child_claim_list_any»).body False (fun r => r = [d0, d1]) ∧
      ((anSelOf n).filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) =
        [keccakState * frames n] ∧
      (((anSelOf n).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases c0 [keccakState * frames n]).map (fun b => ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls (anSelOf n) σ) (anKids Lin eP rg L n c0 base d0 d1) outs ∧
      (∀ q ∈ (anSelOf n).flatMap (B1.loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (bufL c0 [keccakState * frames n]
          [List.replicate (keccakState * frames n) 0]) i)) ∧
      AnQ o n rd σ := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb, hr, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := anSelOf_parts n
  obtain ⟨tb, tg, ry, rt1, rt2, run, out, hsat⟩ := anyRef_bwdAtO (anyAtO_of hlow hn0 hn hL hcm hz d0 d1)
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = [d0, d1]) an_linked rfl hsat rfl
    (an_callsOk rd)
  set ρ := anRho (gen ^ eP) (gen ^ rg) base (gen ^ L) (gen ^ a) (gen ^ b) (gen ^ r) (gen ^ (L - 1)) (gen ^ c0) tb tg
    d0 d1 (offsOf o 0 (firstG n)) (cellsOf cells 0 (firstG n)) ry rt1 rt2 run out with hρ
  obtain ⟨s_e, s_reg, s_base, s_b, s_g, s_r, s_lg, s_ch, s_c4, s_mid, s_midb, s_last, s_tail, sC, sC2, s02a, s02b,
    s12a, s12b, s13a, s13b, r1, r1', r2, r2', r3, r3'⟩ := anσ ρ
  obtain ⟨e1, e2, e3, e4, -, -⟩ := an_evals ρ
  simp only [hρ, anRho] at s_e s_reg s_base s_b s_g s_r s_lg s_ch s_c4 sC sC2 s02a s12a s13a r1 r1' r2 r2' r3 r3'
  have e1 : anMid.eval ρ = gen ^ c0 * (gen ^ a) ^ keccakState := e1
  have e2 : anMidB.eval ρ = base * (gen ^ a) ^ claimBig := e2
  have e3 : anLast.eval ρ = gen ^ c0 * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState := e3
  have e4 : anLastB.eval ρ = base * (gen ^ a) ^ claimBig * (gen ^ b) ^ claimGroup := e4
  have fG0 : a = 0 → b = 0 → firstG n = 0 := fun h0 h1 => by simp only [firstG, ← ha, ← hb, h0, h1, ↓reduceIte]
  have fG1 : a = 0 → b ≠ 0 → firstG n = claimGroup := fun h0 h1 => by
    simp only [firstG, ← ha, ← hb, h0, h1, ↓reduceIte]
  have fG2 : a ≠ 0 → firstG n = claimBig := fun h0 => by simp only [firstG, ← ha, h0, ↓reduceIte]
  set σ := anMap.sig ρ with hσ
  have v4 : σ (.n (val% «child_claim_list_any» "chain~4")) = gen ^ (keccakState * frames n) := by
    rw [s_c4, word_gen, show gen ^ a * gen ^ b * gen = gen ^ (a + b + 1) by rw [pow_succ, pow_add], ← pow_add,
      ← pow_add, hfr]
    exact congrArg (gen ^ ·) (by simp only [keccakState]; ring)
  have hL64 : keccakState * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [keccakState]; omega
  have hC1 : σ anC = 0 ↔ a = 0 := by rw [sC, word_one]; exact gen_add_one_eq_zero (by omega)
  have hC2 : σ anC2 = 0 ↔ b = 0 := by rw [sC2, word_one]; exact gen_add_one_eq_zero (by omega)
  have hrest : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ r := s_r
  have vl : σ (.n (val% «child_claim_list_any» "last")) = gen ^ (c0 + keccakState * (a + b)) := by
    rw [s_last, e3, pow_chain]
  have vt : σ (.n (val% «child_claim_list_any» "tail_base")) = base * gen ^ (claimBig * a + claimGroup * b) := by
    rw [s_tail, e4, pow_marks]
  have t02 : decide (σ (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#1")) ≠ 0) = decide (b ≠ 1) := by
    rw [s02a]; simp only [Ne, word2_add_eq_zero (show b < 2 ^ 64 - 1 by omega)]
  have t12 : decide (σ (.n (val% «child_claim_list_any» "s7.t.s2#1")) ≠ 0) = decide (a ≠ 1) := by
    rw [s12a]; simp only [Ne, word2_add_eq_zero (show a < 2 ^ 64 - 1 by omega)]
  have t13 : decide (σ (.n (val% «child_claim_list_any» "s7.t.s3#1")) ≠ 0) = decide (b ≠ 0) := by
    rw [s13a]; simp only [Ne, word1_add_eq_zero (show b < 2 ^ 64 - 1 by omega)]
  have hfc : flatCalls (anSelOf n) σ = anyCalls n σ :=
    an_flatCalls hrest (fun _ _ => t02) (fun _ => ⟨t12, t13⟩)
  have hoff : ∀ br j, j < firstG n → ρ (.off br j) = gen ^ o (0 + j) := fun br j hj => by
    simp [hρ, anRho, offsOf, List.getD_eq_getElem?_getD, hj]
  refine ⟨σ, hp.trans rfl, ?_, hh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [an_walk σ hrest hr17]
    unfold anSelOf
    by_cases h0 : a = 0
    · rw [ite_eq_left (hC1.mpr h0), ite_eq_left h0]
      by_cases h1 : b = 0
      · rw [ite_eq_left (hC2.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hC2.mp h)), ite_eq_right h1]
    · rw [ite_eq_right (fun h => h0 (hC1.mp h)), ite_eq_right h0]
  · rw [hall]; simp [v4, logG_gen_pow hL64]
  · rw [hall]; simp [s_ch, gen_pow_eq_ofK, bases]
  · rw [hfc]
    unfold anyCalls anyLast
    unfold anKids at ho ⊢
    simp only [← ha, ← hb] at ho ⊢
    have hlf : cclNames[lastIdx n]! = anLastF n := cclNames_getElem! _ (lastIdx_lt34 n)
    split_ifs at ho ⊢ with h0 h1
    · match outs, ho with
      | [o1], ⟨h1, _⟩ =>
        obtain ⟨h1, -⟩ := h1 rfl
        exact ⟨hlf, rfl, fun _ => ⟨by simp only [List.map_cons, List.map_nil, vl, s_e, s_reg, vt, s_lg], by
          rw [h1, List.map_cons, List.map_singleton, r1, r1']; rfl⟩, trivial⟩
    · match outs, ho with
      | [o1, o2], ⟨h1, h2, _⟩ =>
        obtain ⟨h2, -⟩ := h2 rfl
        refine ⟨rfl, by simp only [], fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, hlf, rfl,
          fun _ => ⟨?_, ?_⟩, trivial⟩
        · simp only [List.map_cons, List.map_nil, s02b, s_g, s_ch, s_e, s_reg, s_base, s_lg, word_gen, pow_one,
            pow_zero, mul_one]
        · simp only [List.map_cons, List.map_nil, vl, s_e, s_reg, vt, s_lg]
        · rw [h2, List.map_cons, List.map_singleton, r2, r2']; rfl
    · match outs, ho with
      | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
        obtain ⟨h3, -⟩ := h3 rfl
        refine ⟨rfl, by simp only [], fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, by simp only [],
          fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩, hlf, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
        · simp only [List.map_cons, List.map_nil, s12b, s_b, s_ch, s_e, s_reg, s_base, s_lg, word_gen, pow_one,
            pow_zero, mul_one]
        · simp only [List.map_cons, List.map_nil, s13b, s_g, s_mid, s_midb, e1, e2, s_e, s_reg, s_lg, word_one,
            pow_zero]
          rw [← pow_mul, ← pow_add, ← pow_mul, Nat.mul_comm a keccakState, Nat.mul_comm a claimBig]
        · simp only [List.map_cons, List.map_nil, vl, s_e, s_reg, vt, s_lg]
        · rw [h3, List.map_cons, List.map_singleton, r3, r3']; rfl
  · rw [B1.flatMap_loadsEv σ _ hnl]
    obtain ⟨l0, l1, l2⟩ := anSel_loads
    have hcl : ∀ (br G : ℕ) (bs : List (Tm AnName × ℕ)) (ls : List (V × ℕ)), G = firstG n → G ≤ n →
        (∀ b ∈ bs, b = (.v .chain, keccakState + fsToken)) → 2 ≤ frames n →
        loadsB anMap .reg .e (AnName.off br) G bs ls = true → ∀ q ∈ ls, ∃ i,
          (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ (RegionL Lin i ∨
            RegionL (bufL c0 [keccakState * frames n] [List.replicate (keccakState * frames n) 0]) i) := by
      intro br G bs ls hG hGn hbs h2 hld q hq
      rcases loadsB_sound hld (rg := rg) (eP := eP) (s := 0) (o := o) (by simp [hρ, anRho]) (by simp [hρ, anRho])
        (fun j hj => hoff br j (hG ▸ hj)) hq with
        ⟨j, hj, h⟩ | ⟨j, hj, c, hc, h⟩ | ⟨bb, hb', h, h2'⟩
      · exact ⟨_, h, Or.inl (hR2 _ (by omega))⟩
      · exact ⟨_, h, Or.inl (hR3 _ (by omega) c hc)⟩
      · obtain rfl := hbs bb hb'
        refine ⟨c0 + (keccakState + fsToken), ?_, Or.inr ⟨_, List.mem_singleton_self _, Nat.le_add_right _ _, ?_⟩⟩
        · have h' : σ q.1 = gen ^ c0 := h
          rw [h', h2', Da.limb0_gen_pow_mul]
        · have : keccakState * 2 ≤ keccakState * frames n := Nat.mul_le_mul_left _ h2
          simp only [List.length_replicate, keccakState, fsToken] at this ⊢; omega
    intro q hq
    unfold anSelOf at hq
    split_ifs at hq with h0 h1
    · rcases loadsB_sound l0 (rg := rg) (eP := eP) (s := 0) (o := o) (ρ := ρ) (by simp [hρ, anRho])
        (by simp [hρ, anRho]) (fun j hj => absurd hj (by omega)) hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨bb, hb', -⟩
      · omega
      · omega
      · simp at hb'
    · exact hcl 1 claimGroup _ _ (fG1 h0 h1).symm (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
        (by simp) (by rw [hfr]; omega) l1 q hq
    · exact hcl 2 claimBig _ _ (fG2 h0).symm (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
        (by simp) (by rw [hfr]; omega) l2 q hq
  · refine ⟨⟨s_b, s_g, s_r, v4, fun _ => ⟨by rw [s12b, word_gen], by rw [s13b, word_one]⟩,
      fun _ => by rw [s02b, word_gen]⟩, by rw [sC, word_one], by rw [sC2, word_one], hfc, fun ks => ?_⟩
    obtain ⟨p0, p1, p2⟩ := anSel_pops
    unfold anSelOf anPss
    split_ifs with h0 h1
    · rw [idxSkelB_spliceS p0, fG0 h0 h1]
      rfl
    · rw [idxSkelB_spliceS p1, idxPops]
      have hG : firstG n = claimGroup := fG1 h0 h1
      simp only [List.length_cons, List.length_nil, hG]
      refine congrArg (· ++ _) ?_
      exact List.map_congr_left fun j hj => by rw [hoff 1 j (by rw [hG]; exact List.mem_range.mp hj)]
    · rw [idxSkelB_spliceS p2, idxPops]
      have hG : firstG n = claimBig := fG2 h0
      simp only [List.length_cons, List.length_nil, hG]
      refine congrArg (· ++ _) ?_
      exact List.map_congr_left fun j hj => by rw [hoff 2 j (by rw [hG]; exact List.mem_range.mp hj)]

theorem idxPops_cat (o : ℕ → ℕ) {s A t B : ℕ} (h : t = s + A) :
    idxPops o s A ++ idxPops o t B = idxPops o s (A + B) := by
  subst h; exact idxPops_append o s A B

/-- **The tree's pops**: the first frame's claims' indices, then the callees', claims `0 ..< n`. -/
theorem an_pops (o : ℕ → ℕ) {n : ℕ} :
    idxPops o 0 (firstG n) ++ ((List.range (anPss o n).length).map fun i => (anPss o n).getD i []).flatten =
      idxPops o 0 n := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  unfold firstG anPss
  split_ifs with h0 h1
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, List.range_one, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.getD_cons_zero]
    rw [idxPops_cat o (by simp only [h0, h1]; omega)]
    congr 1; rw [h0, h1] at hn'; omega
  · simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.map_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    rw [← List.append_assoc, idxPops_cat o (by omega), idxPops_cat o (by rw [h0]; simp only [claimGroup]; omega)]
    congr 1; rw [h0] at hn'; simp only [claimGroup, claimBig] at hn' ⊢; omega
  · simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.map_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    rw [← List.append_assoc, ← List.append_assoc, idxPops_cat o (by omega),
      idxPops_cat o (by simp only [claimBig]; omega), idxPops_cat o (by simp only [claimBig, claimGroup]; omega)]
    congr 1; simp only [claimGroup, claimBig] at hn' ⊢; omega

theorem an_kidsPopsOk (o : ℕ → ℕ) (n : ℕ) (σ : Val) : KidsPopsOk (anyCalls n σ) (anPss o n) := by
  unfold anyCalls anPss
  split_ifs with h0 h1
  · exact ⟨fun h => by simp [anyLast] at h, trivial⟩
  · refine ⟨fun h => ?_, fun h => by simp [anyLast] at h, trivial⟩
    simp only [decide_eq_false_iff_not, not_not] at h
    rw [h]; rfl
  · refine ⟨fun h => ?_, fun h => ?_, fun h => by simp [anyLast] at h, trivial⟩
    · simp only [decide_eq_false_iff_not, not_not] at h
      rw [h]; rfl
    · simp only [decide_eq_false_iff_not, not_not] at h
      rw [h]; rfl

/-- **`child_claim_list_any_completeAtTB` by a tree satisfying `Every Q`**, `Q` holding at the node and its callees'
trees satisfying it (`hK`). -/
theorem child_claim_list_any_completeAtTBQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E)
    {Q : Reader → FnId → Val → Prop} (hQf : ∀ rd σ, Q rd fn_idx% «child_claim_list_any» σ)
    (hK : ∀ c0, KidsDTBR fs cert 23 (anKids Lin eP rg L n c0 base d0 d1)
      (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (anBs fs n)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) ∧ t.Every (Q rd)) (anyB fs n) := by
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := anSelOf_parts n
  have hbufL : ∀ c0, bufL c0 [keccakState * frames n] [List.replicate (keccakState * frames n) (0 : E)] =
      [(c0, List.replicate (keccakState * frames n) 0)] := fun _ => rfl
  have hKB : ∀ c0, kidsBoundL fs (anKids Lin eP rg L n c0 base d0 d1) (anBs fs n) =
      kidsBoundL fs (anKids Lin eP rg L n 0 base d0 d1) (anBs fs n) := by
    intro c0; unfold anKids; split_ifs <;> rfl
  have key := completeAt_selDTBRR (fs := fs) (cert := cert) an_find an_not_loop 23 Lin
    [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1]
    (vs := [.n (val% «child_claim_list_any» "s10#0"), .n (val% «child_claim_list_any» "s10#0[1]")]) hst haddrs
    [keccakState * frames n] (fun _ => [List.replicate (keccakState * frames n) 0]) (fun _ => by simp)
    (fun fp => anKids Lin eP rg L n (fp + fs fn_idx% «child_claim_list_any») base d0 d1) (AnQ o n)
    (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (anBs fs n)
    (kidsBoundL fs (anKids Lin eP rg L n 0 base d0 d1) (anBs fs n))
    (fun fp => hK _) (fun fp => (hKB _).le)
    (fun fp rd => by unfold anKids anPss; split_ifs <;> simp)
    (fun fp k hk _ i hi => by
      rw [anKids_lin k hk] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      rw [anKids_lin k hk]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    (fun fp outs ho rd hlow hB hLin => by
      have hz : ReadsAt rd (gen ^ (fp + fs fn_idx% «child_claim_list_any»))
          (List.replicate (keccakState * frames n) 0) := by
        rw [hbufL] at hB; exact Da.reads_of_memL hB (List.mem_singleton_self _)
      obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := an_sigma hn0 hn hL hR2 hR3 d0 d1 hlow (hmem rd hLin)
        (bufDef_zero hz) outs ho
      exact ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  refine (key.monoV (by rw [← an_kidsBound fs Lin eP rg L n 0 base d0 d1]) fun rd t rets hv hH => ?_)
  obtain ⟨σ, ks, rfl, hQ, hcs, hlen, hkT⟩ := hH
  obtain ⟨hQa, hCa, hC2a, hfc, hsk⟩ := hQ
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hkv := hv
  obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hk0⟩ := hkv
  rw [an_find] at hf0
  obtain rfl := Option.some.inj hf0
  rw [hcs _ es0 vs0 an_find hw0, hfc] at hk0
  refine ⟨⟨⟨σ, ks, rfl, hQa, fun fn es vs hf hw => (hcs fn es vs hf hw).trans hfc,
    by rw [← hfc]; exact hlen.trans (by unfold anPss; split_ifs <;> simp [anyTs]), ?_⟩, ?_⟩,
    Tree.every_node.mpr ⟨hQf rd σ, everyKids_of_kidsT_and _ _ ks hk0 (by rw [hfc] at hkT; exact hkT)
      (by rw [← hfc]; exact hlen.trans (by simp))⟩⟩
  · refine kidsT_true fun T hT t => ?_
    simp only [anyTs, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> trivial
  · obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [an_find] at hf'
    obtain rfl := Option.some.inj hf'
    rw [Tree.pops_node an_find hw]
    have hcs' := hcs _ es vs an_find hw
    rw [hcs', hfc] at hk
    rw [hfc] at hkT
    have hw' := hw
    rw [an_walk σ hQa.2.2.1 hr17] at hw'
    obtain ⟨rfl, -⟩ := Out.ret.inj hw'
    have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSelOf n := by
      unfold anSelOf
      have hC1 : σ anC = 0 ↔ bigsOf n = 0 := by
        rw [hCa]; exact gen_add_one_eq_zero (by simp only [bigsOf]; omega)
      have hC2 : σ anC2 = 0 ↔ groupsOf n = 0 := by
        rw [hC2a]; exact gen_add_one_eq_zero (by simp only [groupsOf]; omega)
      by_cases h0 : bigsOf n = 0
      · rw [ite_eq_left (hC1.mpr h0), ite_eq_left h0]
        by_cases h1 : groupsOf n = 0
        · rw [ite_eq_left (hC2.mpr h1), ite_eq_left h1]
        · rw [ite_eq_right (fun h => h1 (hC2.mp h)), ite_eq_right h1]
      · rw [ite_eq_right (fun h => h0 (hC1.mp h)), ite_eq_right h0]
    rw [hsel, splice_flatND _ hnd, hsk, popsKids_of_kidsT hk (kidsT_map_left hkT) (an_kidsPopsOk o n σ)]
    exact an_pops o

/-- **`child_claim_list_any` is complete, placed, by a tree of honest shape popping its claims' indices,
within `anyB`**: a child's `0 < n < 2^23` claims at slots `o j < L < 2^23` of the caller's table at `g^eP`,
their coverage slots at `g^rg` marked `base · g^j` (`ChildMem`), among the caller's words; any digest (a
free reader). -/
theorem child_claim_list_any_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) (d0 d1 : E) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1]) (fun rd t => anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) (anyB fs n) :=
  (child_claim_list_any_completeAtTBQ fs cert hn0 hn hL hmem hR2 hR3 d0 d1 (Q := fun _ _ _ => True)
    (fun _ _ => trivial) fun _ => kidsDTBR_monoV _ _ _ _ (an_kidsDTBR fs cert hn hL hmem hR2 hR3 d0 d1)
      fun i _ _ _ _ t _ _ _ _ _ _ _ h => getD_map_imp (fun _ hp => ⟨hp, Tree.every_true t⟩) i h).mono le_rfl
    fun _ _ h => h.1

end Placed

end
end LeanVM.Guest.B1.Digest
