/-
  LeanVM.Guest.B1.Digest.AnyPlaced

  `child_claim_list_any` complete, placed, by a tree of honest shape (`anyHonest`) popping its claims'
  indices, within `anyB`, on a memory holding a child's claims.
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

On a memory holding a child's `n` claims at slots `o j` (`ChildMem`, marks `base · g^j`), the chain buffer the honest
one (`chainBuf`), the reference function's meaning holds with the list's digest (`anyAt_of`); the map's valuation
of it runs the straight body, its callees the loops (`AnyLoopPlaced`) and the last claims (`ChildLastPlaced`), each
popping its claims' indices, so the tree pops `idxPops o 0 n` (`child_claim_list_any_completeAtTB`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs LowDef)

@[expose] public section

/-! ## The memory's meaning -/

section Mem

variable {rd : Reader}

/-- **A loop of child claims' frames on the honest memory**: from the counter `1` to `g^M`, frame `q` the claims
`I0 + G q ..<`, the records at `g^c0` the honest ones. -/
theorem anyCall_of {f : FnId} {G nb : ℕ}
    (hiff : ∀ rd k n e r b l c, coreProgram.Rel rd f [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → CaFrameM G nb rd c e r b l (gen ^ j))
    (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb) {κ : ℕ} (hlow : LowDef κ rd)
    {M c0 eP rg L N I0 B0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hSB : 16 * (claimCells * I0) = rate * B0) (hM : M < 2 ^ 34) (hN : I0 + G * M ≤ N)
    (hx : claimCells * (I0 + G * M) ≤ cells.length) (hL : L ≤ 2 ^ κ) (hcan : CellsCanonical cells N)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j)) (hrec : LoopRecs rd G nb c0 I0 B0 0 M cells) :
    AnyCallM rd f (gen ^ 0) (gen ^ M) (gen ^ eP) (gen ^ rg) (base * gen ^ I0) (gen ^ (L - 1)) (gen ^ c0) := by
  refine ⟨isInK_gen_add _ _, fun hne => (hiff rd 0 _ _ _ _ _ _).mpr ⟨M, ?_, rfl, fun j _ hj h => ?_,
    fun j _ hj => ⟨_, _, caFrameAt_of hlow hB hnb hSB hmem ?_ ?_ hL hcan hcs
      fun i h1 h2 => hrec i (by omega) (by omega)⟩⟩⟩
  · rcases Nat.eq_zero_or_pos M with h | h
    · exact absurd (e_add_eq_zero_iff.mpr (by rw [h])) hne
    · exact h
  · exact absurd (gen_pow_inj' (by omega) hM h) (by omega)
  · have := Nat.mul_le_mul_left G (show j + 1 ≤ M by omega); omega
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) hx

theorem pow_chain (x a b : ℕ) : gen ^ x * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState =
    gen ^ (x + keccakState * (a + b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem pow_marks (base : E) (a b : ℕ) : base * (gen ^ a) ^ claimBig * (gen ^ b) ^ claimGroup =
    base * gen ^ (claimBig * a + claimGroup * b) := by
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring

/-- **`child_claim_list_any`'s meaning on its honest memory**: the claims at `g^eP` and their marks at `g^rg`
(`ChildMem`), the honest chain buffer at `g^c0`; the digest the list's. -/
theorem anyAt_of (hlow : LowDef 23 rd) {n c0 eP rg L : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hn : n < 2 ^ 23) (hL : L < 2 ^ 23) (hL0 : 0 < L) (hl : cells.length = claimCells * n)
    (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hz : ReadsAt rd (gen ^ c0) (chainBuf cells (bigsOf n) (frames n))) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    ChildAnyAt rd (gen ^ (L - 1)) (gen ^ c0)
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb, hr, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have hlim : gen ^ L = gen ^ (L - 1) * gen := by rw [← pow_succ, Nat.sub_add_cancel hL0]
  have hrec : ∀ q, q ≤ a + b → RecState rd (gen ^ (c0 + keccakState * q))
      (absorbChunks (recBlocks a q) zeroState (cellsBytes (cells.take (claimCells * recClaims a q)))) :=
    fun q hq => chainBuf_rec hz (by omega)
  have hz0 : RecAt rd (gen ^ c0) zeroRec := by
    have := chainBuf_rec hz (q := 0) (by omega)
    rwa [honestRec_zero, Nat.mul_zero, Nat.add_zero] at this
  obtain ⟨tb, htb⟩ := load_gpow23 hlow ha'
  obtain ⟨tg, htg⟩ := load_gpow23 hlow (show b < 2 ^ 23 by omega)
  refine ⟨hlim, hz0, ?_, ?_, ?_, ⟨tb, htb⟩, ⟨tg, htg⟩⟩
  · have := anyCall_of child_claim_list_any_loop0_iff (by decide) (by decide) hlow (M := a) (c0 := c0) (I0 := 0)
      (B0 := 0) (o := o) (cells := cells) (base := base) (by decide) (by omega) (by omega)
      (by rw [hl, hn']; exact Nat.mul_le_mul_left _ (by omega)) hL.le hcan hcs hmem (fun j _ hj => by
        have := hrec j (by omega)
        rwa [recBlocks_le hj, recClaims_le hj, ← Nat.zero_add (bigBlocks * j), ← Nat.zero_add (claimBig * j)] at this)
    rwa [pow_zero, mul_one] at this
  · have e1 : gen ^ c0 * (gen ^ a) ^ keccakState = gen ^ (c0 + keccakState * a) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm a]
    have e2 : base * (gen ^ a) ^ claimBig = base * gen ^ (claimBig * a) := by rw [← pow_mul, Nat.mul_comm a]
    have := anyCall_of child_claim_list_any_loop1_iff (by decide) (by decide) hlow (M := b)
      (c0 := c0 + keccakState * a) (I0 := claimBig * a) (B0 := bigBlocks * a) (o := o) (cells := cells) (base := base)
      (by simp only [claimCells, claimBig, rate, bigBlocks]; ring) (by omega) (by omega)
      (by rw [hl, hn']; exact Nat.mul_le_mul_left _ (by omega)) hL.le hcan hcs hmem (fun j _ hj => by
        have := hrec (a + j) (by omega)
        rwa [recBlocks_add, recClaims_add, Nat.mul_add keccakState a j, ← Nat.add_assoc] at this)
    rw [pow_zero] at this
    rwa [e1, e2]
  · rw [pow_chain, pow_marks]
    have hat := childLastAt_honest (k := r) (S := claimBig * a + claimGroup * b)
      (B := bigBlocks * a + groupBlocks * b) hlow
      (by simp only [claimCells, claimBig, claimGroup, rate, bigBlocks, groupBlocks]; ring)
      (by have := hrec (a + b) le_rfl; rwa [recBlocks_add, recClaims_add] at this) hmem (by omega)
      (by rw [hl, hn']) hL.le hcan hcs hd
    obtain ⟨init, hst, hlo, hcl, hcm, hcn, hch⟩ := hat
    exact ⟨r, hr17, gen_pow_eq_ofK r, init, hst, _, _, hlo, hcl, hcm, hcn, hch⟩

end Mem

/-! ## Placed -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTBR kidsBoundL CompleteAtDTBR Returns flatCalls bufL OutsOk)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append spliceS)
open LeanVM.Guest.Budget (NodeHonest)

/-- The last claims' callee on `n` claims. -/
noncomputable def anLastF (n : ℕ) : FnId := cclNames.getD (lastIdx n) 0

theorem cclNames_getElem! : ∀ i < 17, cclNames[i]! = cclNames.getD i 0 := by decide +kernel

/-- `child_claim_list_any`'s callees on `n` claims, its honest chain buffer at `g^c0`, its digest `[d0, d1]`: each
reads the caller's words and the buffer. -/
noncomputable def anKids (Lin : Layout) (eP rg L n c0 : ℕ) (base : E) (cells : List E) (d0 d1 : E) : List Kid :=
  let L' := Lin ++ [(c0, chainBuf cells (bigsOf n) (frames n))]
  [⟨fn_idx% «child_claim_list_any_loop0», decide (bigsOf n ≠ 0), [gen ^ 0, gen ^ bigsOf n, gen ^ eP, gen ^ rg,
      base * gen ^ 0, gen ^ (L - 1), gen ^ c0], L', Returns []⟩,
    ⟨fn_idx% «child_claim_list_any_loop1», decide (groupsOf n ≠ 0), [gen ^ 0, gen ^ groupsOf n, gen ^ eP, gen ^ rg,
      base * gen ^ (claimBig * bigsOf n), gen ^ (L - 1), gen ^ (c0 + keccakState * bigsOf n)], L', Returns []⟩,
    ⟨anLastF n, true, [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)), gen ^ eP, gen ^ rg,
      base * gen ^ (claimBig * bigsOf n + claimGroup * groupsOf n), gen ^ (L - 1)], L', Returns [d0, d1]⟩]

/-- The callees' pops: their claims' indices. -/
noncomputable def anPss (o : ℕ → ℕ) (n : ℕ) : List (List Pop) :=
  [idxPops o 0 (claimBig * bigsOf n), idxPops o (claimBig * bigsOf n) (claimGroup * groupsOf n),
    idxPops o (claimBig * bigsOf n + claimGroup * groupsOf n) (n % claimGroup)]

/-- The callees' bounds. -/
noncomputable def anBs (fs : FnId → ℕ) (n : ℕ) : List ℕ :=
  [walkLoopB fs fn_idx% «child_claim_list_any_loop0» (bigsOf n),
    walkLoopB fs fn_idx% «child_claim_list_any_loop1» (groupsOf n), fs (anLastF n)]

theorem an_kidsBound (fs : FnId → ℕ) (Lin : Layout) (eP rg L n c0 : ℕ) (base : E) (cells : List E) (d0 d1 : E) :
    fs fn_idx% «child_claim_list_any» + [keccakState * frames n].sum +
      kidsBoundL fs (anKids Lin eP rg L n c0 base cells d0 d1) (anBs fs n) = anyB fs n := by
  unfold anKids anBs anyB walkB anLastF walkLoopB
  by_cases ha : bigsOf n = 0 <;> by_cases hb : groupsOf n = 0 <;> simp [kidsBoundL, ha, hb]

theorem anKids_lin {Lin : Layout} {eP rg L n c0 : ℕ} {base : E} {cells : List E} {d0 d1 : E} :
    ∀ k ∈ anKids Lin eP rg L n c0 base cells d0 d1, k.Lin = Lin ++ [(c0, chainBuf cells (bigsOf n) (frames n))] := by
  simp [anKids]

theorem kidsT_true : ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, (∀ T ∈ Ts, ∀ t, T t) →
    KidsT cs Ts ks
  | _ :: _, T :: _, _ :: _, h => ⟨fun _ => h T List.mem_cons_self _, kidsT_true fun T' hT' => h T' (List.mem_cons_of_mem _ hT')⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

theorem an_flatCalls {σ : Val} {n : ℕ}
    (hr : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ (n % claimGroup))
    (h0 : decide (σ (.n (val% «child_claim_list_any» "s3#1")) ≠ 0) = decide (bigsOf n ≠ 0))
    (h1 : decide (σ (.n (val% «child_claim_list_any» "s6#1")) ≠ 0) = decide (groupsOf n ≠ 0)) :
    flatCalls anPre σ = anyCalls n σ := by
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hlog : logG (σ (.n (val% «child_claim_list_any» "rest"))) = n % claimGroup := by
    rw [hr, logG_gen_pow (by omega)]
  obtain ⟨n0, n0'⟩ := anPre_noDisp
  obtain ⟨c0, c0'⟩ := anPre_calls
  have key : anPre.filterMap (Stmt.callSF σ) = (dPre anPre).filterMap Main.Stmt.callS ++
      ((Stmt.callSF σ (dStmt anPre)).toList ++ (dPost anPre).filterMap Main.Stmt.callS) := by
    conv_lhs => rw [anPre_split]
    rw [List.filterMap_append, List.filterMap_cons, filterMap_callSF _ n0, filterMap_callSF _ n0']
    cases Stmt.callSF σ (dStmt anPre) <;> simp
  unfold flatCalls anyCalls anyLast
  rw [key, c0, c0', anPre_disp, show lastIdx n = n % claimGroup from rfl,
    cclNames_getElem! (n % claimGroup) (by simp only [claimGroup] at hr17 ⊢; omega)]
  simp only [Stmt.callSF, hlog, Option.toList, List.nil_append, List.append_nil, List.cons_append, List.map_cons,
    List.map_nil, Main.mkCall, h0, h1]

/-- **The callees are complete** within their bounds, by trees popping their claims' indices. -/
theorem an_kidsDTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hn : n < 2 ^ 23) (hL : L < 2 ^ 23) (hl : cells.length = claimCells * n)
    (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    KidsDTBR fs cert 23 (anKids Lin eP rg L n c0 base cells d0 d1)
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
  set buf := chainBuf cells a (frames n) with hbuf
  have hbl : buf.length = keccakState * frames n := length_chainBuf _ _ _
  have hmK : ∀ rd, MemL rd (Lin ++ [(c0, buf)]) →
      (∀ q, q ≤ a + b → RecState rd (gen ^ (c0 + keccakState * q))
        (absorbChunks (recBlocks a q) zeroState (cellsBytes (cells.take (claimCells * recClaims a q))))) ∧
      ChildMem rd rg eP L n o cells (fun j => base * gen ^ j) :=
    fun rd h => ⟨fun q hq => chainBuf_rec (Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _))
      (by omega), hmem rd (memL_append.mp h).1⟩
  have hRb : ∀ i < keccakState * frames n, RegionL (Lin ++ [(c0, buf)]) (c0 + i) := fun i hi =>
    ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_add_right _ _, by rw [hbl]; omega⟩
  have hRl : ∀ i, RegionL Lin i → RegionL (Lin ++ [(c0, buf)]) i :=
    fun i ⟨q, hq, h⟩ => ⟨q, List.mem_append_left _ hq, h⟩
  have hx : ∀ m, m ≤ n → claimCells * m ≤ cells.length := fun m hm => by
    rw [hl]; exact Nat.mul_le_mul_left _ hm
  refine ⟨fun ht => ?_, fun ht => ?_, fun _ => ?_, trivial⟩
  · simp only [decide_eq_true_eq] at ht
    exact anyLoop0_completeAtBP fs cert (c0 := c0) (M := a) (N := n) (by omega) (by omega) (by omega)
      (hx _ (by omega)) hL.le hcan hcs
      (fun rd h => ⟨fun j _ hj => by
        have := (hmK rd h).1 j (by omega)
        rwa [recBlocks_le hj, recClaims_le hj, ← Nat.zero_add (bigBlocks * j), ← Nat.zero_add (claimBig * j)] at this,
        (hmK rd h).2⟩)
      (fun i hi => hRb i (by rw [hfr]; simp only [keccakState] at hi ⊢; omega)) (fun j hj => hRl _ (hR2 j hj))
      (fun j hj c hc => hRl _ (hR3 j hj c hc))
  · simp only [decide_eq_true_eq] at ht
    exact anyLoop1_completeAtBP fs cert (c0 := c0 + keccakState * a) (a := a) (M := b) (N := n) (by omega)
      (by omega) (by omega) (hx _ (by omega)) hL.le hcan hcs
      (fun rd h => ⟨fun j _ hj => by
        have := (hmK rd h).1 (a + j) (by omega)
        rwa [recBlocks_add, recClaims_add, Nat.mul_add keccakState a j, ← Nat.add_assoc] at this, (hmK rd h).2⟩)
      (fun i hi => by rw [Nat.add_assoc]; exact hRb _ (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
      (fun j hj => hRl _ (hR2 j hj)) (fun j hj c hc => hRl _ (hR3 j hj c hc))
  · exact ccl_completeAtBP fs cert (k := r) (stP := c0 + keccakState * (a + b)) (N := n)
      (S := claimBig * a + claimGroup * b) (B := bigBlocks * a + groupBlocks * b) hr17
      (by simp only [claimCells, claimBig, claimGroup, rate, bigBlocks, groupBlocks]; ring) (by omega)
      (by rw [hl, hn']) hL.le hcan hcs
      (fun rd h => ⟨by have := (hmK rd h).1 (a + b) le_rfl; rwa [recBlocks_add, recClaims_add] at this,
        (hmK rd h).2⟩)
      (fun i hi => by rw [Nat.add_assoc]; exact hRb _ (by rw [hfr]; simp only [keccakState] at hi ⊢; omega))
      (fun j hj => hRl _ (hR2 _ (by omega))) (fun j hj c hc => hRl _ (hR3 _ (by omega) c hc)) hd

/-- What the tree's valuation exposes: the honest words (`anyQ`), its calls, and its skeleton's entries, the
callees'. -/
def AnQ (n : ℕ) (rd : Reader) (σ : Val) : Prop :=
  anyQ n σ ∧ σ (.n (val% «child_claim_list_any» "rest")) = gen ^ (n % claimGroup) ∧
    flatCalls anPre σ = anyCalls n σ ∧ ∀ ks : List (List Pop),
      spliceS rd σ (anPre.filterMap popSD) ks = ((List.range 3).map fun i => ks.getD i []).flatten

/-- **The valuation of the honest memory**: the map's of `anyRef`'s names at `anRho`. -/
theorem an_sigma {Lin : Layout} {eP rg L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23) (hl : cells.length = claimCells * n)
    (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) {rd : Reader}
    (hlow : LowDef 23 rd) (hcm : ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hz : ReadsAt rd (gen ^ c0) (chainBuf cells (bigsOf n) (frames n))) (outs : List (List E × Layout))
    (ho : OutsOk (anKids Lin eP rg L n c0 base cells d0 d1) outs) :
    ∃ σ : Val, (fn% «child_claim_list_any»).params.map σ =
        [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] ∧
      walk σ (fn% «child_claim_list_any»).body = .ret (anPre.flatMap (flEvs σ))
        [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")] ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (fn% «child_claim_list_any»).body False (fun r => r = [d0, d1]) ∧
      (anPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) =
        [keccakState * frames n] ∧
      ((anPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases c0 [keccakState * frames n]).map (fun b => ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls anPre σ) (anKids Lin eP rg L n c0 base cells d0 d1) outs ∧
      (∀ q ∈ anPre.flatMap (B1.loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (bufL c0 [keccakState * frames n] [chainBuf cells (bigsOf n) (frames n)]) i)) ∧
      AnQ n rd σ := by
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set r := n % claimGroup with hr
  have hr17 : r < claimGroup := by simp only [hr, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := anPre_parts
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hcm 0 hn0).1
  have hat := anyAt_of hlow hn hL hL0 hl hcan hcs hcm hz hd
  obtain ⟨-, -, -, -, -, ⟨tb, htb⟩, ⟨tg, htg⟩⟩ := id hat
  set ρ := anRho (gen ^ eP) (gen ^ rg) base (gen ^ L) (gen ^ a) (gen ^ b) (gen ^ r) (gen ^ (L - 1)) (gen ^ c0) tb tg
    d0 d1 with hρ
  have hsat : Cmd.SatList rd ρ anyRef.body := (anyRef_body_iff ρ).mpr ⟨hat, htb, htg⟩
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = [d0, d1]) an_linked rfl hsat rfl
    (an_callsOk rd)
  obtain ⟨s_e, s_reg, s_base, s_b, s_g, s_r, s_lg, s_ch, s_c7, s_mid, s_midb, s_last, s_tail, c1, c2, c3, c4, r0,
    r1⟩ := anσ ρ
  obtain ⟨e1, e2, e3, e4, -, -⟩ := an_evals ρ
  set σ := anMap.sig ρ with hσ
  have v7 : σ (.n (val% «child_claim_list_any» "chain~7")) = gen ^ (keccakState * frames n) := by
    rw [s_c7]
    show chSize (gen ^ a) (gen ^ b) = _
    have hx : ∀ x : E, x * x * x * (x * x * x) * (x * x * x * (x * x * x)) * x = x ^ 13 := fun x => by ring
    simp only [chSize, hx, word_gen]
    rw [show gen ^ a * gen ^ b * gen = gen ^ (a + b + 1) by rw [pow_succ, pow_add], ← pow_mul, hfr, Nat.mul_comm]
  have hL64 : keccakState * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [keccakState]; omega
  have hrest : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ r := s_r
  have t1 : decide (σ (.n (val% «child_claim_list_any» "s3#1")) ≠ 0) = decide (a ≠ 0) := by
    rw [c1]; show decide (word 1 0 + gen ^ a ≠ 0) = _
    simp only [Ne, word1_add_eq_zero (show a < 2 ^ 64 - 1 by omega)]
  have t2 : decide (σ (.n (val% «child_claim_list_any» "s6#1")) ≠ 0) = decide (b ≠ 0) := by
    rw [c3]; show decide (word 1 0 + gen ^ b ≠ 0) = _
    simp only [Ne, word1_add_eq_zero (show b < 2 ^ 64 - 1 by omega)]
  have hfc : flatCalls anPre σ = anyCalls n σ := an_flatCalls hrest t1 t2
  refine ⟨σ, hp.trans rfl, an_walk σ hrest hr17, hh, ?_, ?_, ?_, ?_, ⟨⟨s_b, s_g, s_r, v7, ?_, ?_⟩, hrest, hfc, ?_⟩⟩
  · rw [hall]; simp [v7, logG_gen_pow hL64]
  · rw [hall]; simp [s_ch, hρ, anRho, gen_pow_eq_ofK, bases]
  · rw [hfc]
    simp only [anyCalls, anyLast, anKids] at ho ⊢
    have hlf : cclNames[lastIdx n]! = anLastF n :=
      cclNames_getElem! _ (by show n % claimGroup < 17; simp only [claimGroup] at hr17 ⊢; omega)
    match outs, ho with
    | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
      obtain ⟨h3, -⟩ := h3 rfl
      refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩,
        hlf, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_singleton, c2, s_b, s_e, s_reg, s_base, s_lg, s_ch]
        show [word 1 0, gen ^ a, gen ^ eP, gen ^ rg, base, gen ^ (L - 1), gen ^ c0] = _
        rw [word_one, pow_zero, mul_one]
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_singleton, c4, s_g, s_e, s_reg, s_midb, s_lg, s_mid, e1, e2]
        show [word 1 0, gen ^ b, gen ^ eP, gen ^ rg, base * (gen ^ a) ^ claimBig, gen ^ (L - 1),
          gen ^ c0 * (gen ^ a) ^ keccakState] = _
        rw [word_one, pow_zero, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm a claimBig,
          Nat.mul_comm a keccakState]
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_singleton, s_last, s_e, s_reg,
          s_tail, s_lg, e3, e4]
        show [gen ^ c0 * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState, gen ^ eP, gen ^ rg,
          base * (gen ^ a) ^ claimBig * (gen ^ b) ^ claimGroup, gen ^ (L - 1)] = _
        rw [pow_chain, pow_marks]
      · rw [h3, List.map_cons, List.map_singleton, r0, r1]; rfl
  · rw [B1.flatMap_loadsEv σ _ hnl, anPre_loads]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hi
    refine ⟨c0 + i, by rw [s_ch]; exact Da.limb0_gen_pow_mul c0 i, Or.inr ⟨_, List.mem_singleton_self _,
      Nat.le_add_right _ _, ?_⟩⟩
    rw [length_chainBuf, hfr]; simp only [keccakState] at hi ⊢; omega
  · rw [c2, word_one]
  · rw [c4, word_one]
  · intro ks
    rw [anPre_pops]
    rcases ks with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, ks⟩⟩⟩ <;> simp [spliceS, List.range_succ]

theorem idxPops_cat (o : ℕ → ℕ) {s A t B : ℕ} (h : t = s + A) :
    idxPops o s A ++ idxPops o t B = idxPops o s (A + B) := by
  subst h; exact idxPops_append o s A B

/-- **The tree's pops**: the callees', claims `0 ..< n`. -/
theorem an_pops (o : ℕ → ℕ) {n : ℕ} :
    ((List.range (anPss o n).length).map fun i => (anPss o n).getD i []).flatten = idxPops o 0 n := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  simp only [anPss, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.map_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
  rw [idxPops_cat o (by omega), idxPops_cat o (by omega)]
  congr 1; omega

theorem an_kidsPopsOk (o : ℕ → ℕ) (n : ℕ) (σ : Val) : KidsPopsOk (anyCalls n σ) (anPss o n) := by
  unfold anyCalls anPss
  refine ⟨fun h => ?_, fun h => ?_, fun h => by simp [anyLast] at h, trivial⟩
  · simp only [decide_eq_false_iff_not, not_not] at h
    simp [h, idxPops]
  · simp only [decide_eq_false_iff_not, not_not] at h
    simp [h, idxPops]

/-- **`child_claim_list_any_completeAtTB` by a tree satisfying `Every Q`**, `Q` holding at the node and its callees'
trees satisfying it (`hK`). -/
theorem child_claim_list_any_completeAtTBQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells)))
    {Q : Reader → FnId → Val → Prop} (hQf : ∀ rd σ, Q rd fn_idx% «child_claim_list_any» σ)
    (hK : ∀ c0, KidsDTBR fs cert 23 (anKids Lin eP rg L n c0 base cells d0 d1)
      (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (anBs fs n)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => (anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) ∧ t.Every (Q rd)) (anyB fs n) := by
  obtain ⟨hst, haddrs, hall, hnl, hnd⟩ := anPre_parts
  set buf := chainBuf cells (bigsOf n) (frames n) with hbuf
  have hbufL : ∀ c0, bufL c0 [keccakState * frames n] [buf] = [(c0, buf)] := fun _ => rfl
  have hKB : ∀ c0, kidsBoundL fs (anKids Lin eP rg L n c0 base cells d0 d1) (anBs fs n) =
      kidsBoundL fs (anKids Lin eP rg L n 0 base cells d0 d1) (anBs fs n) := fun _ => rfl
  have key := completeAt_selDTBRR (fs := fs) (cert := cert) an_find an_not_loop 23 Lin
    [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1]
    (vs := [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")]) hst haddrs
    [keccakState * frames n] (fun _ => [buf]) (fun _ => by simp [hbuf, length_chainBuf])
    (fun fp => anKids Lin eP rg L n (fp + fs fn_idx% «child_claim_list_any») base cells d0 d1) (AnQ n)
    (fun rd => (anPss o n).map fun p t => t.pops coreProgram rd = p ∧ t.Every (Q rd)) (anBs fs n)
    (kidsBoundL fs (anKids Lin eP rg L n 0 base cells d0 d1) (anBs fs n))
    (fun fp => hK _) (fun fp => (hKB _).le)
    (fun fp rd => by simp [anKids, anPss])
    (fun fp k hk _ i hi => by
      rw [anKids_lin k hk] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      rw [anKids_lin k hk]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    (fun fp outs ho rd hlow hB hLin => by
      have hz : ReadsAt rd (gen ^ (fp + fs fn_idx% «child_claim_list_any»)) buf := by
        rw [hbufL] at hB; exact Da.reads_of_memL hB (List.mem_singleton_self _)
      exact an_sigma hn0 hn hL hl hcan hcs hd hlow (hmem rd hLin) hz outs ho)
  refine (key.monoV (by rw [← an_kidsBound fs Lin eP rg L n 0 base cells d0 d1]) fun rd t rets hv hH => ?_)
  obtain ⟨σ, ks, rfl, hQ, hcs, hlen, hkT⟩ := hH
  obtain ⟨hQa, hrest, hfc, hsk⟩ := hQ
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hkv := hv
  obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hk0⟩ := hkv
  rw [an_find] at hf0
  obtain rfl := Option.some.inj hf0
  rw [hcs _ es0 vs0 an_find hw0, hfc] at hk0
  refine ⟨⟨⟨σ, ks, rfl, hQa, fun fn es vs hf hw => (hcs fn es vs hf hw).trans hfc,
    by rw [← hfc]; exact hlen.trans (by simp [anPss, anyTs]), ?_⟩, ?_⟩,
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
    rw [an_walk σ hrest hr17] at hw'
    obtain ⟨rfl, -⟩ := Out.ret.inj hw'
    rw [splice_flatND _ hnd, hsk, popsKids_of_kidsT hk (kidsT_map_left hkT) (an_kidsPopsOk o n σ)]
    exact an_pops o

/-- **`child_claim_list_any` is complete, placed, by a tree of honest shape popping its claims' indices,
within `anyB`**: a child's `0 < n < 2^23` claims at slots `o j < L < 2^23` of the caller's table at `g^eP`,
their coverage slots at `g^rg` marked `base · g^j` (`ChildMem`), among the caller's words; the digest
`[d0, d1]` the list's. -/
theorem child_claim_list_any_completeAtTB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hcan : CellsCanonical cells n) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1]) (fun rd t => anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) (anyB fs n) :=
  (child_claim_list_any_completeAtTBQ fs cert hn0 hn hL hl hcan hcs hmem hd (Q := fun _ _ _ => True)
    (fun _ _ => trivial) fun _ => kidsDTBR_monoV _ _ _ _ (an_kidsDTBR fs cert hn hL hl hcan hcs hmem hR2 hR3 hd)
      fun i _ _ _ _ t _ _ _ _ _ _ _ h => getD_map_imp (fun _ hp => ⟨hp, Tree.every_true t⟩) i h).mono le_rfl
    fun _ _ h => h.1

end Placed

end
end LeanVM.Guest.B1.Digest
