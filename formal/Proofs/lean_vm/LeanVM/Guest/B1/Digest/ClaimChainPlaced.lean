/-
  LeanVM.Guest.B1.Digest.ClaimChainPlaced

  `claim_list_chain` complete, placed, by a tree of honest shape (`chHonest`), within `chB`, on a
  memory holding the claims.
-/

module

public import LeanVM.Guest.B1.Digest.BrFlat
public import LeanVM.Guest.B1.Digest.ChainKids
public import LeanVM.Guest.B1.Digest.ClaimChain
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Digest.ListShapes
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«claim_list_chain__L»
import LeanVM.KernelRfl

/-!
# `claim_list_chain`, placed

The body is one straight run (`ch_body`, `ch_walk`): the zero record, the big frames' loop, the groups' loop, the
tail. Its placed parts the kernel evaluates (`chPre_*`). On a memory holding the claims, its own chain buffer the
honest one (`chainBuf nc`), the meaning holds (`chainAt_of`) and the tail returns the claims' digest
(`claim_list_chain_completeAtTB`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk LowDef)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-! ## The body -/

/-- A branch's condition and arms. -/
def iteParts : Stmt → V × List Stmt × List Stmt
  | .ite c z n => (c, z, n)
  | _ => (.n 0, [], [])

/-- A statement other than a `dispatch`. -/
def notDisp : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem dispOk_of {σ : Val} {l : List Stmt} (h : l.all notDisp = true) : ∀ t ∈ l, DispOk σ t := by
  intro t ht
  have := List.all_eq_true.mp h t ht
  cases t <;> trivial

/-- `claim_list_chain`'s core function at a compiled size. -/
noncomputable def chFn (W : ListFns) : Fn := W.pick (fn% «claim_list_chain__L5») (fn% «claim_list_chain__L3»)

/-- `claim_list_chain`'s link map at a compiled size. -/
noncomputable def chMap (W : ListFns) : Map ChName := W.pick chMap5 chMap3

/-- `claim_list_chain`'s statements before its `ret`. -/
noncomputable def chPre (W : ListFns) : List Stmt := (chFn W).body.dropLast

theorem ch_find (hW : W ∈ listFnsAll) : coreProgram.find? W.chain = some (chFn W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «claim_list_chain__L5»
  · exact find% «claim_list_chain__L3»

/-- **`claim_list_chain`'s core function is linked to `chRef`**, calls included, at a compiled size. -/
theorem ch_linked (hW : W ∈ listFnsAll) : (chMap W).checkC (chFn W) (chRef W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ch_linked5
  · exact ch_linked3

theorem ch_body (hW : W ∈ listFnsAll) :
    (chFn W).body = chPre W ++ [.ret [.n (chvRet0 W), .n (chvRet1 W)]] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem ch_params (hW : W ∈ listFnsAll) : (chFn W).params =
    [.n (valf% «claim_list_chain» "entries_ptr"), .n (valf% «claim_list_chain» "n_g"),
      .n (valf% «claim_list_chain» "bigs"), .n (valf% «claim_list_chain» "groups"),
      .n (valf% «claim_list_chain» "rest")] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem ch_not_loop (hW : W ∈ listFnsAll) : coreProgram.loop W.chain = false := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

private theorem ch_shape (hW : W ∈ listFnsAll) :
    brFlatL (chPre W) = true ∧ (chPre W).all notIte = true ∧ (chPre W).all notDisp = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The walk under `σ`**: the straight run. -/
theorem ch_walk (hW : W ∈ listFnsAll) (σ : Val) : walk σ (chFn W).body =
    .ret ((chPre W).flatMap (flEvs σ)) [.n (chvRet0 W), .n (chvRet1 W)] := by
  obtain ⟨hb, h1, h2⟩ := ch_shape hW
  rw [ch_body hW, walk_selL_ret σ _ _ hb (by rw [selL_of_notIte σ _ h1]; exact dispOk_of h2), selL_of_notIte σ _ h1]

/-! ## What the run places, calls and loads -/

theorem chPre_parts (hW : W ∈ listFnsAll) :
    (chPre W).all Core.Stmt.flat = true ∧ (chPre W).filterMap Main.Stmt.addrS = [] ∧
    (chPre W).filterMap Main.Stmt.allocSz =
      [(.n (valf% «claim_list_chain» "chain"), .inr (.n (valf% «claim_list_chain» "chain~7")))] ∧
    (chPre W).all B1.noLoadIte = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem chPre_loads (hW : W ∈ listFnsAll) : (chPre W).filterMap B1.Stmt.loadS =
    (List.range keccakState).map fun i => ((.n (valf% «claim_list_chain» "chain") : V), i) := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem chPre_calls (hW : W ∈ listFnsAll) : (chPre W).filterMap Main.Stmt.callS =
    [(some (.n (valf% «claim_list_chain» "s2#1")), W.chainLoop0,
        [.n (valf% «claim_list_chain» "s2#2"), .n (valf% «claim_list_chain» "bigs"),
          .n (valf% «claim_list_chain» "entries_ptr"), .n (valf% «claim_list_chain» "chain")], []),
      (some (.n (chvGroupSum W)), W.chainLoop1,
        [.n (chvGroupOne W), .n (valf% «claim_list_chain» "groups"),
          .n (chvMidEntries W), .n (valf% «claim_list_chain» "mid")], []),
      (none, W.tail,
        [.n (chvLast W), .n (chvLastEntries W), .n (valf% «claim_list_chain» "rest")],
        [.n (chvD0 W), .n (chvD1 W)])] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-! ## The valuation of the names -/

/-- A valuation of `chRef`'s names. -/
def chRho (e ng b g r chain tb tg tr tn d0 d1 : E) : ChName → E
  | .e => e | .ng => ng | .b => b | .g => g | .r => r | .chain => chain
  | .tb => tb | .tg => tg | .tr => tr | .tn => tn | .d0 => d0 | .d1 => d1

/-- The chain buffer's size, `(bigs · groups · g)^KECCAK_STATE` as the core IR computes it. -/
def chSize (b g : E) : E :=
  let x := b * g * word 2 0
  x * x * x * (x * x * x) * (x * x * x * (x * x * x)) * x

/-- **The core values at a valuation of `chRef`'s names**: their terms' words. -/
theorem chσ (hW : W ∈ listFnsAll) (ρ : ChName → E) :
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "entries_ptr")) = ρ .e ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "bigs")) = ρ .b ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "groups")) = ρ .g ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "rest")) = ρ .r ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "chain")) = ρ .chain ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "chain~7")) = chSize (ρ .b) (ρ .g) ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "mid")) = chMid.eval ρ ∧
    (chMap W).sig ρ (.n (chvMidEntries W)) = (chMidE W.cells).eval ρ ∧
    (chMap W).sig ρ (.n (chvLast W)) = chLast.eval ρ ∧
    (chMap W).sig ρ (.n (chvLastEntries W)) = (chLastE W.cells).eval ρ ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "s2#1")) = word 1 0 + ρ .b ∧
    (chMap W).sig ρ (.n (valf% «claim_list_chain» "s2#2")) = word 1 0 ∧
    (chMap W).sig ρ (.n (chvGroupSum W)) = word 1 0 + ρ .g ∧
    (chMap W).sig ρ (.n (chvGroupOne W)) = word 1 0 ∧
    (chMap W).sig ρ (.n (chvD0 W)) = ρ .d0 ∧
    (chMap W).sig ρ (.n (chvD1 W)) = ρ .d1 := by
  rcases W.eq_of_mem hW with rfl | rfl <;>
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl⟩

/-! ## The memory's relation -/

section Mem

variable {rd : Reader}

/-- A product of powers of `gen`, the last two raised to `keccakState`, is one power of `gen`. -/
theorem pow3 (x a b : ℕ) : gen ^ x * (gen ^ a) ^ keccakState * (gen ^ b) ^ keccakState =
    gen ^ (x + keccakState * (a + b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

private theorem powE (x a b : ℕ) : gen ^ x * (gen ^ a) ^ (nc * claimBig) *
    (gen ^ b) ^ (nc * claimGroup) = gen ^ (x + nc * (claimBig * a + claimGroup * b)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem gen_isInK_one (a : ℕ) : IsInK (gen ^ a + 1) := by
  have := isInK_gen_add a 0; rwa [pow_zero] at this

theorem gen_add_one_eq_zero {a : ℕ} (ha : a < 2 ^ 64 - 1) : gen ^ a + 1 = 0 ↔ a = 0 := by
  rw [e_add_eq_zero_iff, gen_pow_eq_one_iff ha]

theorem gen_add_gen_eq_zero {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) :
    gen ^ a + gen ^ b = 0 ↔ a = b := by
  rw [e_add_eq_zero_iff]; exact ⟨gen_pow_inj ha hb, fun h => h ▸ rfl⟩

theorem word1_add_eq_zero {b : ℕ} (hb : b < 2 ^ 64 - 1) : word 1 0 + gen ^ b = 0 ↔ b = 0 := by
  rw [e_add_eq_zero_iff, word_one]
  constructor
  · intro h; exact (gen_pow_eq_one_iff hb).mp h.symm
  · intro h; rw [h, pow_zero]

theorem load_gpow23 (hlow : LowDef 23 rd) {a : ℕ} (ha : a < 2 ^ 23) : ∃ t, LoadHolds rd (gen ^ a) 0 t := by
  rw [gen_pow_eq_ofK]; exact memOK_load hlow ha

/-- **The chain's relation on its honest memory**: `0 < n < 2^23` claims' cells at `g^eP`, the honest chain
buffer at `g^c0`; the digest is the claims'. -/
theorem chainAt_of (hW : W ∈ listFnsAll) {c0 eP n : ℕ} {cells : List E} (hlow : LowDef 23 rd) (hn : n < 2 ^ 23)
    (hl : cells.length = W.cells * n)
    (hz : ReadsAt rd (gen ^ c0) (chainBuf W.cells cells (bigsOf n) (frames n))) (hr : ReadsAt rd (gen ^ eP) cells)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) :
    ClaimChainAt W rd (gen ^ c0)
      [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (digestCells (keccak256 (cellsBytes cells))) := by
  have hnc : 1 ≤ W.cells := ListFns.cells_pos W hW
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  set c := n % claimGroup with hc
  have hn' : n = claimBig * a + claimGroup * b + c := by
    simp only [ha, hb, hc, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hc17 : c < claimGroup := by simp only [hc, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  have hrec : ∀ q, q ≤ a + b → RecState rd (gen ^ (c0 + keccakState * q))
      (absorbChunks (recBlocks W.cells a q) zeroState (cellsBytes (cells.take (W.cells * recClaims a q)))) :=
    fun q hq => chainBuf_rec hz (by omega)
  obtain ⟨tb, htb⟩ := load_gpow23 hlow ha'
  obtain ⟨tg, htg⟩ := load_gpow23 hlow (show b < 2 ^ 23 by omega)
  obtain ⟨tr, htr⟩ := load_gpow23 hlow (show c < 2 ^ 23 by simp only [claimGroup] at hc17; omega)
  obtain ⟨tn, htn⟩ := load_gpow23 hlow hn
  have hz0 : RecAt rd (gen ^ c0) zeroRec := by
    have := chainBuf_rec hz (q := 0) (by omega)
    rwa [honestRec_zero, Nat.mul_zero, Nat.add_zero] at this
  refine ⟨hz0, ⟨by rw [← pow_zero gen]; exact isInK_gen_add 0 a, fun h => ?_⟩,
    ⟨by rw [← pow_zero gen]; exact isInK_gen_add 0 b, fun h => ?_⟩, ?_, ⟨tb, htb⟩, ⟨tg, htg⟩, ⟨tr, htr⟩, ?_,
    ⟨tn, htn⟩⟩
  · rw [← pow_zero gen] at h
    have ha0 : a ≠ 0 := fun e => h ((gen_add_gen_eq_zero (by norm_num) (by omega)).mpr e.symm)
    have := loop_rel (claim_list_chain_loop0_iff hW) (rate_bigBlocks _) (bigBlocks_pos hnc) (c := c0) (eP := eP) (S0 := 0) (B0 := 0)
      (k := 0) (m := a) (cells := cells) (by simp) (by omega) (by omega)
      (fun j _ hj => by
        have := hrec j (by omega)
        rwa [recBlocks_le hj, recClaims_le hj, ← Nat.zero_add ((bigBlocks W.cells) * j), ← Nat.zero_add (claimBig * j)] at this)
      (by rw [hl, hn']; exact Nat.mul_le_mul_left _ (by omega)) hr hcs
    rwa [Nat.mul_zero, Nat.add_zero, pow_zero] at this
  · rw [← pow_zero gen] at h
    have hb0 : b ≠ 0 := fun e => h ((gen_add_gen_eq_zero (by norm_num) (by omega)).mpr e.symm)
    have e1 : gen ^ c0 * (gen ^ a) ^ keccakState = gen ^ (c0 + keccakState * a) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm a]
    have e2 : gen ^ eP * (gen ^ a) ^ (W.cells * claimBig) = gen ^ (eP + W.cells * (claimBig * a)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e1, e2]
    have := loop_rel (claim_list_chain_loop1_iff hW) (rate_groupBlocks _) (groupBlocks_pos hnc) (c := c0 + keccakState * a) (eP := eP)
      (S0 := claimBig * a) (B0 := (bigBlocks W.cells) * a) (k := 0) (m := b) (cells := cells)
      (by rw [bigBlocks_eq]; simp only [claimBig, rate]; ring)
      (by omega) (by omega) (fun j _ hj => by
        have := hrec (a + j) (by omega)
        rwa [recBlocks_add, recClaims_add, Nat.mul_add keccakState a j, ← Nat.add_assoc] at this)
      (by rw [hl, hn']; exact Nat.mul_le_mul_left _ (by omega)) hr hcs
    rwa [pow_zero] at this
  · rw [pow3, powE]
    refine tail_honest (S := claimBig * a + claimGroup * b) (B := (bigBlocks W.cells) * a + (groupBlocks W.cells) * b) hc17
      (rate_frames _ _ _) ?_ (by rw [hl, hn'])
      (by ring) hr hcs
    have := hrec (a + b) le_rfl
    rwa [recBlocks_add, recClaims_add] at this
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1
    simp only [claimBig, claimGroup] at hn' ⊢; omega

end Mem

/-! ## Placed -/

section Placed

open LeanVM.Guest.B1 (Kid KidsDTB kidsBoundL CompleteAtDTB CompleteAtDTBR Returns flatCalls bufL)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK memL_append)

/-- `claim_list_chain`'s callees on `n` claims at `g^eP`, its chain buffer at `g^c0`: each reads the caller's
words and the buffer. -/
noncomputable def chKids (W : ListFns) (Lin : Layout) (eP n c0 : ℕ) (cells : List E) : List Kid :=
  let L := Lin ++ [(c0, chainBuf W.cells cells (bigsOf n) (frames n))]
  [⟨W.chainLoop0, decide (bigsOf n ≠ 0), [gen ^ 0, gen ^ bigsOf n, gen ^ eP, gen ^ c0], L,
      Returns []⟩,
    ⟨W.chainLoop1, decide (groupsOf n ≠ 0),
      [gen ^ 0, gen ^ groupsOf n, gen ^ (eP + W.cells * (claimBig * bigsOf n)),
        gen ^ (c0 + keccakState * bigsOf n)], L, Returns []⟩,
    ⟨W.tail, true,
      [gen ^ (c0 + keccakState * (bigsOf n + groupsOf n)),
        gen ^ (eP + W.cells * (claimBig * bigsOf n + claimGroup * groupsOf n)), gen ^ (n % claimGroup)], L,
      Returns (digestCells (keccak256 (cellsBytes cells)))⟩]

/-- The callees' bounds. -/
def chBs (W : ListFns) (fs SB SK : FnId → ℕ) (n : ℕ) : List ℕ :=
  [bigsOf n * iterK fs SK W.chainLoop0 + fs W.chainLoop0,
    groupsOf n * iterK fs SK W.chainLoop1 + fs W.chainLoop1,
    SB W.tail]

theorem ch_kidsBound (fs SB SK : FnId → ℕ) (Lin : Layout) (eP n c0 : ℕ) (cells : List E) :
    fs W.chain + [keccakState * frames n].sum +
      kidsBoundL fs (chKids W Lin eP n c0 cells) (chBs W fs SB SK n) = chB W fs SB SK n := by
  simp [chKids, chBs, chB, chLoopB, kidsBoundL]

theorem filterMap_callSF {σ : Val} : ∀ l : List Stmt, l.all notDisp = true →
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.filterMap_cons, List.filterMap_cons, filterMap_callSF l h.2]
    cases s <;> first | rfl | simp [notDisp] at h

/-- **`claim_list_chain` is complete, placed, by a tree of honest shape, within `chB`**: `0 < n < 2^23` claims'
cells at `g^eP` among the caller's words; its chain buffer the honest one, the digest the claims'. -/
theorem claim_list_chain_completeAtTB (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP n : ℕ}
    {cells : List E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hl : cells.length = W.cells * n)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) (hLe : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ eP) cells)
    {SB SK : FnId → ℕ}
    (hL0 : TotalLeOn coreProgram fs W.chainLoop0 LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK W.chainLoop0 + fs W.chainLoop0))
    (hL1 : TotalLeOn coreProgram fs W.chainLoop1 LoopPre (fun a => logG (a.getD 1 0) *
      iterK fs SK W.chainLoop1 + fs W.chainLoop1))
    (hT : TotalLe coreProgram fs W.tail (fun _ => SB W.tail)) :
    CompleteAtDTB fs cert 23 W.chain Lin
      [gen ^ eP, gen ^ n, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns (digestCells (keccak256 (cellsBytes cells)))) (chHonest W n) (chB W fs SB SK n) := by
  have hnc : 1 ≤ W.cells := ListFns.cells_pos W hW
  set a := bigsOf n with ha
  set b := groupsOf n with hb
  have hn' : n = claimBig * a + claimGroup * b + n % claimGroup := by
    simp only [ha, hb, bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hc17 : n % claimGroup < claimGroup := by simp only [claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb, groupsOf]; omega
  have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
  have hfr : frames n = a + b + 1 := rfl
  obtain ⟨hst, haddrs, hall, hnl⟩ := chPre_parts hW
  obtain ⟨-, -, hnd⟩ := ch_shape hW
  set buf := chainBuf W.cells cells a (frames n) with hbuf
  have hbl : buf.length = keccakState * frames n := length_chainBuf _ _ _
  have hB0 := ch_kidsBound (W := W) fs SB SK Lin eP n 0 cells
  have hKB : ∀ c0, kidsBoundL fs (chKids W Lin eP n c0 cells) (chBs W fs SB SK n) =
      kidsBoundL fs (chKids W Lin eP n 0 cells) (chBs W fs SB SK n) := fun _ => rfl
  have hmemK : ∀ c0 rd, MemL rd (Lin ++ [(c0, buf)]) → ReadsAt rd (gen ^ c0) buf ∧ ReadsAt rd (gen ^ eP) cells :=
    fun c0 rd h => ⟨Da.reads_of_memL (memL_append.mp h).2 (List.mem_singleton_self _), hLe rd (memL_append.mp h).1⟩
  have hbufL : ∀ c0, bufL c0 [keccakState * frames n] [buf] = [(c0, buf)] := fun _ => rfl
  have hrec : ∀ c0 rd, MemL rd (Lin ++ [(c0, buf)]) → ∀ q, q ≤ a + b → RecState rd (gen ^ (c0 + keccakState * q))
      (absorbChunks (recBlocks W.cells a q) zeroState (cellsBytes (cells.take (W.cells * recClaims a q)))) :=
    fun c0 rd h q hq => chainBuf_rec (hmemK c0 rd h).1 (by omega)
  have hcl : W.cells * (claimBig * a + claimGroup * b) ≤ cells.length := by
    rw [hl]; exact Nat.mul_le_mul_left _ (by omega)
  -- the callees
  have hkc : ∀ fp, KidsDTB fs cert 23 (chKids W Lin eP n (fp + fs W.chain) cells) chTs
      (chBs W fs SB SK n) := by
    intro fp
    set c0 := fp + fs W.chain
    refine ⟨fun ht => ?_, fun ht => ?_, fun _ => ?_, trivial⟩
    · simp only [decide_eq_true_eq] at ht
      have := loop_completeAt (fs := fs) (cert := cert) (loop0_pure hW) (claim_list_chain_loop0_iff hW) (rate_bigBlocks _) (bigBlocks_pos hnc)
        (Lin := Lin ++ [(c0, buf)]) (c := c0) (eP := eP) (S0 := 0) (B0 := 0) (k := 0) (m := a) (cells := cells)
        (by simp) (by omega) (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hcl) hcs
        (fun rd h => ⟨fun j _ hj => by
          have := hrec c0 rd h j (by omega)
          rwa [recBlocks_le hj, recClaims_le hj, ← Nat.zero_add ((bigBlocks W.cells) * j), ← Nat.zero_add (claimBig * j)] at this,
          (hmemK c0 rd h).2⟩) hL0 23
      rwa [Nat.mul_zero, Nat.add_zero] at this
    · simp only [decide_eq_true_eq] at ht
      exact loop_completeAt (fs := fs) (cert := cert) (loop1_pure hW) (claim_list_chain_loop1_iff hW) (rate_groupBlocks _) (groupBlocks_pos hnc)
        (Lin := Lin ++ [(c0, buf)]) (c := c0 + keccakState * a) (eP := eP) (S0 := claimBig * a) (B0 := (bigBlocks W.cells) * a)
        (k := 0) (m := b) (cells := cells) (by rw [bigBlocks_eq]; simp only [claimBig, rate]; ring)
        (by omega) (by omega) hcl hcs
        (fun rd h => ⟨fun j _ hj => by
          have := hrec c0 rd h (a + j) (by omega)
          rwa [recBlocks_add, recClaims_add, Nat.mul_add keccakState a j, ← Nat.add_assoc] at this,
          (hmemK c0 rd h).2⟩) hL1 23
    · exact tail_completeAt hW (S := claimBig * a + claimGroup * b) (B := (bigBlocks W.cells) * a + (groupBlocks W.cells) * b) hc17
        (rate_frames _ _ _) (by rw [hl, ← hn'])
        hcs (fun rd h => ⟨by
          have := hrec c0 rd h (a + b) le_rfl
          rwa [recBlocks_add, recClaims_add] at this, (hmemK c0 rd h).2⟩) hT 23
  have key := completeAt_selDTBR (fs := fs) (cert := cert) (ch_find hW) (ch_not_loop hW) 23 Lin
    [gen ^ eP, gen ^ n, gen ^ a, gen ^ b, gen ^ (n % claimGroup)] (digestCells (keccak256 (cellsBytes cells)))
    (vs := [.n (chvRet0 W), .n (chvRet1 W)]) hst haddrs
    [keccakState * frames n] (fun _ => [buf]) (fun _ => by simp [hbl])
    (fun fp => chKids W Lin eP n (fp + fs W.chain) cells)
    (fun _ σ => chQ W n σ ∧ flatCalls (chPre W) σ = chCalls W n σ) chTs (chBs W fs SB SK n)
    (kidsBoundL fs (chKids W Lin eP n 0 cells) (chBs W fs SB SK n)) hkc (fun fp => (hKB _).le)
    (fun _ => by simp [chKids, chTs])
    (fun fp k hk _ i hi => by
      have hkL : k.Lin = Lin ++ [(fp + fs W.chain, buf)] := by
        simp only [chKids, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> rfl
      rw [hkL] at hi
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨q, by rw [hbufL]; exact hq, h⟩)
    (fun fp rd hB hLin k hk => by
      have hkL : k.Lin = Lin ++ [(fp + fs W.chain, buf)] := by
        simp only [chKids, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> rfl
      rw [hkL]; exact memL_append.mpr ⟨hLin, by rwa [hbufL] at hB⟩)
    ?_
  · refine CompleteAtDTB.mono (key.toDTB fun rd t h => ?_) (by omega) (fun _ h => h)
    obtain ⟨σ, ks, rfl, ⟨hQ, hc⟩, hw, hlen, hk⟩ := h
    exact ⟨σ, ks, rfl, hQ, fun fn es vs hf hw' => (hw fn es vs hf hw').trans hc, hc ▸ hlen, hc ▸ hk⟩
  intro fp outs ho rd hlow hB hLin
  set c0 := fp + fs W.chain with hc0
  have hz : ReadsAt rd (gen ^ c0) buf := by
    rw [hbufL] at hB; exact Da.reads_of_memL hB (List.mem_singleton_self _)
  have hca := chainAt_of hW hlow hn hl hz (hLe rd hLin) hcs
  obtain ⟨-, -, -, -, ⟨tb, htb⟩, ⟨tg, htg⟩, ⟨tr, htr⟩, -, tn, htn⟩ := id hca
  set dg := digestCells (keccak256 (cellsBytes cells))
  set ρ := chRho (gen ^ eP) (gen ^ n) (gen ^ a) (gen ^ b) (gen ^ (n % claimGroup)) (gen ^ c0) tb tg tr tn
    (dg.getD 0 0) (dg.getD 1 0)
  have hdg : dg = [dg.getD 0 0, dg.getD 1 0] := rfl
  have hsat : Cmd.SatList rd ρ (chRef W).body := (chRef_body_iff hW ρ).mpr ⟨hca, htb, htg, htr, htn⟩
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = dg) (ch_linked hW) rfl hsat hdg.symm
    (ch_callsOk hW rd)
  obtain ⟨s0, s2, s3, s4, s13, s7, smid, smide, slast, slaste, c1, c2, c3, c4, r0, r1⟩ := chσ hW ρ
  obtain ⟨e1, e2, e3, e4, -⟩ := ch_evals (ListFns.cells_pos W hW) ρ
  set σ := (chMap W).sig ρ
  have v7 : σ (.n (valf% «claim_list_chain» "chain~7")) = gen ^ (keccakState * frames n) := by
    rw [s7]
    show chSize (gen ^ a) (gen ^ b) = _
    have hx : ∀ x : E, x * x * x * (x * x * x) * (x * x * x * (x * x * x)) * x = x ^ 13 := fun x => by ring
    simp only [chSize, hx, word_gen]
    rw [show gen ^ a * gen ^ b * gen = gen ^ (a + b + 1) by rw [pow_succ, pow_add], ← pow_mul, hfr,
      Nat.mul_comm]
  have hL64 : keccakState * frames n < 2 ^ 64 - 1 := by rw [hfr]; simp only [keccakState]; omega
  have t1 : decide (σ (.n (valf% «claim_list_chain» "s2#1")) ≠ 0) = decide (a ≠ 0) := by
    rw [c1]; show decide (word 1 0 + gen ^ a ≠ 0) = _
    simp only [Ne, word1_add_eq_zero (show a < 2 ^ 64 - 1 by omega)]
  have t2 : decide (σ (.n (chvGroupSum W)) ≠ 0) = decide (b ≠ 0) := by
    rw [c3]; show decide (word 1 0 + gen ^ b ≠ 0) = _
    simp only [Ne, word1_add_eq_zero (show b < 2 ^ 64 - 1 by omega)]
  have hfc : flatCalls (chPre W) σ = chCalls W n σ := by
    unfold flatCalls
    rw [filterMap_callSF _ hnd, chPre_calls hW]
    simp only [List.map_cons, List.map_nil, Main.mkCall, t1, t2, chCalls]; rfl
  refine ⟨σ, hp, by rw [ch_walk hW σ], hh, ?_, ?_, ?_, ?_, ⟨⟨?_, ?_, ?_, v7, ?_, ?_⟩, hfc⟩⟩
  · rw [hall]; simp [v7, logG_gen_pow hL64]
  · rw [hall]; simp [s13, ρ, chRho, gen_pow_eq_ofK, bases]
  · rw [hfc]
    simp only [chKids, chCalls] at ho ⊢
    match outs, ho with
    | [o1, o2, o3], ⟨h1, h2, h3, _⟩ =>
      obtain ⟨h3, -⟩ := h3 rfl
      refine ⟨rfl, rfl, fun ht => ⟨?_, by rw [(h1 ht).1]; rfl⟩, rfl, rfl, fun ht => ⟨?_, by rw [(h2 ht).1]; rfl⟩,
        rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_singleton, c2, s2, s0, s13]
        show [word 1 0, gen ^ a, gen ^ eP, gen ^ c0] = _
        rw [word_one, ← pow_zero gen]
      · rw [List.map_cons, List.map_cons, List.map_cons, List.map_singleton, c4, s3, smid, smide, e1, e2]
        show [word 1 0, gen ^ b, gen ^ eP * (gen ^ a) ^ (W.cells * claimBig), gen ^ c0 * (gen ^ a) ^ keccakState] = _
        have q1 : gen ^ eP * (gen ^ a) ^ (W.cells * claimBig) = gen ^ (eP + W.cells * (claimBig * a)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        have q2 : gen ^ c0 * (gen ^ a) ^ keccakState = gen ^ (c0 + keccakState * a) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [word_one, ← pow_zero gen, q1, q2]
      · simp only [List.map_cons, List.map_nil, slast, slaste, s4, e3, e4, ρ, chRho]
        rw [pow3, powE]
      · rw [h3]; simp only [List.map_cons, List.map_nil, r0, r1, ρ, chRho]; rfl
  · rw [B1.flatMap_loadsEv σ _ hnl, chPre_loads hW]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hi
    refine ⟨c0 + i, by rw [s13]; exact Da.limb0_gen_pow_mul c0 i, Or.inr ⟨_, List.mem_singleton_self _,
      Nat.le_add_right _ _, ?_⟩⟩
    rw [hbl, hfr]; simp only [keccakState] at hi ⊢; omega
  · exact s2
  · exact s3
  · exact s4
  · rw [c2, word_one]
  · rw [c4, word_one]

end Placed

end
end LeanVM.Guest.B1.Digest
