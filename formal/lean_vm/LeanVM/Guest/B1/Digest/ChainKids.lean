/-
  LeanVM.Guest.B1.Digest.ChainKids

  `claim_list_chain`'s and `claim_list_digest`'s callees complete, placed, within their static
  bounds, on a free reader holding the claims and a zero chain buffer.
-/

module

public import LeanVM.Guest.B1.Digest.ChainLoop
public import LeanVM.Guest.B1.Digest.ClaimTail
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.Memory.Size
public import LeanVM.Guest.B1.Main.IterK
import LeanVM.Guest.B1.Digest.PlacedLib
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.Bits

/-!
# `claim_list_chain`'s callees, placed

On a free reader every `KECCAK` holds, so a frame holds of any memory reading its claims and the
tokens of its records: the claims at `g^eP`, the chain buffer at `g^c0` all zeros
(`loopFrame_of`, `tailM_of`). Each callee is pure: complete within its static bound from its
relation (`completeAt_of_rel_pureBat`), the loops by `claim_list_chain_loop{0,1,2}_iff`, the tails
by `claim_list_tail{0,1}_iff`; `list_split_completeAtDTB` as on the core route.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (CompleteAtDTB Returns completeAt_of_rel_pureBatF completeAtDTB_of_relIn LowDef
  CompleteAtB.toDTB)
open LeanVM.Guest.B1.Main (Layout MemL iterK)

@[expose] public section

variable {rd : Reader}

/-! ## The memory -/

theorem isInK_gen_add (a b : ℕ) : IsInK (gen ^ a + gen ^ b) :=
  isInK_add (gen_pow_isInK a) (gen_pow_isInK b)

/-- The words `xs` from `g^p`, `k` of them from `s`. -/
theorem readsAt_slice {p : ℕ} {xs : List E} (h : ReadsAt rd (gen ^ p) xs) (s k : ℕ)
    (hk : s + k ≤ xs.length) : ReadsAt rd (gen ^ (p + s)) ((xs.drop s).take k) := fun i hi => by
  simp only [List.length_take, List.length_drop] at hi
  rw [pow_add, loadHolds_mul_gen_pow, List.getElem_take, List.getElem_drop]
  exact h (s + i) (by omega)

/-- A word of a zero buffer. -/
theorem load_zero {p L k : ℕ} (h : ReadsAt rd (gen ^ p) (List.replicate L (0 : E))) (hk : k < L) :
    LoadHolds rd (gen ^ p) k 0 := by
  have := h k (by simpa using hk)
  simpa using this

/-- **A buffer of defined words**: `L` words from `g^c0`, each some word of the memory. -/
def BufDef (rd : Reader) (c0 L : ℕ) : Prop := ∀ k < L, ∃ v, LoadHolds rd (gen ^ c0) k v

theorem bufDef_zero {c0 L : ℕ} (h : ReadsAt rd (gen ^ c0) (List.replicate L (0 : E))) : BufDef rd c0 L :=
  fun _ hk => ⟨0, load_zero h hk⟩

theorem BufDef.drop {c0 L : ℕ} (h : BufDef rd c0 L) (s : ℕ) : BufDef rd (c0 + s) (L - s) := fun k hk => by
  obtain ⟨v, hv⟩ := h (s + k) (by omega)
  exact ⟨v, by rw [pow_add, loadHolds_mul_gen_pow]; exact hv⟩

/-- A buffer below `2^κ` on a memory defined there. -/
theorem bufDef_low {κ c0 L : ℕ} (hlow : LowDef κ rd) (h : c0 + L ≤ 2 ^ κ) : BufDef rd c0 L := fun k hk => by
  obtain ⟨v, hv⟩ := memOK_load hlow.low (show c0 + k < 2 ^ κ by omega)
  have h1 : LoadHolds rd (gen ^ c0 * gen ^ k) 0 v := by rw [← pow_add, gen_pow_eq_ofK]; exact hv
  exact ⟨v, by simpa using (loadHolds_mul_gen_pow rd _ k 0 v).mp h1⟩

/-- **Frame `g^j` of a claim-list loop** on a free reader: its claims from `g^eP`, the chain buffer
at `g^c0` defined at records `j` and `j + 1`. -/
theorem loopFrame_of {G nb c0 eP j L : ℕ} {xs : List E} (hf : rd.free = true) (hz : BufDef rd c0 L)
    (hL : keccakState * j + keccakState + fsToken < L) (hr : ReadsAt rd (gen ^ eP) xs)
    (hx : j * (claimCells * G) + claimCells * G ≤ xs.length) :
    LoopFrameM G nb rd (gen ^ c0) (gen ^ eP) (gen ^ j) := by
  obtain ⟨tok, htok⟩ := hz (keccakState * j + fsToken) (by omega)
  obtain ⟨t, ht⟩ := hz (keccakState * j + (keccakState + fsToken)) (by omega)
  refine ⟨tok, ?_, (xs.drop (j * (claimCells * G))).take (claimCells * G),
    by simp only [List.length_take, List.length_drop]; omega, ?_, 0, 0, t, ChainR.free hf _ _ _ _ _, ?_⟩
  · rw [← pow_mul, loadHolds_mul_gen_pow, Nat.mul_comm j]; exact htok
  · rw [← pow_mul, ← pow_add]
    exact readsAt_slice hr _ _ hx
  · rw [← pow_mul, loadHolds_mul_gen_pow, Nat.mul_comm j]; exact ht

/-- **A tail's meaning** on a free reader: the record `g^c0 · g^(KECCAK_STATE j)`'s token defined,
the last `c` claims from `g^eP`. -/
theorem tailM_of {c0 eP j L c f : ℕ} {xs : List E} (hf : rd.free = true) (hc : c < claimGroup)
    (hz : BufDef rd c0 L) (hL : keccakState * j + fsToken < L) (hr : ReadsAt rd (gen ^ eP) xs)
    (hx : claimCells * c ≤ xs.length) (d0 d1 : E) :
    ClaimTailM f rd [gen ^ (c0 + keccakState * j), gen ^ eP, gen ^ c] [d0, d1] := by
  obtain ⟨tok, htok⟩ := hz (keccakState * j + fsToken) hL
  refine ⟨c, hc, gen_pow_eq_ofK c, ?_⟩
  refine ⟨if f = 1 then none else some tok, ?_, xs.take (claimCells * c), by simp; omega, ?_,
    ChainR.free hf _ _ _ _ _⟩
  · unfold TokOk
    split_ifs with h1
    · rfl
    · exact ⟨tok, rfl, by rw [pow_add, loadHolds_mul_gen_pow]; exact htok⟩
  · have := readsAt_slice hr 0 (claimCells * c) (by omega)
    simpa using this

/-! ## The callees -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem loop0_pure : coreProgram.PureIn [fn_idx% «claim_list_chain_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem loop1_pure : coreProgram.PureIn [fn_idx% «claim_list_chain_loop1»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem loop2_pure : coreProgram.PureIn [fn_idx% «claim_list_chain_loop2»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem tail0_pure : coreProgram.PureIn (fn_idx% «claim_list_tail__L0» :: clNames) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem tail1_pure : coreProgram.PureIn (fn_idx% «claim_list_tail__L1» :: clNames) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- A loop's static bound at `g^m` iterations from `g^k`. -/
theorem loopB_of {f : FnId} {SK : FnId → ℕ} {k m : ℕ} (hm : k < m) (hm' : m < 2 ^ 64 - 1)
    (hT : TotalLeOn coreProgram fs f LoopPre (fun a => logG (a.getD 1 0) * iterK fs SK f + fs f))
    (c e : E) : ∀ rd (t : Tree), t.name = f → t.Valid coreProgram rd [gen ^ k, gen ^ m, c, e] [] →
      t.BufsOk coreProgram → t.total fs ≤ m * iterK fs SK f + fs f := by
  intro rd t hname hv hb
  have := hT rd t _ _ hname ⟨k, m, by simp [gen_pow_eq_ofK], by simp [gen_pow_eq_ofK], hm, hm'⟩ hv hb
  simpa [logG_gen_pow hm'] using this

/-- **A claim-list loop from `g^k` to `g^m`** on a free reader holding the claims at `g^eP` and the
zero chain buffer at `g^c0`: its frames `k … m - 1`. -/
theorem loop_rel {f : FnId} {G nb : ℕ}
    (hiff : ∀ rd k n c e, coreProgram.Rel rd f [gen ^ k, n, c, e] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM G nb rd c e (gen ^ j))
    {c0 eP k m L : ℕ} {xs : List E} (hkm : k < m) (hm : m < 2 ^ 64 - 1)
    (hL : keccakState * m + fsToken < L) (hx : m * (claimCells * G) ≤ xs.length) (hf : rd.free = true)
    (hz : BufDef rd c0 L) (hr : ReadsAt rd (gen ^ eP) xs) :
    coreProgram.Rel rd f [gen ^ k, gen ^ m, gen ^ c0, gen ^ eP] [] :=
  (hiff rd k _ _ _).mpr ⟨m, hkm, rfl, fun j h1 h2 h => absurd (gen_pow_inj (by omega) hm h) (by omega),
    fun j _ hj => by
      have h1 : keccakState * j + keccakState ≤ keccakState * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      have h2 : j * (claimCells * G) + claimCells * G ≤ m * (claimCells * G) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      exact loopFrame_of hf hz (by omega) hr (by omega)⟩

/-- **A claim-list loop from `g^k` to `g^m`, placed, within its static bound** (`loop_rel`). -/
theorem loop_completeAt {f : FnId} {G nb : ℕ} (hpure : coreProgram.PureIn [f])
    (hiff : ∀ rd k n c e, coreProgram.Rel rd f [gen ^ k, n, c, e] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM G nb rd c e (gen ^ j))
    {Lin : Layout} {c0 eP k m L : ℕ} {xs : List E} (hkm : k < m) (hm : m < 2 ^ 64 - 1)
    (hL : keccakState * m + fsToken < L) (hx : m * (claimCells * G) ≤ xs.length)
    (hmem : ∀ rd, MemL rd Lin → BufDef rd c0 L ∧ ReadsAt rd (gen ^ eP) xs)
    {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs f LoopPre (fun a => logG (a.getD 1 0) * iterK fs SK f + fs f))
    (κ : ℕ) :
    CompleteAtDTB fs cert κ f Lin [gen ^ k, gen ^ m, gen ^ c0, gen ^ eP] (Returns []) (fun _ => True)
      (m * iterK fs SK f + fs f) :=
  (completeAt_of_rel_pureBatF hpure (List.mem_singleton_self _) (fun rd hf hL' =>
    loop_rel hiff hkm hm hL hx hf (hmem rd hL').1 (hmem rd hL').2) κ (loopB_of hkm hm hT _ _)).toDTB

/-- **`claim_list_tail__L0` placed, within its static bound**: the record `j`'s token in the zero
chain buffer, the last `c` claims from `g^eP`, any digest on a free reader. -/
theorem tail0_completeAt {Lin : Layout} {c0 eP j L c : ℕ} {xs : List E} (hc : c < claimGroup)
    (hL : keccakState * j + fsToken < L) (hx : claimCells * c ≤ xs.length)
    (hmem : ∀ rd, MemL rd Lin → BufDef rd c0 L ∧ ReadsAt rd (gen ^ eP) xs)
    {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «claim_list_tail__L0» (fun _ => B)) (κ : ℕ) (d0 d1 : E) :
    CompleteAtDTB fs cert κ fn_idx% «claim_list_tail__L0» Lin
      [gen ^ (c0 + keccakState * j), gen ^ eP, gen ^ c] (Returns [d0, d1]) (fun _ => True) B :=
  (completeAt_of_rel_pureBatF tail0_pure List.mem_cons_self (fun rd hf hL' =>
    (claim_list_tail0_iff rd _ _).mpr (tailM_of hf hc (hmem rd hL').1 hL (hmem rd hL').2 hx d0 d1)) κ
    fun rd t hn hv hb => hT rd t _ _ hn hv hb).toDTB

/-- **`claim_list_tail__L1` placed, within its static bound**: `tail0_completeAt` for the fresh
hash. -/
theorem tail1_completeAt {Lin : Layout} {c0 eP j L c : ℕ} {xs : List E} (hc : c < claimGroup)
    (hL : keccakState * j + fsToken < L) (hx : claimCells * c ≤ xs.length)
    (hmem : ∀ rd, MemL rd Lin → BufDef rd c0 L ∧ ReadsAt rd (gen ^ eP) xs)
    {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «claim_list_tail__L1» (fun _ => B)) (κ : ℕ) (d0 d1 : E) :
    CompleteAtDTB fs cert κ fn_idx% «claim_list_tail__L1» Lin
      [gen ^ (c0 + keccakState * j), gen ^ eP, gen ^ c] (Returns [d0, d1]) (fun _ => True) B :=
  (completeAt_of_rel_pureBatF tail1_pure List.mem_cons_self (fun rd hf hL' =>
    (claim_list_tail1_iff rd _ _).mpr (tailM_of hf hc (hmem rd hL').1 hL (hmem rd hL').2 hx d0 d1)) κ
    fun rd t hn hv hb => hT rd t _ _ hn hv hb).toDTB

/-- `list_split` within its static bound. -/
theorem list_split_completeAtDTB {κ : ℕ} {a b c : ℕ} (hκ : 20 ≤ κ) (ha : a < bigFramesCap)
    (hb : b < bigGroups) (hc : c < claimGroup) {Bls : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => Bls)) :
    CompleteAtDTB fs cert κ fn_idx% «list_split» [] [gen ^ (claimBig * a + claimGroup * b + c)]
      (Returns [gen ^ a, gen ^ b, gen ^ c]) (fun _ => True) Bls :=
  completeAtDTB_of_relIn list_split_pure (List.mem_singleton_self _)
    (fun rd t rets' hn hv hb => hT rd t _ rets' hn hv hb) fun rd hl _ =>
    Lift.relIn_of_leaf find_list_split list_split_leafOk
      (fun σ es vs _ hw A hA => by
        have hall : (Out.ret es vs).All (Lift.EvLeafOk noLoad) := by
          have := Lift.walk_leafOk (σ := σ) (fn% «list_split»).body list_split_leafOk
          exact (show walk σ (fn% «list_split»).body = .ret es vs from hw) ▸ this
        rw [loads_none hall] at hA
        exact absurd hA List.not_mem_nil)
      (list_split_complete' rd (hl.mono hκ).low _ _ ⟨a, ha, b, hb, c, hc, rfl, rfl⟩)

end
end LeanVM.Guest.B1.Digest
