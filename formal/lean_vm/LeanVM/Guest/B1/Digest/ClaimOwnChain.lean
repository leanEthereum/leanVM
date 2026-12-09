/-
  LeanVM.Guest.B1.Digest.ClaimOwnChain

  `claim_list_chain`'s tree: its token accesses, record by record, and its spec decoration from the sponge states
  its records hold.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnLast
public import LeanVM.Guest.B1.Common.KSpecNone
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.«claim_list_tail__L»

/-!
# The chain's records

A list of `n` claims `cells` with `a` big frames and `b` groups: record `r` of the chain buffer at `g^c0` holds the
token of the sponge after the first `r` frames, `clSt cells (clCnt a r)`. `claim_list_chain` stores record `1`'s
(its first frame), each loop iteration reads record `r`'s and stores record `r + 1`'s, the last claims read record
`a + b`'s: `recAccs c0 (a + b)`.

* `clSt_step`: a frame steps the sponge by its claims.
* `tail_own`: `claim_list_tail__L{f}` reads what its last claims read.
* `chain_own`: on a valid tree of honest shape whose chain buffer is at `g^c0`, the accesses are `recAccs`, and every
  heap giving each record its state decorates it.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The sponge, frame by frame -/

/-- The claims the first `r` frames hash, `a` of them big. -/
def clCnt (a r : ℕ) : ℕ := if r ≤ a then claimBig * r else claimBig * a + claimGroup * (r - a)

/-- The sponge after the first `m` claims of `cells`. -/
noncomputable def clSt (cells : List E) (m : ℕ) : KeccakState :=
  absorbChunks ((cellsBytes (cells.take (claimCells * m))).length / rate) zeroState
    (cellsBytes (cells.take (claimCells * m)))

/-- **A frame steps the sponge by its claims.** -/
theorem clSt_step {cells : List E} {m G nb : ℕ} (hm : 16 * (claimCells * m) % rate = 0)
    (hnb : 16 * (claimCells * G) = rate * nb) (hl : claimCells * (m + G) ≤ cells.length) :
    clSt cells (m + G) = absorbChunks nb (clSt cells m)
      (cellsBytes ((cells.drop (claimCells * m)).take (claimCells * G))) := by
  have hl1 : claimCells * m ≤ cells.length := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hl
  have e1 : cells.take (claimCells * (m + G)) =
      cells.take (claimCells * m) ++ (cells.drop (claimCells * m)).take (claimCells * G) := by
    rw [Nat.mul_add, List.take_add]
  have hb : (cellsBytes (cells.take (claimCells * m))).length = rate * (16 * (claimCells * m) / rate) := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left hl1]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
  have hc : (cellsBytes ((cells.drop (claimCells * m)).take (claimCells * G))).length = 16 * (claimCells * G) := by
    rw [length_cellsBytes, List.length_take, List.length_drop]
    have := Nat.mul_add claimCells m G
    congr 1; omega
  have hlen : (cellsBytes (cells.take (claimCells * m)) ++
      cellsBytes ((cells.drop (claimCells * m)).take (claimCells * G))).length / rate =
      16 * (claimCells * m) / rate + nb := by
    rw [List.length_append, hb, hc, hnb, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]
  have hlen1 : (cellsBytes (cells.take (claimCells * m))).length / rate = 16 * (claimCells * m) / rate := by
    rw [hb, Nat.mul_div_cancel_left _ (by decide)]
  unfold clSt
  rw [e1, cellsBytes_append, hlen, absorbChunks_append _ _ _ _ _ hb, hlen1]

/-! ## The records' accesses -/

/-- **A chain's record accesses** over `F` frames: record `1` stored, each record `1 ≤ r < F` read then record
`r + 1` stored, record `F` read. -/
def recAccs (c0 F : ℕ) : List TokAcc :=
  if F = 0 then [] else
    (true, recTok c0 1) :: ((List.range' 1 (F - 1)).flatMap fun i => [(false, recTok c0 i), (true, recTok c0 (i + 1))]) ++
      [(false, recTok c0 F)]

/-! ## The tails -/

theorem tails_not_keccak : fn_idx% «claim_list_tail__L0» ∉ keccakFns ∧ fn_idx% «claim_list_tail__L1» ∉ keccakFns ∧
    fn_idx% «list_split» ∉ keccakFns := by
  decide +kernel

/-- **A valid `claim_list_tail__L{f}` on `[st, g^e, g^r]`**: its accesses and decoration are its last claims'. -/
theorem tail_own {tk : FnId → V → Bool} (hK : ClKinds tk) {f r : ℕ} (hf : f < 2) (hr : r < claimGroup) {tf : FnId}
    {fn : Fn} (hfd : coreProgram.find? tf = some fn) (hpar : fn.params = tlPar) (hbody : fn.body = tlBody f)
    (htf : ∀ v, tk tf v = false) (hkf : tf ∉ keccakFns) {rdm : Reader} {t : Tree} {st : E} {e : ℕ} {xs : List E}
    {pre : List UInt8} (hpre : pre.length % rate = 0) (hfr : f = 1 → pre = []) (hn : t.name = tf)
    (hv : t.Valid coreProgram rdm [st, gen ^ e, gen ^ r] (digestCells (keccak256 (pre ++ cellsBytes xs))))
    (hrd : ReadsAt rdm (gen ^ e) xs) (hl : xs.length = claimCells * r) :
    t.accs coreProgram tk = (if f = 1 then [] else [(false, st.limb 0 * addressOfIndex fsToken)]) ∧
      ∀ H : K → KeccakState, (f = 0 → H (st.limb 0 * addressOfIndex fsToken) =
        absorbChunks (pre.length / rate) zeroState pre) → ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs := by
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = tf := hn
    have hv0 := hv
    obtain ⟨fn', hf', hp, es, vs, hw, hret, hes, hk⟩ := hv
    rw [hfd] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨h0, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (valf% «claim_list_tail» "rest")) ((clNames.drop (claimGroup * f)).take claimGroup)
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")]
      [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")] (i := r)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames] <;> omega)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames])
      (by rw [h2, gen_pow_eq_ofK])
    rw [hbody, tlBody, hw2] at hw
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
    have c0 : σ (.n (valf% «claim_list_tail» "s1#0")) = σ (.n (valf% «claim_list_tail» "s0#0")) :=
      hes (.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0")))) (by simp [slEvs])
    have c1 : σ (.n (valf% «claim_list_tail» "s1#0[1]")) = σ (.n (valf% «claim_list_tail» "s0#0[1]")) :=
      hes (.atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]"))))
        (by simp [slEvs])
    simp only [List.map_cons, List.map_nil] at hret
    obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
      match ks, hk with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hnk, hvk, -⟩ := hk
    simp only [ite_true] at hvk
    have hvk' : k.Valid coreProgram rdm
        [σ (.n (valf% «claim_list_tail» "state")), σ (.n (valf% «claim_list_tail» "blk"))]
        [σ (.n (valf% «claim_list_tail» "s0#0")), σ (.n (valf% «claim_list_tail» "s0#0[1]"))] := hvk
    rw [h0, h1, ← c0, ← c1, hret] at hvk'
    obtain ⟨hka, hkk⟩ := last_own hK hr hf hpre hfr (by rw [hnk, tl_names f hf r hr, clNames_idx r hr f hf]) hvk' hrd hl
    refine ⟨?_, fun H hH => ?_⟩
    · rw [accs_noTok hv0 htf, Tree.accsKids, Tree.accsKids, hka]
      simp
    · obtain ⟨dk, hdk⟩ := hkk H hH
      exact kspec_noTok hv0 htf (KNode.of_free hkf) fun k' hk' => by
        rw [List.mem_singleton] at hk'
        exact hk' ▸ ⟨dk, hdk⟩

end

end LeanVM.Guest.B1.Digest
