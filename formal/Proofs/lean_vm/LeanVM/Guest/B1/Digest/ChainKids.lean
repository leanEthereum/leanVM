/-
  LeanVM.Guest.B1.Digest.ChainKids

  `claim_list_chain`'s and `claim_list_digest`'s callees complete, placed, within their static
  bounds, on a memory holding the claims and the honest chain buffer.
-/

module

public import LeanVM.Guest.B1.Digest.ChainLoop
public import LeanVM.Guest.B1.Digest.ClaimTail
public import LeanVM.Guest.B1.Digest.ListHonest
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
import Mathlib.Tactic.Ring

/-!
# `claim_list_chain`'s callees, placed

The honest chain buffer (`chainBuf`) holds in record `q` the sponge state after the claims before frame `q`
(`honestRec`; record `0` the zero state). On it, with the claims at `g^eP`, every frame of a loop is the hash's
(`loopFrame_buf`) and the last claims give the claims' digest (`tail_honest`). Each callee is pure: complete
within its static bound from its relation (`completeAt_of_rel_pureBat`), the loops by
`claim_list_chain_loop{0,1}_iff`, the tail by `claim_list_tail_iff`; `list_split_completeAtDTB` as on the core
route.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (CompleteAtDTB Returns completeAt_of_rel_pureBat completeAtDTB_of_relIn LowDef
  CompleteAtB.toDTB)
open LeanVM.Guest.B1.Main (Layout MemL iterK)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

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

/-! ## The honest chain -/

/-- The claims before record `q` of a chain with `a` big frames: `CLAIM_BIG` a big frame, then `CLAIM_GROUP` a
group. -/
def recClaims (a q : ℕ) : ℕ := claimBig * min q a + claimGroup * (q - min q a)

/-- The whole blocks before record `q`: `bigBlocks` a big frame, `groupBlocks` a group. -/
def recBlocks (nc : ℕ) (a q : ℕ) : ℕ := (bigBlocks nc) * min q a + (groupBlocks nc) * (q - min q a)

theorem recClaims_le {a q : ℕ} (h : q ≤ a) : recClaims a q = claimBig * q := by
  simp [recClaims, Nat.min_eq_left h]

theorem recBlocks_le {a q : ℕ} (h : q ≤ a) : recBlocks nc a q = (bigBlocks nc) * q := by
  simp [recBlocks, Nat.min_eq_left h]

theorem recClaims_add (a q : ℕ) : recClaims a (a + q) = claimBig * a + claimGroup * q := by
  simp [recClaims]

theorem recBlocks_add (a q : ℕ) : recBlocks nc a (a + q) = (bigBlocks nc) * a + (groupBlocks nc) * q := by
  simp [recBlocks]

/-- **Record `q` of the honest chain** over `cells` with `a` big frames: the state after the claims before it. -/
noncomputable def honestRec (nc : ℕ) (cells : List E) (a q : ℕ) : List E :=
  stateCells (absorbChunks (recBlocks nc a q) zeroState (cellsBytes (cells.take (nc * recClaims a q))))

/-- **The honest chain buffer**: its first `R` records. -/
noncomputable def chainBuf (nc : ℕ) (cells : List E) (a R : ℕ) : List E :=
  (List.range (keccakState * R)).map fun i => (honestRec nc cells a (i / keccakState)).getD (i % keccakState) 0

theorem length_chainBuf (cells : List E) (a R : ℕ) : (chainBuf nc cells a R).length = keccakState * R := by
  simp [chainBuf]

/-- The honest chain's first record is the zero state. -/
theorem honestRec_zero (cells : List E) (a : ℕ) : honestRec nc cells a 0 = zeroRec := by
  rw [honestRec, show recBlocks nc a 0 = 0 by simp [recBlocks], absorbChunks]
  exact (InitR.eq_stateCells (by simp) InitR.zeroRec).symm

/-- **Record `q` of the honest chain buffer at `g^c0`.** -/
theorem chainBuf_rec {c0 a R q : ℕ} {cells : List E} (h : ReadsAt rd (gen ^ c0) (chainBuf nc cells a R)) (hq : q < R) :
    RecAt rd (gen ^ (c0 + keccakState * q)) (honestRec nc cells a q) := by
  refine ⟨length_stateCells _, fun k hk => ?_⟩
  have hk' : k < keccakState := by rw [honestRec, length_stateCells] at hk; exact hk
  have hi : keccakState * q + k < (chainBuf nc cells a R).length := by
    rw [length_chainBuf]
    have : keccakState * (q + 1) ≤ keccakState * R := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_succ] at this; omega
  have := h (keccakState * q + k) hi
  have e1 : (keccakState * q + k) / keccakState = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk', Nat.zero_add]
  have e2 : (keccakState * q + k) % keccakState = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk']
  simp only [chainBuf, List.getElem_map, List.getElem_range, e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some] at this
  rw [pow_add, loadHolds_mul_gen_pow]
  exact this

/-- The blocks before frame `j` of a loop of `G`-claim frames from `S0` claims. -/
theorem frameBlocks_eq {G nb S0 B0 : ℕ} (hB : 16 * (nc * G) = rate * nb) (hSB : 16 * (nc * S0) = rate * B0)
    (j : ℕ) : 16 * (nc * (S0 + G * j)) = rate * (B0 + nb * j) := by
  rw [Nat.mul_add nc, Nat.mul_add 16, hSB, ← Nat.mul_assoc nc G j, ← Nat.mul_assoc 16, hB,
    Nat.mul_add rate, Nat.mul_assoc]

/-- **Frame `j` of a claim-list loop on the honest memory**: `G` claims in `nb` blocks a frame, the records of
`g^c` from `j` holding the states after `S0 + G j` claims (`B0 + nb j` blocks) of the cells at `g^eP`, the loop's
claims at `g^e`, `CLAIM_CELLS · (S0 + G j)` cells past `g^eP`. -/
theorem loopFrame_buf {G nb c e eP S0 B0 j : ℕ} {cells : List E} (hB : 16 * (nc * G) = rate * nb)
    (hnb : 0 < nb) (hSB : 16 * (nc * S0) = rate * B0)
    (hin : RecState rd (gen ^ (c + keccakState * j))
      (absorbChunks (B0 + nb * j) zeroState (cellsBytes (cells.take (nc * (S0 + G * j))))))
    (hout : RecState rd (gen ^ (c + keccakState * (j + 1)))
      (absorbChunks (B0 + nb * (j + 1)) zeroState (cellsBytes (cells.take (nc * (S0 + G * (j + 1)))))))
    (hx : nc * (S0 + G * (j + 1)) ≤ cells.length)
    (heq : e + nc * G * j = eP + nc * (S0 + G * j)) (hr : ReadsAt rd (gen ^ eP) cells)
    (hc : ∀ x ∈ cells, x.limb 2 = 0) :
    LoopFrameM nc G nb rd (gen ^ c) (gen ^ e) (gen ^ j) := by
  have hx' : nc * (S0 + G * j) + nc * G ≤ cells.length := by
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_add] at hx; rw [Nat.mul_add]; omega
  have e := frameBlocks_eq hB hSB j
  refine loopFrame_honest hB hnb (n := B0 + nb * j) (pre := cellsBytes (cells.take (nc * (S0 + G * j))))
    (cells := (cells.drop (nc * (S0 + G * j))).take (nc * G)) ?_ ?_ ?_ ?_
    (fun x hx => hc x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) ?_
  · rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega), e]
  · rw [← pow_mul, ← pow_add, Nat.mul_comm j]; exact hin
  · simp only [List.length_take, List.length_drop]; omega
  · rw [← pow_mul, ← pow_add, Nat.mul_comm j, heq]
    exact readsAt_slice hr _ _ hx'
  · rw [← pow_mul, ← pow_add, ← pow_add, ← cellsBytes_append, ← List.take_add, Nat.add_assoc,
      show j * keccakState + keccakState = keccakState * (j + 1) by ring,
      show B0 + nb * j + nb = B0 + nb * (j + 1) by ring,
      show nc * (S0 + G * j) + nc * G = nc * (S0 + G * (j + 1)) by ring]
    exact hout

/-- The `k` cells from `s`, by index, are a slice. -/
theorem map_getD_slice {cells : List E} {s k : ℕ} (h : s + k ≤ cells.length) :
    (List.range k).map (fun i => cells.getD (s + i) 0) = (cells.drop s).take k := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s + i < cells.length by omega)]

/-- **A frame's hash on the honest memory**: from the state after the first `S` claims of `cells` (`B` blocks), the
frame's cells, by index, chain in `nb` blocks to the state after `S + G`, which the record at `p` holds. -/
theorem frame_honest {G nb S B : ℕ} {cells : List E} (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb)
    (hSB : 16 * (nc * S) = rate * B) {p : E}
    (hout : RecState rd p (absorbChunks (B + nb) zeroState (cellsBytes (cells.take (nc * (S + G))))))
    (hx : nc * (S + G) ≤ cells.length) (hcs : ∀ x ∈ cells, x.limb 2 = 0) :
    ∃ out, ChainR (stateCells (absorbChunks B zeroState (cellsBytes (cells.take (nc * S)))))
      ((List.range (nc * G)).map fun i => cells.getD (nc * S + i) 0) nb false out ∧
      RecAt rd p out := by
  have hx' : nc * S + nc * G ≤ cells.length := by rw [Nat.mul_add] at hx; exact hx
  rw [map_getD_slice hx']
  have hl : 16 * ((cells.drop (nc * S)).take (nc * G)).length = rate * nb := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; exact hB
  have hp : (cellsBytes (cells.take (nc * S))).length = rate * B := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega), hSB]
  have hc := ChainR.honest_state hp (InitR.stateCells _)
    (fun x hx => hcs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hl hnb
  rw [← cellsBytes_append, ← List.take_add, ← Nat.mul_add] at hc
  exact ⟨_, hc, hout⟩

/-- **The last claims on the honest memory**: the record at `g^c` holds the state after the first `S` claims
(`B` blocks), the `k` claims after them at `g^e`, the rest of the cells at `g^eP`; the digest is the cells'. -/
theorem tail_honest {c e eP S B k : ℕ} {cells : List E} (hk : k < claimGroup)
    (hSB : 16 * (nc * S) = rate * B)
    (hin : RecState rd (gen ^ c) (absorbChunks B zeroState (cellsBytes (cells.take (nc * S)))))
    (hl : cells.length = nc * (S + k)) (he : e = eP + nc * S) (hr : ReadsAt rd (gen ^ eP) cells)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) :
    ClaimTailM nc rd [gen ^ c, gen ^ e, gen ^ k] (digestCells (keccak256 (cellsBytes cells))) := by
  refine ⟨k, hk, gen_pow_eq_ofK k, ?_⟩
  show ClaimLastM nc k rd _ [(digestHalves _).1, (digestHalves _).2]
  have hle : nc * S ≤ cells.length := by rw [hl]; exact Nat.mul_le_mul_left _ (by omega)
  refine claimLast_honest (n := B) (pre := cellsBytes (cells.take (nc * S)))
    (cells := cells.drop (nc * S)) ?_ hin (InitR.stateCells _) ?_ ?_
    (fun x hx => hcs x (List.mem_of_mem_drop hx)) ?_
  · rw [length_cellsBytes, List.length_take, Nat.min_eq_left hle, hSB]
  · rw [List.length_drop, hl, Nat.mul_add]; omega
  · rw [he]
    have := readsAt_slice hr (nc * S) (cells.length - nc * S) (by omega)
    rwa [List.take_of_length_le (by simp)] at this
  · rw [← cellsBytes_append, List.take_append_drop]; rfl

/-! ## The callees -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem loop0_pure (hW : W ∈ listFnsAll) : coreProgram.PureIn [W.chainLoop0] :=
  forall_listFnsAll (p := fun W => coreProgram.PureIn [W.chainLoop0])
    (Tables.pureIn_of_pureInB (by decide +kernel)) (Tables.pureIn_of_pureInB (by decide +kernel)) W hW

theorem loop1_pure (hW : W ∈ listFnsAll) : coreProgram.PureIn [W.chainLoop1] :=
  forall_listFnsAll (p := fun W => coreProgram.PureIn [W.chainLoop1])
    (Tables.pureIn_of_pureInB (by decide +kernel)) (Tables.pureIn_of_pureInB (by decide +kernel)) W hW

theorem tail_pure (hW : W ∈ listFnsAll) : coreProgram.PureIn (W.tail :: W.last) :=
  forall_listFnsAll (p := fun W => coreProgram.PureIn (W.tail :: W.last))
    (Tables.pureIn_of_pureInB (by decide +kernel)) (Tables.pureIn_of_pureInB (by decide +kernel)) W hW

/-- A loop's static bound at `g^m` iterations from `g^k`. -/
theorem loopB_of {f : FnId} {SK : FnId → ℕ} {k m : ℕ} (hm : k < m) (hm' : m < 2 ^ 64 - 1)
    (hT : TotalLeOn coreProgram fs f LoopPre (fun a => logG (a.getD 1 0) * iterK fs SK f + fs f))
    (c e : E) : ∀ rd (t : Tree), t.name = f → t.Valid coreProgram rd [gen ^ k, gen ^ m, c, e] [] →
      t.BufsOk coreProgram → t.total fs ≤ m * iterK fs SK f + fs f := by
  intro rd t hname hv hb
  have := hT rd t _ _ hname ⟨k, m, by simp [gen_pow_eq_ofK], by simp [gen_pow_eq_ofK], hm, hm'⟩ hv hb
  simpa [logG_gen_pow hm'] using this

/-- The honest records of a loop's frames `k … m` at `g^c`: record `j` holds the state after the first
`S0 + G j` claims of `cells`, `B0 + nb j` blocks. -/
def LoopRecs (nc : ℕ) (rd : Reader) (G nb c S0 B0 k m : ℕ) (cells : List E) : Prop :=
  ∀ j, k ≤ j → j ≤ m → RecState rd (gen ^ (c + keccakState * j))
    (absorbChunks (B0 + nb * j) zeroState (cellsBytes (cells.take (nc * (S0 + G * j)))))

/-- **A claim-list loop from `g^k` to `g^m` on the honest memory**: the cells at `g^eP`, the loop's claims from
`CLAIM_CELLS · S0` cells past them, its records the honest ones (`LoopRecs`). -/
theorem loop_rel {f : FnId} {G nb : ℕ}
    (hiff : ∀ rd k n e c, coreProgram.Rel rd f [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM nc G nb rd c e (gen ^ j))
    (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb) {c eP S0 B0 k m : ℕ} {cells : List E}
    (hSB : 16 * (nc * S0) = rate * B0) (hkm : k < m) (hm : m < 2 ^ 64 - 1)
    (hrec : LoopRecs nc rd G nb c S0 B0 k m cells) (hx : nc * (S0 + G * m) ≤ cells.length)
    (hr : ReadsAt rd (gen ^ eP) cells) (hcs : ∀ x ∈ cells, x.limb 2 = 0) :
    coreProgram.Rel rd f [gen ^ k, gen ^ m, gen ^ (eP + nc * S0), gen ^ c] [] :=
  (hiff rd k _ _ _).mpr ⟨m, hkm, rfl, fun j h1 h2 h => absurd (gen_pow_inj (by omega) hm h) (by omega),
    fun j hkj hj => loopFrame_buf hB hnb hSB (hrec j hkj (by omega)) (hrec (j + 1) (by omega) hj)
      (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)) hx) (by ring) hr hcs⟩

/-- **A claim-list loop from `g^k` to `g^m`, placed, within its static bound** (`loop_rel`). -/
theorem loop_completeAt {f : FnId} {G nb : ℕ} (hpure : coreProgram.PureIn [f])
    (hiff : ∀ rd k n e c, coreProgram.Rel rd f [gen ^ k, n, e, c] [] ↔
      ∃ m, k < m ∧ n = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < m → LoopFrameM nc G nb rd c e (gen ^ j))
    (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb) {Lin : Layout} {c eP S0 B0 k m : ℕ}
    {cells : List E} (hSB : 16 * (nc * S0) = rate * B0) (hkm : k < m) (hm : m < 2 ^ 64 - 1)
    (hx : nc * (S0 + G * m) ≤ cells.length) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → LoopRecs nc rd G nb c S0 B0 k m cells ∧ ReadsAt rd (gen ^ eP) cells)
    {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs f LoopPre (fun a => logG (a.getD 1 0) * iterK fs SK f + fs f))
    (κ : ℕ) :
    CompleteAtDTB fs cert κ f Lin [gen ^ k, gen ^ m, gen ^ (eP + nc * S0), gen ^ c] (Returns [])
      (fun _ => True) (m * iterK fs SK f + fs f) :=
  (completeAt_of_rel_pureBat hpure (List.mem_singleton_self _) (fun rd hL' =>
    loop_rel hiff hB hnb hSB hkm hm (hmem rd hL').1 hx (hmem rd hL').2 hcs) κ (loopB_of hkm hm hT _ _)).toDTB

/-- **`claim_list_tail` placed, within its static bound**: the record at `g^c` holding the state after the first
`S` claims, the last `k` claims after them; the digest is the cells'. -/
theorem tail_completeAt (hW : W ∈ listFnsAll) {Lin : Layout} {c eP S B k : ℕ} {cells : List E} (hk : k < claimGroup)
    (hSB : 16 * (W.cells * S) = rate * B) (hl : cells.length = W.cells * (S + k))
    (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → RecState rd (gen ^ c)
      (absorbChunks B zeroState (cellsBytes (cells.take (W.cells * S)))) ∧ ReadsAt rd (gen ^ eP) cells)
    {Bt : ℕ} (hT : TotalLe coreProgram fs W.tail (fun _ => Bt)) (κ : ℕ) :
    CompleteAtDTB fs cert κ W.tail Lin [gen ^ c, gen ^ (eP + W.cells * S), gen ^ k]
      (Returns (digestCells (keccak256 (cellsBytes cells)))) (fun _ => True) Bt :=
  (completeAt_of_rel_pureBat (tail_pure hW) List.mem_cons_self (fun rd hL' =>
    (claim_list_tail_iff hW rd _ _).mpr (tail_honest hk hSB (hmem rd hL').1 hl rfl (hmem rd hL').2 hcs)) κ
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
      (list_split_complete' rd (hl.mono hκ) _ _ ⟨a, ha, b, hb, c, hc, rfl, rfl⟩)

end
end LeanVM.Guest.B1.Digest
