/-
  LeanVM.Guest.B1.Digest.MonoHonest

  `child_claim_list_mono`'s meaning on a child's claim list held by the caller's memory and the honest chain
  buffer: its loops, its last claims.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLoopPlaced
public import LeanVM.Guest.B1.Digest.MonoBodyRef
public import LeanVM.Guest.B1.Digest.ListShapes
import LeanVM.Guest.B1.Digest.ClaimChainPlaced
import LeanVM.Guest.B1.Digest.ChainKids
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The gap walk on the honest memory

A list of `n = CLAIM_BIG a + CLAIM_GROUP b + c` claims has `a + b + 1` frames, `startOf n q` claims before frame
`q`. The honest chain buffer `monoBuf W.cells` holds in record `q` the state after them, then the slot and entry after them
(`monoBuf_recs`). `MonoHon W.cells`: a memory defined below `2^23` holding the list (`ChildMem W.cells`) and those records. On it
the loops (`MonoHon.loop0`, `loop1`) and the last claims (`MonoHon.lastM`) are the walk's, so
`child_claim_list_mono`'s meaning holds with the list's digest (`MonoHon.bodyAt`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-! ## Frames and the buffer -/

/-- The claims before frame `q` of a list of `n`: `CLAIM_BIG` a big frame, then `CLAIM_GROUP` a group. -/
abbrev startOf (n q : ℕ) : ℕ := recClaims (bigsOf n) q

theorem split_eq (n : ℕ) : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
  simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega

theorem startOf_last (n : ℕ) : startOf n (bigsOf n + groupsOf n) = n - n % claimGroup := by
  rw [startOf, recClaims_add]; have := split_eq n; omega

/-- Word `i` of the honest chain buffer: in record `i / MONO_REC`, the state after its frame's claims, then the
slot and entry after them. -/
noncomputable def recWord (nc : ℕ) (n : ℕ) (o : ℕ → ℕ) (rg eP : ℕ) (cells : List E) (i : ℕ) : E :=
  if i % monoRec = keccakState then gen ^ (rg + mStart o (startOf n (i / monoRec)))
  else if i % monoRec = keccakState + 1 then gen ^ (eP + nc * mStart o (startOf n (i / monoRec)))
  else (honestRec nc cells (bigsOf n) (i / monoRec)).getD (i % monoRec) 0

/-- **The honest chain buffer**, a record a frame. -/
noncomputable def monoBuf (nc : ℕ) (n : ℕ) (o : ℕ → ℕ) (rg eP : ℕ) (cells : List E) : List E :=
  (List.range (monoRec * frames n)).map (recWord nc n o rg eP cells)

theorem monoBuf_length (n : ℕ) (o : ℕ → ℕ) (rg eP : ℕ) (cells : List E) :
    (monoBuf nc n o rg eP cells).length = monoRec * frames n := by
  simp [monoBuf]

/-- **The honest chain buffer's records.** -/
theorem monoBuf_recs {rd : Reader} {c0 n rg eP : ℕ} {o : ℕ → ℕ} {cells : List E}
    (h : ReadsAt rd (gen ^ c0) (monoBuf nc n o rg eP cells)) :
    MonoRecs nc rd c0 rg eP o cells (startOf n) (recBlocks nc (bigsOf n)) (frames n - 1) := by
  intro q hq
  have hF : 1 ≤ frames n := by simp [frames]
  have hw : ∀ r < monoRec, ∃ hi : monoRec * q + r < (monoBuf nc n o rg eP cells).length,
      (monoBuf nc n o rg eP cells)[monoRec * q + r] = recWord nc n o rg eP cells (monoRec * q + r) := fun r hr =>
    ⟨by rw [monoBuf_length]; simp only [monoRec] at hr ⊢; omega, by simp [monoBuf]⟩
  have hl : ∀ r < monoRec, LoadHolds rd (gen ^ (c0 + monoRec * q)) r (recWord nc n o rg eP cells (monoRec * q + r)) :=
    fun r hr => by
      obtain ⟨hi, he⟩ := hw r hr
      have := h _ hi
      rw [he] at this
      exact (loadHolds_gpow (by ring)).mp this
  have hrw : ∀ r < monoRec, (monoRec * q + r) / monoRec = q ∧ (monoRec * q + r) % monoRec = r := fun r hr => by
    simp only [monoRec] at hr ⊢; omega
  refine ⟨?_, ?_, length_stateCells _, fun k hk => ?_⟩
  · have := hl keccakState (by decide)
    simp only [recWord, (hrw _ (by decide : keccakState < monoRec)).1,
      (hrw _ (by decide : keccakState < monoRec)).2, ↓reduceIte] at this
    exact this
  · have := hl (keccakState + 1) (by decide)
    simp only [recWord, (hrw _ (by decide : keccakState + 1 < monoRec)).1,
      (hrw _ (by decide : keccakState + 1 < monoRec)).2, show keccakState + 1 ≠ keccakState by decide,
      ↓reduceIte] at this
    exact this
  · have hk' : k < keccakState := by rw [length_stateCells] at hk; exact hk
    have := hl k (by simp only [keccakState, monoRec] at hk' ⊢; omega)
    have hk1 : k ≠ keccakState := by omega
    have hk2 : k ≠ keccakState + 1 := by omega
    simp only [recWord, (hrw _ (by simp only [keccakState, monoRec] at hk' ⊢; omega : k < monoRec)).1,
      (hrw _ (by simp only [keccakState, monoRec] at hk' ⊢; omega : k < monoRec)).2, hk1, hk2, ↓reduceIte,
      honestRec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
    exact this

/-- **Records from `a` on**: the chain from record `a`. -/
theorem MonoRecs.shift {rd : Reader} {c rg eP R : ℕ} {o S B : ℕ → ℕ} {cells : List E}
    (h : MonoRecs nc rd c rg eP o cells S B R) {a : ℕ} (ha : a ≤ R) :
    MonoRecs nc rd (c + monoRec * a) rg eP o cells (fun j => S (a + j)) (fun j => B (a + j)) (R - a) := by
  intro q hq
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact h (a + q) (by omega)

/-! ## The honest memory -/

/-- **The honest memory of a gap walk** on `n` claims: defined below `2^23`, the list held (`ChildMem`) at slots
increasing up to `L`, the chain at `g^c0` holding its records. -/
structure MonoHon (nc : ℕ) (rd : Reader) (rg eP L n c0 : ℕ) (o : ℕ → ℕ) (cells : List E) (base : E) : Prop where
  low : LowDef 23 rd
  mem : ChildMem nc rd rg eP L n o cells (fun _ => base)
  recs : MonoRecs nc rd c0 rg eP o cells (startOf n) (recBlocks nc (bigsOf n)) (frames n - 1)
  lt : n < 2 ^ 23
  Llt : L < 2 ^ 23
  len : cells.length = nc * n
  inc : ∀ i < n, mStart o i ≤ o i
  fin : mStart o n ≤ L
  top : ∀ x ∈ cells, x.limb 2 = 0

namespace MonoHon

variable {rd : Reader} {rg eP L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}

theorem frames_eq (n : ℕ) : frames n - 1 = bigsOf n + groupsOf n := by simp [frames]

/-- A frame loop's frames on the honest memory, as the loop's relation wants them. -/
theorem loop_frames {G nb : ℕ} {cG cE : E} (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb)
    (hcG : cG = gen ^ G) (hcE : cE = gen ^ (nc * G))
    (h : MonoHon nc rd rg eP L n c0 o cells base) {c R s0 b0 : ℕ} (hSB : 16 * (nc * s0) = rate * b0)
    (hrec : MonoRecs nc rd c rg eP o cells (fun j => s0 + G * j) (fun j => b0 + nb * j) R) (hn : s0 + G * R ≤ n) :
    ∀ j, j < R → MonoFrameM nc G nb cG cE rd (gen ^ c) base (gen ^ j) := fun j hj => by
  have : G * (j + 1) ≤ G * R := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  exact (monoFrameAt_honest (S := fun j => s0 + G * j) (B := fun j => b0 + nb * j) hB hnb hcG hcE h.low le_rfl h.Llt
    h.mem hrec hj (by simp only [Nat.mul_succ]; omega) (by simp only [Nat.mul_succ]; omega) (frameBlocks_eq hB hSB j)
    h.inc (by omega) (by rw [h.len]; exact Nat.mul_le_mul_left _ (by omega)) h.top).frameM

/-- The records of the big frames. -/
theorem recs0 (h : MonoRecs nc rd c0 rg eP o cells (startOf n) (recBlocks nc (bigsOf n)) (frames n - 1)) :
    MonoRecs nc rd c0 rg eP o cells (fun j => 0 + claimBig * j) (fun j => 0 + (bigBlocks nc) * j) (bigsOf n) := by
  intro q hq
  have := h q (by rw [frames_eq]; omega)
  rwa [startOf, recClaims_le hq, recBlocks_le hq, ← Nat.zero_add (claimBig * q), ← Nat.zero_add ((bigBlocks nc) * q)] at this

/-- The records of the groups, on the chain from record `a`. -/
theorem recs1 (h : MonoRecs nc rd c0 rg eP o cells (startOf n) (recBlocks nc (bigsOf n)) (frames n - 1)) :
    MonoRecs nc rd (c0 + monoRec * bigsOf n) rg eP o cells (fun j => claimBig * bigsOf n + claimGroup * j)
      (fun j => (bigBlocks nc) * bigsOf n + (groupBlocks nc) * j) (groupsOf n) := by
  have := h.shift (a := bigsOf n) (by rw [frames_eq]; omega)
  rw [frames_eq, Nat.add_sub_cancel_left] at this
  intro q hq
  have h' := this q hq
  simp only [startOf, recClaims_add, recBlocks_add] at h'
  exact h'

theorem lt64 (h : MonoHon nc rd rg eP L n c0 o cells base) :
    bigsOf n < 2 ^ 23 ∧ groupsOf n < 2 ^ 23 ∧ n % claimGroup < claimGroup := by
  have := h.lt
  simp only [bigsOf, groupsOf, claimGroup]; omega

/-- **`child_claim_list_mono_loop0` on the honest memory**: the big frames. -/
theorem loop0 (hW : W ∈ listFnsAll) (h : MonoHon W.cells rd rg eP L n c0 o cells base) (ha : 0 < bigsOf n) :
    coreProgram.Rel rd W.monoLoop0 [gen ^ 0, gen ^ bigsOf n, gen ^ c0, base] [] := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine (child_claim_list_mono_loop0_iff hW rd 0 _ _ _).mpr ⟨bigsOf n, ha, rfl, fun j _ hj e => ?_,
    fun j _ hj => loop_frames (rate_bigBlocks _) (bigBlocks_pos (ListFns.cells_pos W hW)) cBig_eq (eBig_eq hW) h
      (by simp) (recs0 h.recs) ?_ j hj⟩
  · exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
  · have := split_eq n; omega

/-- **`child_claim_list_mono_loop1` on the honest memory**: the groups after the big frames. -/
theorem loop1 (hW : W ∈ listFnsAll) (h : MonoHon W.cells rd rg eP L n c0 o cells base) (hb : 0 < groupsOf n) :
    coreProgram.Rel rd W.monoLoop1
      [gen ^ 0, gen ^ groupsOf n, gen ^ (c0 + monoRec * bigsOf n), base] [] := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine (child_claim_list_mono_loop1_iff hW rd 0 _ _ _).mpr ⟨groupsOf n, hb, rfl, fun j _ hj e => ?_,
    fun j _ hj => loop_frames (rate_groupBlocks _) (groupBlocks_pos (ListFns.cells_pos W hW)) cGroup_eq (eGroup_eq hW) h
      (by rw [bigBlocks_eq]; simp only [claimBig, rate]; ring) (recs1 h.recs) ?_ j hj⟩
  · exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
  · have := split_eq n; omega

/-- The last record `a + b`. -/
theorem lastRec (h : MonoHon nc rd rg eP L n c0 o cells base) :
    MonoRecs nc rd (c0 + monoRec * (bigsOf n + groupsOf n)) rg eP o cells
      (fun _ => startOf n (bigsOf n + groupsOf n)) (fun _ => recBlocks nc (bigsOf n) (bigsOf n + groupsOf n)) 0 := by
  have := h.recs.shift (a := bigsOf n + groupsOf n) (by rw [frames_eq])
  intro q hq
  obtain rfl : q = 0 := by omega
  have h' := this 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.mul_zero] at h' ⊢
  exact h'

/-- **The last claims on the honest memory, from the last record**, the digest the list's. -/
theorem lastAt (h : MonoHon nc rd rg eP L n c0 o cells base) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    MonoLastAt nc (n % claimGroup) rd (gapsW o (startOf n (bigsOf n + groupsOf n)) (n % claimGroup))
      [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)), gen ^ rg, base, gen ^ L] [d0, d1] := by
  obtain ⟨-, -, hc⟩ := h.lt64
  obtain ⟨h1, h2, h3⟩ := h.lastRec 0 le_rfl
  simp only [Nat.mul_zero, Nat.add_zero] at h1 h2 h3
  have hs := startOf_last n
  have hm : n % claimGroup ≤ n := Nat.mod_le _ _
  refine monoLastAt_honest h.low le_rfl h.Llt h.mem (fun i hi => h.inc _ (by omega)) (by omega) h.len
    (by rw [hs, show n - n % claimGroup + n % claimGroup = n by omega]; exact h.fin)
    (by simp only [claimGroup] at hc ⊢; omega) h.top ?_ h3 h1 h2 hd
  rw [startOf, recClaims_add, recBlocks_add]
  exact rate_frames _ _ _

theorem monoLastM_of_at {k : ℕ} {gaps args rets : List E} (h : MonoLastAt nc k rd gaps args rets) :
    MonoLastM nc k rd args rets := by
  match args, rets, h with
  | [_, _, _, _], [_, _], ⟨init, ht, cov0, ent0, h1, h2, hm⟩ =>
    refine ⟨init, ht, cov0, ent0, h1, h2, ?_⟩
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hm ⊢; exact hm
    · rw [ite_eq_right hk] at hm ⊢; exact ⟨gaps, hm⟩

/-- **The last claims' relation on the honest memory.** -/
theorem lastM (hW : W ∈ listFnsAll) (h : MonoHon W.cells rd rg eP L n c0 o cells base) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    coreProgram.Rel rd (W.monoLast.getD (n % claimGroup) 0)
      [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)), gen ^ rg, base, gen ^ L] [d0, d1] := by
  obtain ⟨-, -, hc⟩ := h.lt64
  exact (ml_iff hW rd _ hc _ _).mpr (monoLastM_of_at (h.lastAt hd))

/-- **`child_claim_list_mono`'s meaning on the honest memory**, the digest the list's. -/
theorem bodyAt (hW : W ∈ listFnsAll) (h : MonoHon W.cells rd rg eP L n c0 o cells base) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    MonoBodyAt W (coreProgram.Rel rd) rd (gen ^ c0)
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
  obtain ⟨h1, h2, hc⟩ := h.lt64
  obtain ⟨r1, r2, r3⟩ := h.recs 0 (Nat.zero_le _)
  have hm0 : mStart o 0 = 0 := by simp [mStart]
  have hs0 : startOf n 0 = 0 := by simp [recClaims]
  rw [Nat.mul_zero, Nat.add_zero, hs0, hm0, Nat.add_zero] at r1
  rw [Nat.mul_zero, Nat.add_zero, hs0, hm0, Nat.mul_zero, Nat.add_zero] at r2
  have hlast : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec =
      gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hmid : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec = gen ^ (c0 + monoRec * bigsOf n) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  refine ⟨?_, r1, r2, by rw [← pow_zero gen]; exact isInK_gen_add _ _, fun hne => ?_,
    by rw [← pow_zero gen]; exact isInK_gen_add _ _, fun hne => ?_,
    ⟨n % claimGroup, hc, by rw [gen_pow_eq_ofK], by rw [hlast]; exact h.lastM hW hd⟩,
    load_low h.low h1, load_low h.low h2⟩
  · have : RecAt rd (gen ^ c0) (honestRec W.cells cells (bigsOf n) 0) := by
      rw [show gen ^ c0 = gen ^ (c0 + monoRec * 0) by rw [Nat.mul_zero, Nat.add_zero]]; exact r3
    rwa [honestRec_zero] at this
  · rw [← pow_zero gen] at hne ⊢
    exact h.loop0 hW (by
      rcases Nat.eq_zero_or_pos (bigsOf n) with e | e
      · exact absurd ((gen_add_gen_eq_zero (by omega) (by omega)).mpr e.symm) hne
      · exact e)
  · rw [← pow_zero gen] at hne ⊢
    rw [hmid]
    exact h.loop1 hW (by
      rcases Nat.eq_zero_or_pos (groupsOf n) with e | e
      · exact absurd ((gen_add_gen_eq_zero (by omega) (by omega)).mpr e.symm) hne
      · exact e)

end MonoHon

end
end LeanVM.Guest.B1.Digest
