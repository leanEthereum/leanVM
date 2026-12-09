/-
  LeanVM.Guest.B1.Digest.MonoHonest

  `child_claim_list_mono`'s meaning on a child's claim list held by the caller's memory and the honest chain
  buffer: its first frame, its loops, its last claims.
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
`q`. The honest chain buffer `monoBuf` holds in record `q` the slot and entry after them (`monoBuf_recs`).
`MonoHon`: a memory defined below `2^23` holding the list (`ChildMem`) and those records. On it the first frame
(`walkFrame_honest`), the loops (`MonoHon.loop0`, `loop1`, `loop2`), the last claims (`MonoHon.lastFrom`,
`MonoHon.fresh`) are the walk's, so `child_claim_list_mono`'s meaning holds at any digest (`MonoHon.bodyAt`), its
first frame at the gaps `gapsW o 0 (gOf n)` (`MonoHon.walkAt`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Frames and the buffer -/

/-- The claims before frame `q` of a list of `n`: `CLAIM_BIG` a big frame, then `CLAIM_GROUP` a group. -/
def startOf (n q : ℕ) : ℕ := claimBig * min q (bigsOf n) + claimGroup * (q - min q (bigsOf n))

/-- The first frame's claims. -/
def gOf (n : ℕ) : ℕ := if bigsOf n = 0 then claimGroup else claimBig

theorem split_eq (n : ℕ) : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
  simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega

theorem startOf_le {n q : ℕ} (h : q ≤ bigsOf n) : startOf n q = claimBig * q := by
  simp [startOf, Nat.min_eq_left h]

theorem startOf_add (n q : ℕ) : startOf n (bigsOf n + q) = claimBig * bigsOf n + claimGroup * q := by
  simp [startOf]

theorem startOf_last (n : ℕ) : startOf n (bigsOf n + groupsOf n) = n - n % claimGroup := by
  rw [startOf_add]; have := split_eq n; omega

/-- Word `i` of the honest chain buffer: in record `i / MONO_REC`, the slot and entry after its frame's claims. -/
noncomputable def recWord (n : ℕ) (o : ℕ → ℕ) (rg eP i : ℕ) : E :=
  if i % monoRec = keccakState then gen ^ (rg + mStart o (startOf n (i / monoRec)))
  else if i % monoRec = keccakState + 1 then gen ^ (eP + claimCells * mStart o (startOf n (i / monoRec)))
  else 0

/-- **The honest chain buffer**, a record a frame. -/
noncomputable def monoBuf (n : ℕ) (o : ℕ → ℕ) (rg eP : ℕ) : List E :=
  (List.range (monoRec * frames n)).map (recWord n o rg eP)

theorem monoBuf_length (n : ℕ) (o : ℕ → ℕ) (rg eP : ℕ) : (monoBuf n o rg eP).length = monoRec * frames n := by
  simp [monoBuf]

/-- **The honest chain buffer's records.** -/
theorem monoBuf_recs {rd : Reader} {c0 n rg eP : ℕ} {o : ℕ → ℕ} (h : ReadsAt rd (gen ^ c0) (monoBuf n o rg eP)) :
    MonoRecs rd c0 rg eP o (startOf n) (frames n - 1) := by
  intro q hq
  have hF : 1 ≤ frames n := by simp [frames]
  have hw : ∀ r < monoRec, ∃ hi : monoRec * q + r < (monoBuf n o rg eP).length,
      (monoBuf n o rg eP)[monoRec * q + r] = recWord n o rg eP (monoRec * q + r) := fun r hr =>
    ⟨by rw [monoBuf_length]; simp only [monoRec] at hr ⊢; omega, by simp [monoBuf]⟩
  have hl : ∀ r < monoRec, ∀ v, (monoBuf n o rg eP)[monoRec * q + r]? = some v →
      LoadHolds rd (gen ^ (c0 + monoRec * q)) r v := fun r hr v hv => by
    obtain ⟨hi, -⟩ := hw r hr
    have := h _ hi
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
    rw [hv] at this
    exact (loadHolds_gpow (by ring)).mp this
  have hrw : ∀ r < monoRec, (monoRec * q + r) / monoRec = q ∧ (monoRec * q + r) % monoRec = r := fun r hr => by
    simp only [monoRec] at hr ⊢; omega
  refine ⟨hl _ (by decide) _ ?_, hl _ (by decide) _ ?_, _, hl fsToken (by decide) _ (List.getElem?_eq_getElem
    (hw fsToken (by decide)).1)⟩
  · obtain ⟨hi, he⟩ := hw keccakState (by decide)
    rw [List.getElem?_eq_getElem hi, he]
    simp [recWord, (hrw _ (by decide : keccakState < monoRec)).1, (hrw _ (by decide : keccakState < monoRec)).2]
  · obtain ⟨hi, he⟩ := hw (keccakState + 1) (by decide)
    rw [List.getElem?_eq_getElem hi, he]
    simp [recWord, (hrw _ (by decide : keccakState + 1 < monoRec)).1,
      (hrw _ (by decide : keccakState + 1 < monoRec)).2]

/-- **Records from `a` on**: the chain from record `a`. -/
theorem MonoRecs.shift {rd : Reader} {c rg eP R : ℕ} {o S : ℕ → ℕ} (h : MonoRecs rd c rg eP o S R) {a : ℕ}
    (ha : a ≤ R) : MonoRecs rd (c + monoRec * a) rg eP o (fun j => S (a + j)) (R - a) := by
  intro q hq
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact h (a + q) (by omega)

/-! ## The honest memory -/

/-- **The honest memory of a gap walk** on `n` claims: defined below `2^23`, the list held (`ChildMem`) at slots
increasing up to `L`, the chain at `g^c0` holding its records. -/
structure MonoHon (rd : Reader) (rg eP L n c0 : ℕ) (o : ℕ → ℕ) (cells : List E) (base : E) : Prop where
  low : LowDef 23 rd
  mem : ChildMem rd rg eP L n o cells (fun _ => base)
  recs : MonoRecs rd c0 rg eP o (startOf n) (frames n - 1)
  pos : 0 < n
  lt : n < 2 ^ 23
  Llt : L < 2 ^ 23
  inc : ∀ i < n, mStart o i ≤ o i
  fin : mStart o n ≤ L

namespace MonoHon

variable {rd : Reader} {rg eP L n c0 : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}

theorem gen_add_eq_zero {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) : gen ^ a + gen ^ b = 0 ↔ a = b := by
  rw [e_add_eq_zero_iff]; exact ⟨gen_pow_inj ha hb, fun h => h ▸ rfl⟩

theorem frames_eq (n : ℕ) : frames n - 1 = bigsOf n + groupsOf n := by simp [frames]

/-- A frame loop's frames on the honest memory, as the loop's relation wants them. -/
theorem loop_frames {G nb : ℕ} {cG cE : E} (hcG : cG = gen ^ G) (hcE : cE = gen ^ (claimCells * G))
    (h : MonoHon rd rg eP L n c0 o cells base) {c R s0 : ℕ}
    (hrec : MonoRecs rd c rg eP o (fun j => s0 + G * j) R) (hn : s0 + G * R ≤ n) :
    ∀ j, j < R → MonoFrameM G nb cG cE rd (gen ^ c) base (gen ^ j) := fun j hj => by
  obtain ⟨tok, hF⟩ := monoFrame_honest (S := fun j => s0 + G * j) (nb := nb) hcG hcE h.low le_rfl h.Llt h.mem hrec hj
    (by simp only [Nat.mul_succ]; omega) h.inc (by
      have : G * (j + 1) ≤ G * R := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this; omega)
  exact hF.frameM

/-- The records of the frames after the first, group frames after a first group (`bigs = 0`). -/
theorem recs0 (h : MonoRecs rd c0 rg eP o (startOf n) (frames n - 1)) (ha : bigsOf n = 0) :
    MonoRecs rd c0 rg eP o (fun j => 0 + claimGroup * j) (groupsOf n) := by
  intro q hq
  have := h q (by rw [frames_eq]; omega)
  have e : startOf n q = 0 + claimGroup * q := by simp [startOf, ha]
  rwa [e] at this

/-- The records of the big frames. -/
theorem recs1 (h : MonoRecs rd c0 rg eP o (startOf n) (frames n - 1)) :
    MonoRecs rd c0 rg eP o (fun j => 0 + claimBig * j) (bigsOf n) := by
  intro q hq
  have := h q (by rw [frames_eq]; omega)
  rwa [startOf_le hq, ← Nat.zero_add (claimBig * q)] at this

/-- The records of the group frames after the big ones, on the chain from record `a`. -/
theorem recs2 (h : MonoRecs rd c0 rg eP o (startOf n) (frames n - 1)) :
    MonoRecs rd (c0 + monoRec * bigsOf n) rg eP o (fun j => claimBig * bigsOf n + claimGroup * j) (groupsOf n) := by
  have := h.shift (a := bigsOf n) (by rw [frames_eq]; omega)
  rw [frames_eq, Nat.add_sub_cancel_left] at this
  intro q hq
  have h' := this q hq
  simp only [startOf_add] at h'
  exact h'

theorem lt64 (h : MonoHon rd rg eP L n c0 o cells base) :
    bigsOf n < 2 ^ 23 ∧ groupsOf n < 2 ^ 23 ∧ n % claimGroup < claimGroup := by
  have := h.lt
  simp only [bigsOf, groupsOf, claimGroup]; omega

/-- **`child_claim_list_mono_loop0` on the honest memory**: the groups after a first group. -/
theorem loop0 (h : MonoHon rd rg eP L n c0 o cells base) (ha : bigsOf n = 0) (hb : 1 < groupsOf n) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop0» [gen ^ 1, gen ^ groupsOf n, gen ^ c0, base] [] := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine (child_claim_list_mono_loop0_iff rd 1 _ _ _).mpr ⟨groupsOf n, hb, rfl, fun j _ hj e => ?_,
    fun j _ hj => loop_frames cGroup_eq eGroup_eq h (recs0 h.recs ha) ?_ j hj⟩
  · exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
  · have := split_eq n; simp only [ha] at this; omega

/-- **`child_claim_list_mono_loop1` on the honest memory**: the big frames after the first. -/
theorem loop1 (h : MonoHon rd rg eP L n c0 o cells base) (ha : 1 < bigsOf n) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop1» [gen ^ 1, gen ^ bigsOf n, gen ^ c0, base] [] := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine (child_claim_list_mono_loop1_iff rd 1 _ _ _).mpr ⟨bigsOf n, ha, rfl, fun j _ hj e => ?_,
    fun j _ hj => loop_frames cBig_eq eBig_eq h (recs1 h.recs) ?_ j hj⟩
  · exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
  · have := split_eq n; omega

/-- **`child_claim_list_mono_loop2` on the honest memory**: the groups after the big frames. -/
theorem loop2 (h : MonoHon rd rg eP L n c0 o cells base) (hb : 0 < groupsOf n) :
    coreProgram.Rel rd fn_idx% «child_claim_list_mono_loop2»
      [gen ^ 0, gen ^ groupsOf n, gen ^ (c0 + monoRec * bigsOf n), base] [] := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine (child_claim_list_mono_loop2_iff rd 0 _ _ _).mpr ⟨groupsOf n, hb, rfl, fun j _ hj e => ?_,
    fun j _ hj => loop_frames cGroup_eq eGroup_eq h (recs2 h.recs) ?_ j hj⟩
  · exact absurd (gen_pow_inj (by omega) (by omega) e) (by omega)
  · have := split_eq n; omega

/-- The last record `a + b`. -/
theorem lastRec (h : MonoHon rd rg eP L n c0 o cells base) :
    LoadHolds rd (gen ^ (c0 + monoRec * (bigsOf n + groupsOf n))) keccakState
        (gen ^ (rg + mStart o (n - n % claimGroup))) ∧
      LoadHolds rd (gen ^ (c0 + monoRec * (bigsOf n + groupsOf n))) (keccakState + 1)
        (gen ^ (eP + claimCells * mStart o (n - n % claimGroup))) ∧
      ∃ t, LoadHolds rd (gen ^ (c0 + monoRec * (bigsOf n + groupsOf n))) fsToken t := by
  have := h.recs (bigsOf n + groupsOf n) (by rw [frames_eq])
  rwa [startOf_last] at this

/-- **The last claims on the honest memory, from the last record.** -/
theorem lastAt (h : MonoHon rd rg eP L n c0 o cells base) (f : ℕ) (d0 d1 : E) :
    MonoLastAt (n % claimGroup) f rd (gapsW o (n - n % claimGroup) (n % claimGroup))
      [gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)), gen ^ (rg + mStart o (n - n % claimGroup)),
        gen ^ (eP + claimCells * mStart o (n - n % claimGroup)), gen ^ rg, base, gen ^ L] [d0, d1] := by
  obtain ⟨-, -, hc⟩ := h.lt64
  obtain ⟨-, -, ht⟩ := h.lastRec
  have hm : n % claimGroup ≤ n := Nat.mod_le _ _
  refine monoLastAt_honest h.low le_rfl h.Llt h.mem (fun i hi => h.inc _ (by omega)) (by omega)
    (by rw [show n - n % claimGroup + n % claimGroup = n by omega]; exact h.fin)
    (by simp only [claimGroup] at hc ⊢; omega) (fun _ => ht) d0 d1

theorem monoLastM_of_at {k f : ℕ} {gaps args rets : List E} (h : MonoLastAt k f rd gaps args rets) :
    MonoLastM k f rd args rets := by
  match args, rets, h with
  | [_, _, _, _, _, _], [_, _], ⟨t0, ht, hm⟩ =>
    refine ⟨t0, ht, ?_⟩
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hm ⊢; exact hm
    · rw [ite_eq_right hk] at hm ⊢; exact ⟨gaps, hm⟩

/-- **The last claims from the last record on the honest memory** (`LastFromM`). -/
theorem lastFrom (h : MonoHon rd rg eP L n c0 o cells base) (d0 d1 : E) :
    LastFromM (coreProgram.Rel rd) rd (gen ^ (c0 + monoRec * (bigsOf n + groupsOf n))) (gen ^ rg) base (gen ^ L)
      (gen ^ (n % claimGroup)) d0 d1 := by
  obtain ⟨-, -, hc⟩ := h.lt64
  obtain ⟨h1, h2, -⟩ := h.lastRec
  refine ⟨_, _, h1, h2, n % claimGroup, hc, by rw [gen_pow_eq_ofK], ?_⟩
  exact (ml_iff rd _ 0 hc (by decide) _ _).mpr (monoLastM_of_at (h.lastAt 0 d0 d1))

/-- **The fresh last claims on the honest memory**: the whole list from `region` and `entries`. -/
theorem fresh (h : MonoHon rd rg eP L n c0 o cells base) (hab : bigsOf n = 0 ∧ groupsOf n = 0) (rec d0 d1 : E) :
    coreProgram.Rel rd (mlNames.getD (17 * 1 + n % claimGroup) 0) [rec, gen ^ rg, gen ^ eP, gen ^ rg, base, gen ^ L]
      [d0, d1] := by
  obtain ⟨-, -, hc⟩ := h.lt64
  have hn : n % claimGroup = n := by have := split_eq n; rw [hab.1, hab.2] at this; omega
  have hm0 : mStart o 0 = 0 := by simp [mStart]
  have hm : n % claimGroup ≤ n := Nat.mod_le _ _
  have := monoLastAt_honest (k := n % claimGroup) (f := 1) (s := 0) (rec := rec) h.low le_rfl h.Llt h.mem
    (fun i hi => h.inc _ (by omega)) (by omega) (by rw [Nat.zero_add, hn]; exact h.fin)
    (by simp only [claimGroup] at hc ⊢; omega) (fun h1 => absurd rfl h1) d0 d1
  simp only [hm0, Nat.add_zero, Nat.mul_zero] at this
  exact (ml_iff rd _ 1 hc (by decide) _ _).mpr (monoLastM_of_at this)

/-- **A first frame on the honest memory**: `G` claims from `region` and `entries` at the gaps `gapsW o 0 G`, into
record `1`. -/
theorem walkFrame {G nb : ℕ} {cG cE : E} (hcG : cG = gen ^ G) (hcE : cE = gen ^ (claimCells * G))
    (h : MonoHon rd rg eP L n c0 o cells base) (hG : startOf n 1 = G) (h1 : 1 ≤ frames n - 1) :
    WalkFrameAt G nb cG cE rd (gen ^ c0) (gen ^ rg) (gen ^ eP) base none (gapsW o 0 G) := by
  have hm0 : mStart o 0 = 0 := by simp [mStart]
  have hGn : G ≤ n := by
    rw [← hG]; have := split_eq n; rw [frames_eq] at h1; unfold startOf
    rcases Nat.eq_zero_or_pos (bigsOf n) with ha | ha <;> simp only [Nat.min_def] <;> split_ifs <;>
      simp only [claimBig, claimGroup] at * <;> omega
  have hinc : ∀ i < G, mStart o (0 + i) ≤ o (0 + i) := fun i hi => h.inc _ (by omega)
  obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc rg G le_rfl
  obtain ⟨y, hy, hye⟩ := entW_gapsW hinc eP G le_rfl
  obtain ⟨r1, r2, t, r3⟩ := h.recs 1 h1
  have hcl := monoClaims_honest h.low le_rfl h.Llt h.mem hinc (by omega)
  simp only [hm0, Nat.add_zero, Nat.mul_zero] at hcl hx hy
  rw [Nat.zero_add] at hxe hye
  rw [hG] at r1 r2
  refine ⟨cellsFrom cells 0 G, gapsW_length, by simp [cellsFrom], hcl, ?_, ?_, 0, 0, t,
    ChainR.free h.low.free_eq _ _ _ _ _, ?_⟩
  · rw [hx, hcG, ← pow_add, hxe]
    exact (loadHolds_gpow (by simp only [monoRec, keccakState])).mp r1
  · rw [hy, hcE, ← pow_add, hye]
    exact (loadHolds_gpow (by simp only [monoRec, keccakState])).mp r2
  · exact (loadHolds_gpow (by simp only [monoRec, fsToken])).mp r3

theorem startOf_one_big {n : ℕ} (ha : bigsOf n ≠ 0) : startOf n 1 = claimBig := by
  rw [startOf_le (by omega)]; rfl

theorem startOf_one_group {n : ℕ} (ha : bigsOf n = 0) : startOf n 1 = claimGroup := by
  simp [startOf, ha]

/-- **The first frame on the honest memory at the gaps `gapsW o 0 (gOf n)`**, in the branch the list takes. -/
theorem walkAt (h : MonoHon rd rg eP L n c0 o cells base) :
    (gen ^ bigsOf n + 1 = 0 → gen ^ groupsOf n + 1 ≠ 0 →
      WalkFrameAt claimGroup 4 cGroup eGroup rd (gen ^ c0) (gen ^ rg) (gen ^ eP) base none (gapsW o 0 (gOf n))) ∧
    (gen ^ bigsOf n + 1 ≠ 0 →
      WalkFrameAt claimBig 32 cBig eBig rd (gen ^ c0) (gen ^ rg) (gen ^ eP) base none (gapsW o 0 (gOf n))) := by
  obtain ⟨h1, h2, -⟩ := h.lt64
  refine ⟨fun ha hb => ?_, fun ha => ?_⟩
  · have ha' : bigsOf n = 0 := (gen_add_one_eq_zero (by omega)).mp ha
    have hb' : groupsOf n ≠ 0 := fun e => hb ((gen_add_one_eq_zero (by omega)).mpr e)
    rw [gOf, ite_eq_left ha']
    exact walkFrame cGroup_eq eGroup_eq h (startOf_one_group ha') (by rw [frames_eq]; omega)
  · have ha' : bigsOf n ≠ 0 := fun e => ha ((gen_add_one_eq_zero (by omega)).mpr e)
    rw [gOf, ite_eq_right ha']
    exact walkFrame cBig_eq eBig_eq h (startOf_one_big ha') (by rw [frames_eq]; omega)

/-- **`child_claim_list_mono`'s meaning on the honest memory**, at any digest. -/
theorem bodyAt (h : MonoHon rd rg eP L n c0 o cells base) (d0 d1 : E) :
    MonoBodyAt (coreProgram.Rel rd) rd (gen ^ c0)
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
  obtain ⟨h1, h2, hc⟩ := h.lt64
  have hW := h.walkAt
  have hlast : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec * (gen ^ groupsOf n) ^ monoRec =
      gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hmid : gen ^ c0 * (gen ^ bigsOf n) ^ monoRec = gen ^ (c0 + monoRec * bigsOf n) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have g1 : gen = gen ^ 1 := (pow_one gen).symm
  refine ⟨gen_isInK_one _, fun ha => ⟨gen_isInK_one _, fun hb => ?_, fun hb => ?_⟩, fun ha => ?_,
    load_low h.low h1, load_low h.low h2⟩
  · have ha' : bigsOf n = 0 := (gen_add_one_eq_zero (by omega)).mp ha
    have hb' : groupsOf n = 0 := (gen_add_one_eq_zero (by omega)).mp hb
    exact ⟨n % claimGroup, hc, by rw [gen_pow_eq_ofK], h.fresh ⟨ha', hb'⟩ _ d0 d1⟩
  · have ha' : bigsOf n = 0 := (gen_add_one_eq_zero (by omega)).mp ha
    have hb' : groupsOf n ≠ 0 := fun e => hb ((gen_add_one_eq_zero (by omega)).mpr e)
    refine ⟨(hW.1 ha hb).frameM, by rw [g1]; exact isInK_gen_add _ _, fun hne => ?_, by rw [hlast]; exact h.lastFrom d0 d1⟩
    rw [g1] at hne ⊢
    exact h.loop0 ha' (by
      rcases Nat.lt_or_ge 1 (groupsOf n) with e | e
      · exact e
      · exact absurd ((gen_add_eq_zero (by omega) (by omega)).mpr (by omega)) hne)
  · have ha' : bigsOf n ≠ 0 := fun e => ha ((gen_add_one_eq_zero (by omega)).mpr e)
    refine ⟨(hW.2 ha).frameM, by rw [g1]; exact isInK_gen_add _ _, fun hne => ?_,
      by rw [← pow_zero gen]; exact isInK_gen_add _ _, fun hne => ?_, by rw [hlast]; exact h.lastFrom d0 d1⟩
    · rw [g1] at hne ⊢
      exact h.loop1 (by
        rcases Nat.lt_or_ge 1 (bigsOf n) with e | e
        · exact e
        · exact absurd ((gen_add_eq_zero (by omega) (by omega)).mpr (by omega)) hne)
    · rw [← pow_zero gen] at hne ⊢
      rw [hmid]
      exact h.loop2 (by
        rcases Nat.eq_zero_or_pos (groupsOf n) with e | e
        · exact absurd ((gen_add_eq_zero (by omega) (by omega)).mpr e.symm) hne
        · exact e)

end MonoHon

end
end LeanVM.Guest.B1.Digest
