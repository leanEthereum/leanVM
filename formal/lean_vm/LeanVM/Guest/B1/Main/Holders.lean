/-
  LeanVM.Guest.B1.Main.Holders

  The raw signatures, by their marks, and the holders of `main`'s declared claims, by the marks in
  their slots: a raw signature's or the child's whose segment holds the mark; and the DA digest at
  the slot `da_pick`.
-/

module

public import LeanVM.Guest.B1.Main.Sound
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# The raw signatures and the declared claims' holders

`signatures_held`: the decoded witness (`decWit`) holds the decoded claims (`decStmt`), as
`SignatureClaimsHeld` asks. The `j`-th raw leanXMSS signature is read at the slot holding the mark
`j` (`slotOf`, the writer's slot `slOf … j`, `slotOf_lx`; no other writer stores a raw
signature's mark, `slot_raw`): its writer's check is at that slot (`CalleesWC.xmss`), so it
verifies its slot's claim (`xmss_raw_verify`); likewise for leanSPHINCS at the mark `n_raw_x + j`
(`sphincs_raw_verify`). A declared claim's slot has its writer `m` (`Writers.onto`); in the
leanXMSS region the writer is a raw leanXMSS signature (`m < RX`, the `m`-th raw signature, at
that slot) or a child's claim (the child `kid m`, whose rebuilt list holds the slot's claim at
entry `m - a (kid m)`, `kidStmt_eq`). Every holder's claim is its slot's and the declared claims'
slots are distinct, so the declared claims are a sub-multiset of the holders'
(`map_range_subperm`): `xmss_covered`; likewise for leanSPHINCS.

`da_rel`: the DA digest at the slot `da_pick` is, with the direct DA check, the
node's own slot, the digest of the claim `da_verify` returns (`CalleesWC.da` opens it); without it,
the node's own slot's zeros or child `da_pick`'s digest.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

variable {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

/-- Claims at slots: `slotCells` of four loads. -/
theorem slot_claimAt {p : E} {k : ℕ} {a b c d : E} (h : Sig.ClaimAt rd (p * gen ^ (4 * k)) a b c d) :
    slotCells rd p k = [a, b, c, d] := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have := slotCells_of_loads (rd := rd) (p := p) (o := k) (v := fun i => [a, b, c, d].getD i 0)
    (fun i hi => by
      rw [← loadHolds_mul_gen_pow]
      interval_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3)
  exact this

theorem region_raw (S : Segs) (m : ℕ) :
    (m < S.RX → S.region m = 0) ∧ (S.RX ≤ m → m < S.RX + S.RS → S.region m = 1) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩ <;> unfold Segs.region
  · rw [ite_pos' h]
  · rw [ite_neg' (by omega), ite_pos' h2]

/-- **The claims of distinct slots are a sub-multiset of their holders' claims**: when every slot
below `n` is in the list `S` of the holders' slots, the claims of the slots below `n` are a
sub-multiset of the holders' claims, each holder's claim its slot's. -/
theorem map_range_subperm {α : Type} {n : ℕ} {S : List ℕ} (F : ℕ → α) (h : ∀ k < n, k ∈ S) :
    ((List.range n).map F).Subperm (S.map F) := by
  obtain ⟨l, hp, hs⟩ := List.nodup_range.subperm fun k hk => h k (List.mem_range.mp hk)
  exact ⟨l.map F, hp.map F, hs.map F⟩

/-- A decoded child's statement, an equation to rewrite with, so that the kernel never unfolds `kidStmt`. -/
theorem decKid_statement {wV : List E → Proof} (c : ℕ) : (decKid rd σ wV c).statement = kidStmt rd σ c :=
  rfl

section Held

variable (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 6, KidOk C rd σ c (Kr c)) {rx rs : ℕ → ℕ}
  (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ Kr) (LXS σ) (LSS σ) (slOf σ Kr rx rs))
include MF hW

omit MF in
/-- The raw signatures' marks lie below the table's size. -/
theorem raw_le_total : lg σ 2 + lg σ 5 ≤ LXS σ + LSS σ := by
  have h := (segsOf σ Kr).a_mono (Nat.zero_le (segsOf σ Kr).NC)
  rw [hW.total, Segs.a.eq_1, segsOf_RX, segsOf_RS] at h
  exact h

/-- The slot of the leanXMSS region holding a raw signature's mark is its writer's. -/
theorem slotOf_lx {m : ℕ} (hm : m < lg σ 2 + lg σ 5) (hr : slOf σ Kr rx rs m < LXS σ) :
    slotOf rd σ 0 (lxSlots σ) m = slOf σ Kr rx rs m := by
  have hT := hW.small
  have hRT := raw_le_total hW
  unfold slotOf
  rw [lxSlots_eq MF]
  refine find_unique hr ?_ (fun t ht hp => ?_)
  · simp only [Nat.zero_add, markOf_eq, decide_eq_true_eq]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw (by rw [segsOf_RX, segsOf_RS]; omega)]
  · simp only [Nat.zero_add, markOf_eq, decide_eq_true_eq] at hp
    exact slot_raw hW (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hp

/-- The slot of the leanSPHINCS region holding a raw signature's mark is its writer's, less the
leanXMSS region. -/
theorem slotOf_ls {m : ℕ} (hm : m < lg σ 2 + lg σ 5) (h1 : LXS σ ≤ slOf σ Kr rx rs m)
    (h2 : slOf σ Kr rx rs m < LXS σ + LSS σ) :
    slotOf rd σ (lxSlots σ) (lsSlots σ) m = slOf σ Kr rx rs m - LXS σ := by
  have hRT := raw_le_total hW
  unfold slotOf
  rw [lxSlots_eq MF, lsSlots_eq MF]
  refine find_unique (by omega) ?_ (fun t ht hp => ?_)
  · simp only [markOf_eq, decide_eq_true_eq, Nat.add_sub_cancel' h1]
    rw [markAt_sl hW (by omega), (segsOf σ Kr).wmark_raw (by rw [segsOf_RX, segsOf_RS]; omega)]
  · simp only [markOf_eq, decide_eq_true_eq] at hp
    have := slot_raw hW (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hp
    omega

omit MF in
/-- The writer of a mark at or past the raw writers is a child's, in its segment. -/
theorem mark_kid {m : ℕ} (h0 : (segsOf σ Kr).a 0 ≤ m) (hm : m < LXS σ + LSS σ) :
    (segsOf σ Kr).kid m < lg σ 6 ∧ (segsOf σ Kr).a ((segsOf σ Kr).kid m) ≤ m ∧
      m < (segsOf σ Kr).a ((segsOf σ Kr).kid m + 1) := by
  have := (segsOf σ Kr).kid_spec h0 (by rw [hW.total]; exact hm)
  rwa [segsOf_NC] at this

variable {bytecode : List K} {wX : List E → EthLib.Cryptography.Xmss.Signature} {wS : E →
    EthLib.Cryptography.Sphincs.Signature}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof}
  {wA : List E → BatchingHints}

/-- **Every raw leanXMSS signature verifies its claim.** -/
theorem xmss_raw_verify (hm : MemOk rd) (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).xmssSignatures,
      LeanXmss.verifyWithKeccak raw.1.1 (LeanXmss.lanesOfBits raw.1.2) raw.2 = true := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have hRT := raw_le_total hW
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_map.mp (show raw ∈ (List.range (nRawX σ)).map (rawXmss rd σ wX) from hraw)
  rw [List.mem_range, nRawX_eq] at hj
  obtain ⟨s, hbl, hl, hout⟩ := rawX_of_out hm (cw.xmss _ (MF.rawx j hj).1) _ _ _ _ _ rfl
  have hsLXS := belowLog_lt (by omega) MF.lxs hbl
  have hsj : s = slOf σ Kr rx rs j :=
    hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ 0 (lxSlots σ) j = s := by
    rw [slotOf_lx MF hW (by omega) (by rw [← hsj]; exact hsLXS), hsj]
  obtain ⟨a, b, c, d, hat, hv⟩ := hout MF.tags
  simp only [rawXmss, hslot]
  unfold xmssAt
  rw [slot_claimAt hat]
  exact hv

/-- **Every raw leanSPHINCS signature verifies its claim.** -/
theorem sphincs_raw_verify (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    ∀ raw ∈ (decWit σ rd wX wS wD wV wA).sphincsSignatures,
      LeanSphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have hRT := raw_le_total hW
  intro raw hraw
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_map.mp (show raw ∈ (List.range (nRawS σ)).map (rawSphincs rd σ wS) from hraw)
  rw [List.mem_range, nRawS_eq] at hj
  obtain ⟨s, hbl, hl, hcall⟩ := MF.raws j hj
  have hsLSS := belowLog_lt (by omega) MF.lss hbl
  rw [MF.lxs, (MF.counts 2 (by simp)).1, ← pow_add, ← pow_add, loadHolds_mul_gen_pow,
    Nat.add_zero] at hl
  have hsj := hW.uniq_raw (by omega) (by rw [segsOf_RX, segsOf_RS]; omega) hl
  have hslot : slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j) = s := by
    rw [nRawX_eq, slotOf_ls MF hW (by omega) (by omega) (by omega)]
    omega
  obtain ⟨a, b, c, d, hat, hv⟩ := cw.sphincs _ hcall MF.bytes
  simp only [rawSphincs, hslot]
  unfold sphincsAt
  rw [slot_claimAt hat]
  exact hv

include hK

/-- **Every declared leanXMSS claim, with its multiplicity, is a raw signature's or in a child's
list.** -/
theorem xmss_covered :
    (decStmt σ rd).claims.xmss.Subperm ((decWit σ rd wX wS wD wV wA).xmssSignatures.map (·.1) ++
      ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.xmss)).flatten) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have eD : (decStmt σ rd).claims.xmss = (List.range (lg σ 0)).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eR : (decWit σ rd wX wS wD wV wA).xmssSignatures = (List.range (nRawX σ)).map (rawXmss rd σ wX) := rfl
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawX σ)).map (rawXmss rd σ wX)).map (·.1) =
      ((List.range (lg σ 2)).map (slotOf rd σ 0 (lxSlots σ))).map (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_map, List.map_map, nRawX_eq]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, rawXmss]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.xmss)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).ex).map (Kr c).ox).flatten).map
        (xmssAt rd (σ (.n (val% «main» "lx_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eR, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  -- declared slot `k`'s writer: a raw signature, or a child's claim
  obtain ⟨m, hm, hsm⟩ := hW.onto k (by omega)
  have hr0 : (segsOf σ Kr).region m = 0 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).1.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  by_cases hraw : m < lg σ 2
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hraw, ?_⟩)
    rw [slotOf_lx MF hW (m := m) (by omega) (by omega), hsm]
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]
      by_contra hlt
      rw [rr1 (by omega) (by omega)] at hr0
      omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).1.mp hr0
    rw [segsOf_ex] at hj
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨m - (segsOf σ Kr).a c, List.mem_range.mpr (by omega), ?_⟩⟩)
    rw [← slOf_x (rx := rx) (rs := rs) hc (by omega), Nat.add_sub_cancel' h1, hsm]

/-- **Every declared leanSPHINCS claim, with its multiplicity, is a raw signature's or in a child's
list.** -/
theorem sphincs_covered :
    (decStmt σ rd).claims.sphincs.Subperm ((decWit σ rd wX wS wD wV wA).sphincsSignatures.map (·.1) ++
      ((decWit σ rd wX wS wD wV wA).children.map (·.statement.claims.sphincs)).flatten) := by
  have hT := MF.total.2
  have eX : LXS σ = lg σ 0 + lg σ 1 := rfl
  have eS : LSS σ = lg σ 3 + lg σ 4 := rfl
  have eD : (decStmt σ rd).claims.sphincs = (List.range (lg σ 3)).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  have eR : (decWit σ rd wX wS wD wV wA).sphincsSignatures = (List.range (nRawS σ)).map (rawSphincs rd σ wS) := rfl
  have eC : (decWit σ rd wX wS wD wV wA).children = (List.range (nKids σ)).map (decKid rd σ wV) := rfl
  -- the holders' claims, each its slot's: the raw signatures', then each child's list's
  have e1 : ((List.range (nRawS σ)).map (rawSphincs rd σ wS)).map (·.1) =
      ((List.range (lg σ 5)).map (fun j => slotOf rd σ (lxSlots σ) (lsSlots σ) (nRawX σ + j))).map (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_map, List.map_map, nRawS_eq]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, rawSphincs]
  have e2 : (((List.range (nKids σ)).map (decKid rd σ wV)).map (·.statement.claims.sphincs)).flatten =
      (((List.range (lg σ 6)).map fun c => (List.range (Kr c).es).map (Kr c).os).flatten).map
        (sphincsAt rd (σ (.n (val% «main» "lean_sphincs_table")))) := by
    rw [List.map_flatten, List.map_map, List.map_map, nKids_eq]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, Function.comp_apply, decKid_statement,
      kidStmt_eq MF hK hW (List.mem_range.mp hc)]
    simp only [List.map_map, Function.comp_def]
  rw [eD, eR, eC, e1, e2, ← List.map_append]
  refine map_range_subperm _ fun k hk => ?_
  obtain ⟨m, hm, hsm⟩ := hW.onto (LXS σ + k) (by omega)
  have hr1 : (segsOf σ Kr).region m = 1 :=
    (inRegion_iff (hW.reg m hm) (region_le _ _)).2.mp (by omega)
  obtain ⟨rr0, rr1⟩ := region_raw (segsOf σ Kr) m
  simp only [segsOf_RX, segsOf_RS] at rr0 rr1
  have hRX : lg σ 2 ≤ m := by by_contra h; rw [rr0 (by omega)] at hr1; omega
  by_cases hraw : m < lg σ 2 + lg σ 5
  · refine List.mem_append_left _
      (List.mem_map.mpr ⟨m - lg σ 2, List.mem_range.mpr (by omega), ?_⟩)
    rw [nRawX_eq, Nat.add_sub_cancel' hRX, slotOf_ls MF hW (m := m) hraw (by omega) (by omega),
      hsm, Nat.add_sub_cancel_left]
  · have h0 : (segsOf σ Kr).a 0 ≤ m := by
      rw [Segs.a.eq_1, segsOf_RX, segsOf_RS]; omega
    obtain ⟨hc, h1, h2⟩ := mark_kid hW h0 hm
    set c := (segsOf σ Kr).kid m
    have hj := (region_kid' (by rw [segsOf_NC]; exact hc) h1 h2).2.mp hr1
    rw [segsOf_ex, segsOf_es] at hj
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
      List.mem_map.mpr ⟨m - (segsOf σ Kr).a c - (Kr c).ex, List.mem_range.mpr (by omega), ?_⟩⟩)
    have := slOf_s (σ := σ) (K := Kr) (rx := rx) (rs := rs) hc
      (j := m - (segsOf σ Kr).a c - (Kr c).ex) (by omega)
    rw [show (segsOf σ Kr).a c + (Kr c).ex + (m - (segsOf σ Kr).a c - (Kr c).ex) = m by omega,
      hsm] at this
    omega

/-- **The decoded witness holds the decoded signature claims** (`SignatureClaimsHeld`). -/
theorem signatures_held (hm : MemOk rd) (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    SignatureClaimsHeld (decStmt σ rd) (decWit σ rd wX wS wD wV wA) :=
  ⟨xmss_raw_verify MF hW hm cw, sphincs_raw_verify MF hW cw, xmss_covered MF hK hW,
    sphincs_covered MF hK hW⟩

omit hK hW in
/-- **The DA digest**: with the direct DA check, the digest of the claim it returns, which the
decoded matrix opens; without it, zeros or a child's. -/
theorem da_rel {bytecode : List K} {wX : List E → EthLib.Cryptography.Xmss.Signature} {wS : E →
    EthLib.Cryptography.Sphincs.Signature}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) :
    (∀ c m, (decWit σ rd wX wS wD wV wA).daMatrix = some (c, m) →
      (decStmt σ rd).claims.daDigest = daClaimDigest c ∧ m.Opens c.daRoot c.membershipChallenge) ∧
    ((decWit σ rd wX wS wD wV wA).daMatrix = none → (decStmt σ rd).claims.daDigest = zeroDigest ∨
      ∃ c ∈ (decWit σ rd wX wS wD wV wA).children,
        c.statement.claims.daDigest = (decStmt σ rd).claims.daDigest) := by
  have eD : (decStmt σ rd).claims.daDigest = daDigestAt rd σ (lg σ 405) := by
    unfold decStmt; simp only [gLog_lg]
  obtain ⟨-, hpl, hp1⟩ := MF.pick
  have h7 := MF.direct.2
  have hown := MF.own
  by_cases hd : lg σ 7 = 1
  · have hdec : (decWit σ rd wX wS wD wV wA).daMatrix =
        some (dvClaim σ, wD [σ (.n (val% «main» "byte_bits"))] [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))]) := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => ?_, fun h => (by rw [hdec] at h; cases h)⟩
    rw [hdec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hcall, l0, l1⟩ := MF.da hd
    rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at l0
    rw [hown, loadHolds_gen_pow_iff] at l1
    have hcw : Da.CountWords rd (σ (.n (val% «main» "byte_bits"))) := fun v hv =>
      MF.bytes v (lt_of_le_of_lt hv (by decide))
    obtain ⟨root, z, hop, hrets⟩ := cw.da _ hcall hcw
    simp only [digestCells, List.cons_append, List.nil_append, List.cons.injEq] at hrets
    obtain ⟨r0, r1, r2, -⟩ := hrets
    have hdv : dvClaim σ = ⟨root, z⟩ := by
      unfold dvClaim
      rw [r0, r1, r2, digestOfCells_scalars]
    refine ⟨?_, by rw [hdv]; exact hop⟩
    rw [eD, hp1 hd, (daDigestAt_of_loads l0 l1).1, digestOfCells_scalars]
    unfold daClaimDigest
    rw [hdv]
    refine congrArg (fun l : List UInt8 ↦
      EthLib.Cryptography.Hash.Keccak.keccak256ToLanes ⟨l.toArray⟩) ?_
    rw [show [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z")), 0] =
      [(digestHalves root).1, (digestHalves root).2] ++ [z, 0] by rw [r0, r1, r2]; rfl,
      cellsBytes, List.flatMap_append, ← cellsBytes, ← digestBytes_eq_cells]
    have e0 : cellBytes (0 : E) = List.replicate 16 0 := by decide +kernel
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e0, List.append_assoc]
    rfl
  · have hd0 : lg σ 7 = 0 := by omega
    have hdec : (decWit σ rd wX wS wD wV wA).daMatrix = none := by
      unfold decWit; simp only [nDirect_eq, hd, ↓reduceIte]
    refine ⟨fun c m h => (by rw [hdec] at h; cases h), fun _ => ?_⟩
    rcases Nat.lt_or_ge (lg σ 405) (lg σ 6) with hlt | hge
    · show _ ∨ ∃ c ∈ (List.range (nKids σ)).map (decKid rd σ wV), _
      refine Or.inr ⟨decKid rd σ wV (lg σ 405),
        List.mem_map.mpr ⟨lg σ 405, List.mem_range.mpr (by rw [nKids_eq]; exact hlt), rfl⟩, ?_⟩
      rw [eD]; rfl
    · have hpe : lg σ 405 = lg σ 6 := by omega
      obtain ⟨z0, z1⟩ := MF.daz hd0
      rw [hown, loadHolds_gen_pow_iff, Nat.add_zero] at z0
      rw [hown, loadHolds_gen_pow_iff] at z1
      refine Or.inl ?_
      rw [eD, hpe, (daDigestAt_of_loads z0 z1).1, digestOfCells_zero]

end Held

end
end LeanVM.Guest.B1.Main
