module

public import LeanCircuitFormal.Sphincs.Build
public import LeanCircuitFormal.Bus
public import LeanCircuitFormal.Xmss.Inventory.Requests
public import LeanCircuitFormal.Xmss.Lookups.Basic

/-!
# The bus links of `buildSphincsCircuit 4`

Derives `SphincsLinks w.cell pi` from `buildSphincsCircuit 4 = .ok c` and `Satisfied c pi w`:
row constraints of all ten tables, every channel link across `claim`, `forsKey`, `forsBits`,
`root`, `final`, `key 0..2`, `msg 1..2`, `chains.wire`, `chains.tip`, `leaves.header`,
`forsKey.header`, `claims.wire`, and `public`, plus every Keccak permutation call.
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs
open LeanCircuitFormal.Xmss (gp chanId kch shared16 RowOk gated ind kin kout0 kout1 kout2
  oneBlockLanes KCall unw word_unw unw_word chanId_not_mem_kch kch_nodup rowOk_of_getElem?
  flatMap_rows reqs reqs_nil reqs_cons reqs_append reqs_flatMap reqs_eq_nil reqs_gated
  chanId_ne_in0 reqs_chan reqs_kin reqs_kout0 reqs_kout1 reqs_kout2 block_sublist
  gp_inj gp_congr mem_gated ind_eq_one list_eq_of_tupleOf lanes_eq_map InPulled gDigitK)
open LeanVM.Semantics (KeccakState keccakF1600)
open List (mem_append_left mem_append_right mem_singleton_self mem_cons_self mem_cons_of_mem)
open scoped List

/-- **The bus links** of `buildSphincsCircuit 4` on a satisfying witness `C = w.cell` and public
input `pi`. -/
structure SphincsLinks (C : Nat → Nat → Nat → K) (pi : LeanVM.Protocol.Digest256) : Prop where
  chainsRow : ∀ z < 768, SphincsChainsRow (C 0 z)
  leafRow : ∀ z < 48, SphincsLeafRow z (C 1 z)
  forsKeyRow : ∀ z < 8, SphincsForsKeyRow z (C 2 z)
  sigRow : ∀ s < 4, SphincsSigRow (C 3 s)
  forsRow : ∀ z < 96, SphincsForsRow (C 4 z)
  layerRow : ∀ l < 3, ∀ s < 4, SphincsLayerRow (layerH l) (C (5 + l) s)
  claimsRow : ∀ z < 2, SphincsClaimsRow z (C 8 z)
  -- Claims -> Sig
  claimWire : ∀ k < 7, C 8 1 k = C 8 0 (17 + k)
  sigClaim : ∀ s < 4, ∀ k < 8,
    C 3 s k = if s < 3 then C 8 0 (8 * s + k) else C 8 1 (7 + k)
  -- Sig -> FORS
  forsKeyLink : ∀ s < 4, ∀ tree < 24,
    let z := 24 * s + tree
    C 4 z 15 = C 3 s 0 ∧ C 4 z 16 = C 3 s 1 ∧
    C 4 z 17 = sigTreeLane (C 3 s) 0 ∧
    C 4 z 18 = sigKeyPairLane (C 3 s) 0 + word (typeLane FORS_TREE) ∧
    forsTreeLane (C 4 z) = word tree.toUInt64
  forsBitsLink : ∀ s < 4, ∀ tree < 24, ∀ j < 10,
    C 4 (24 * s + tree) (5 + j) = sigDigestBit (C 3 s) (10 * tree + 9 - j)
  -- FORS + Sig -> FORS key sponge
  forsKeyHeader : ∀ s < 4,
    C 2 (2 * s) 0 = C 3 s 0 ∧ C 2 (2 * s) 1 = C 3 s 1 ∧
    C 2 (2 * s) 3 = sigTreeLane (C 3 s) 0 ∧
    C 2 (2 * s) 4 = sigKeyPairLane (C 3 s) 0 + word (typeLane FORS_ROOTS)
  forsKeyItem : ∀ z < 8, ∀ k < 17, ∀ i, forsKeyItemAt (z % 2) k = some i →
    C 2 z (2 * k) = C 4 (24 * (z / 2) + i) 61 ∧
    C 2 z (2 * k + 1) = C 4 (24 * (z / 2) + i) 62
  -- Sig -> Layers & Layer -> Layer -> Sig
  layerKeyLink : ∀ l < 3, ∀ s < 4,
    C (5 + l) s 0 = C 3 s 0 ∧ C (5 + l) s 1 = C 3 s 1 ∧
    C (5 + l) s 2 = sigTreeLane (C 3 s) l ∧ C (5 + l) s 3 = sigKeyPairLane (C 3 s) l ∧
    ∀ b < layerH l, C (5 + l) s (4 + b) = sigIndexBit (C 3 s) (layerLow l + b)
  layerMsgLink : ∀ l, 1 ≤ l → l < 3 → ∀ s < 4,
    C (5 + l) s (4 + layerH l) = layerCur0 (layerH (l - 1)) (C (5 + (l - 1)) s) (layerH (l - 1)) ∧
    C (5 + l) s (5 + layerH l) = layerCur1 (layerH (l - 1)) (C (5 + (l - 1)) s) (layerH (l - 1))
  finalLink : ∀ s < 4,
    C 3 s 2 = layerCur0 10 (C 7 s) 10 ∧ C 3 s 3 = layerCur1 10 (C 7 s) 10
  -- Layers <-> Chains
  chainStart : ∀ l < 3, ∀ s < 4,
    let z := 64 * (3 * s + l)
    C 0 z 16 = 1 ∧ C 0 z 17 = 0 ∧ C 0 z 18 = 0 ∧
    C 0 z 0 = C (5 + l) s 0 ∧ C 0 z 1 = C (5 + l) s 1 ∧
    C 0 z 2 = word (l.toUInt64 <<< 24) ∧ C 0 z 3 = C (5 + l) s 2 ∧
    C 0 z 4 = C (5 + l) s 3 + word (typeLane WOTS_HASH)
  chainStep : ∀ g < 12, ∀ k < 63,
    let z := 64 * g + k
    C 0 (z + 1) 16 = C 0 z 16 * gDigitK (C 0 z 5) (C 0 z 6) (C 0 z 7) ∧
    C 0 (z + 1) 17 = sphincsAccLowK z (C 0 z) ∧
    C 0 (z + 1) 18 = sphincsAccHighK z (C 0 z) ∧
    C 0 (z + 1) 0 = C 0 z 0 ∧ C 0 (z + 1) 1 = C 0 z 1 ∧
    C 0 (z + 1) 2 = C 0 z 2 ∧ C 0 (z + 1) 3 = C 0 z 3 ∧ C 0 (z + 1) 4 = C 0 z 4
  chainEnd : ∀ l < 3, ∀ s < 4,
    let z := 64 * (3 * s + l) + 63
    let h := layerH l
    C 0 z 16 * gDigitK (C 0 z 5) (C 0 z 6) (C 0 z 7) = word (gpowWord TARGET_SUM) ∧
    sphincsAccLowK z (C 0 z) = C (5 + l) s (38 + h) ∧
    sphincsAccHighK z (C 0 z) = C (5 + l) s (39 + h) ∧
    C 0 z 0 = C (5 + l) s 0 ∧ C 0 z 1 = C (5 + l) s 1 ∧
    C 0 z 2 = word (l.toUInt64 <<< 24) ∧ C 0 z 3 = C (5 + l) s 2 ∧
    C 0 z 4 = C (5 + l) s 3 + word (typeLane WOTS_HASH)
  -- Layers + Chains -> Leaf sponge
  leafHeader : ∀ l < 3, ∀ s < 4,
    let z := 4 * (3 * s + l)
    C 1 z 0 = C (5 + l) s 0 ∧ C 1 z 1 = C (5 + l) s 1 ∧
    C 1 z 2 = word (l.toUInt64 <<< 24) ∧ C 1 z 3 = C (5 + l) s 2 ∧
    C 1 z 4 = C (5 + l) s 3 + word (typeLane WOTS_PK)
  leafItem : ∀ z < 48, ∀ k < 17, ∀ i, leafItemAt (z % 4) k = some i →
    C 1 z (2 * k) = C 0 (64 * (z / 4) + (i ^^^ 60)) 14 ∧
    C 1 z (2 * k + 1) = C 0 (64 * (z / 4) + (i ^^^ 60)) 15
  -- Keccak calls
  hmsg0 : ∀ s < 4,
    KCall (sigHmsgLanes (C 3 s) 0) (fun l ↦ if l < 4 then sigDigestLane (C 3 s) l else C 3 s (330 + (l - 4))) 16
  hmsg1 : ∀ s < 4,
    KCall (sigHmsgLanes (C 3 s) 1) (fun l ↦ if l = 0 then sigHighLane (C 3 s) else C 3 s 342) 2
  forsLeafCall : ∀ z < 96,
    KCall (oneBlockLanes [C 4 z 15, C 4 z 16, 0, C 4 z 17, C 4 z 18, forsNodeWord (C 4 z) 0,
      C 4 z 19, C 4 z 20]) (fun l ↦ if l = 0 then C 4 z 21 else C 4 z 22) 2
  forsNodeCall : ∀ z < 96, ∀ j < 10,
    KCall (oneBlockLanes (forsNodeMsg (C 4 z) j))
      (fun l ↦ if l = 0 then C 4 z (43 + 2 * j) else C 4 z (44 + 2 * j)) 2
  forsKeyA : ∀ z < 8, KCall (absorbAt (C 2 z) 34 0) (fun l ↦ C 2 z (59 + l)) 25
  forsKeyB : ∀ s < 4, KCall (absorbAt (C 2 (2 * s)) 59 17) (fun l ↦ C 2 (2 * s + 1) (34 + l)) 25
  forsKeyOut : ∀ s < 4,
    KCall (absorbAt (C 2 (2 * s + 1)) 59 17) (fun l ↦ if l = 0 then C 5 s 12 else C 5 s 13) 2
  encCall : ∀ l < 3, ∀ s < 4,
    KCall (layerEncLanes l (layerH l) (C (5 + l) s))
      (fun k ↦ if k = 0 then C (5 + l) s (38 + layerH l) else C (5 + l) s (39 + layerH l)) 2
  chainCall : ∀ z < 768, ∀ step < 3, C 0 z (5 + step) = 1 →
    KCall (oneBlockLanes (sphincsChainMsg (C 0 z) z step))
      (fun k ↦ if k = 0 then C 0 z (8 + 2 * (step + 1)) else C 0 z (9 + 2 * (step + 1))) 2
  leafA : ∀ z < 48, KCall (absorbAt (C 1 z) 34 0) (fun l ↦ C 1 z (59 + l)) 25
  leafB : ∀ g < 12, ∀ b < 3,
    KCall (absorbAt (C 1 (4 * g + b)) 59 17) (fun l ↦ C 1 (4 * g + b + 1) (34 + l)) 25
  leafOut : ∀ l < 3, ∀ s < 4,
    KCall (absorbAt (C 1 (4 * (3 * s + l) + 3)) 59 17)
      (fun k ↦ if k = 0 then C (5 + l) s (40 + layerH l) else C (5 + l) s (41 + layerH l)) 2
  layerPathCall : ∀ l < 3, ∀ s < 4, ∀ j < layerH l,
    KCall (oneBlockLanes (layerNodeMsg l (layerH l) (C (5 + l) s) j))
      (fun k ↦ if k = 0 then C (5 + l) s (42 + 3 * layerH l + 2 * j)
        else C (5 + l) s (43 + 3 * layerH l + 2 * j)) 2
  claims0Call : KCall (absorbAt (C 8 0) 24 0) (fun l ↦ C 8 1 (24 + l)) 25
  claims1Call : KCall (absorbAt (C 8 1) 24 0) (fun l ↦ C 9 0 (16 + l)) 16
  stmtCall : KCall (oneBlockLanes (sphincsStmtMsg (C 9 0))) (fun l ↦ C 9 0 l) 16
  stmtPublic : ∀ i (hi : i < 4), C 9 0 i = word pi[i]

/-! ## Helpers -/

private theorem chanId_ne32 {a b : UInt64} (ha : a.toNat < 32) (hb : b.toNat < 32)
    (hab : a.toNat ≠ b.toNat) : word (chanId a) ≠ word (chanId b) := by
  rw [LeanCircuitFormal.Xmss.word_chanId (by omega), LeanCircuitFormal.Xmss.word_chanId (by omega)]
  intro he
  exact hab (by have := gpow_inj (by omega) (by omega) he; omega)

private theorem tableFlushes_ten {c : Circuit} {w : Witness}
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Table}
    (hT : c.tables = #[t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]) (dir : Direction) :
    tableFlushes dir c w =
      (List.range t0.rows.toNat).flatMap (fun z ↦ rowFlushes dir t0 (w.cell 0 z)) ++
      ((List.range t1.rows.toNat).flatMap (fun z ↦ rowFlushes dir t1 (w.cell 1 z)) ++
      ((List.range t2.rows.toNat).flatMap (fun z ↦ rowFlushes dir t2 (w.cell 2 z)) ++
      ((List.range t3.rows.toNat).flatMap (fun z ↦ rowFlushes dir t3 (w.cell 3 z)) ++
      ((List.range t4.rows.toNat).flatMap (fun z ↦ rowFlushes dir t4 (w.cell 4 z)) ++
      ((List.range t5.rows.toNat).flatMap (fun z ↦ rowFlushes dir t5 (w.cell 5 z)) ++
      ((List.range t6.rows.toNat).flatMap (fun z ↦ rowFlushes dir t6 (w.cell 6 z)) ++
      ((List.range t7.rows.toNat).flatMap (fun z ↦ rowFlushes dir t7 (w.cell 7 z)) ++
      ((List.range t8.rows.toNat).flatMap (fun z ↦ rowFlushes dir t8 (w.cell 8 z)) ++
      (List.range t9.rows.toNat).flatMap (fun z ↦ rowFlushes dir t9 (w.cell 9 z)))))))))) := by
  simp [tableFlushes, hT, List.range_succ]

/-! ## Inventory and Keccak discipline -/

private structure SphincsCtx (c : Circuit) (pi : LeanVM.Protocol.Digest256) (w : Witness) : Prop where
  build : buildSphincsCircuit 4 = .ok c
  sat : Satisfied c pi w

section Context

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

private theorem SphincsCtx.publicChannel (h : SphincsCtx c pi w) : c.publicChannel = chanId 1 :=
  (buildSphincs4_spec h.build).publicChannel

private theorem SphincsCtx.keccakChannels (h : SphincsCtx c pi w) : c.keccakChannels = kch :=
  (buildSphincs4_spec h.build).keccakChannels

private theorem SphincsCtx.flushes (h : SphincsCtx c pi w) :
    tableFlushes .push c w =
      (List.range 768).flatMap (fun z ↦ sphincsChainsPushes z (w.cell 0 z)) ++
      ((List.range 48).flatMap (fun _ ↦ ([] : List Tuple)) ++
      ((List.range 8).flatMap (fun _ ↦ ([] : List Tuple)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsSigPushes z (w.cell 3 z)) ++
      ((List.range 96).flatMap (fun z ↦ sphincsForsPushes z (w.cell 4 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPushes 0 8 z (w.cell 5 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPushes 1 8 z (w.cell 6 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPushes 2 10 z (w.cell 7 z)) ++
      ((List.range 2).flatMap (fun z ↦ sphincsClaimsPushes z (w.cell 8 z)) ++
      (List.range 1).flatMap (fun _ ↦ ([] : List Tuple)))))))))) ∧
    tableFlushes .pull c w =
      (List.range 768).flatMap (fun z ↦ sphincsChainsPulls z (w.cell 0 z)) ++
      ((List.range 48).flatMap (fun z ↦ sphincsLeafPulls z (w.cell 1 z)) ++
      ((List.range 8).flatMap (fun z ↦ sphincsForsKeyPulls z (w.cell 2 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsSigPulls z (w.cell 3 z)) ++
      ((List.range 96).flatMap (fun z ↦ sphincsForsPulls z (w.cell 4 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPulls 0 8 z (w.cell 5 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPulls 1 8 z (w.cell 6 z)) ++
      ((List.range 4).flatMap (fun z ↦ sphincsLayerPulls 2 10 z (w.cell 7 z)) ++
      ((List.range 2).flatMap (fun z ↦ sphincsClaimsPulls z (w.cell 8 z)) ++
      (List.range 1).flatMap (fun _ ↦ sphincsStmtPulls (w.cell 9 0)))))))))) ∧
    (∀ z < 768, SphincsChainsRow (w.cell 0 z)) ∧
    (∀ z < 48, SphincsLeafRow z (w.cell 1 z)) ∧
    (∀ z < 8, SphincsForsKeyRow z (w.cell 2 z)) ∧
    (∀ z < 4, SphincsSigRow (w.cell 3 z)) ∧
    (∀ z < 96, SphincsForsRow (w.cell 4 z)) ∧
    (∀ l < 3, ∀ z < 4, SphincsLayerRow (layerH l) (w.cell (5 + l) z)) ∧
    (∀ z < 2, SphincsClaimsRow z (w.cell 8 z)) := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, hT,
    ⟨r0, l0, c0⟩, ⟨r1, l1, c1⟩, ⟨r2, l2, c2⟩, ⟨r3, l3, c3⟩, ⟨r4, l4, c4⟩,
    ⟨r5, l5, c5⟩, ⟨r6, l6, c6⟩, ⟨r7, l7, c7⟩, ⟨r8, l8, c8⟩, ⟨r9, l9, c9⟩⟩ :=
      (buildSphincs4_spec h.build).tables
  have k0 := fun z (hz : z < 768) ↦
    c0 z hz _ (rowOk_of_getElem? h.sat (t := 0) (by rw [hT]; rfl) (by rw [l0]; omega))
  have k1 := fun z (hz : z < 48) ↦
    c1 z hz _ (rowOk_of_getElem? h.sat (t := 1) (by rw [hT]; rfl) (by rw [l1]; omega))
  have k2 := fun z (hz : z < 8) ↦
    c2 z hz _ (rowOk_of_getElem? h.sat (t := 2) (by rw [hT]; rfl) (by rw [l2]; omega))
  have k3 := fun z (hz : z < 4) ↦
    c3 z hz _ (rowOk_of_getElem? h.sat (t := 3) (by rw [hT]; rfl) (by rw [l3]; omega))
  have k4 := fun z (hz : z < 96) ↦
    c4 z hz _ (rowOk_of_getElem? h.sat (t := 4) (by rw [hT]; rfl) (by rw [l4]; omega))
  have k5 := fun z (hz : z < 4) ↦
    c5 z hz _ (rowOk_of_getElem? h.sat (t := 5) (by rw [hT]; rfl) (by rw [l5]; omega))
  have k6 := fun z (hz : z < 4) ↦
    c6 z hz _ (rowOk_of_getElem? h.sat (t := 6) (by rw [hT]; rfl) (by rw [l6]; omega))
  have k7 := fun z (hz : z < 4) ↦
    c7 z hz _ (rowOk_of_getElem? h.sat (t := 7) (by rw [hT]; rfl) (by rw [l7]; omega))
  have k8 := fun z (hz : z < 2) ↦
    c8 z hz _ (rowOk_of_getElem? h.sat (t := 8) (by rw [hT]; rfl) (by rw [l8]; omega))
  have k9 : ∀ z < 1, rowFlushes .push t9 (w.cell 9 z) = [] ∧
      rowFlushes .pull t9 (w.cell 9 z) = sphincsStmtPulls (w.cell 9 0) := by
    intro z hz; obtain rfl : z = 0 := by omega
    exact c9 _ (rowOk_of_getElem? h.sat (t := 9) (by rw [hT]; rfl) (by rw [l9]; exact hz))
  refine ⟨?_, ?_, fun z hz ↦ (k0 z hz).1, fun z hz ↦ (k1 z hz).1, fun z hz ↦ (k2 z hz).1,
    fun z hz ↦ (k3 z hz).1, fun z hz ↦ (k4 z hz).1, ?_, fun z hz ↦ (k8 z hz).1⟩
  · rw [tableFlushes_ten hT,
      flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.1,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.1,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).2.1,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.1,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).2.1,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).2.1,
      flatMap_rows (by rw [r6]; rfl) fun z hz ↦ (k6 z hz).2.1,
      flatMap_rows (by rw [r7]; rfl) fun z hz ↦ (k7 z hz).2.1,
      flatMap_rows (by rw [r8]; rfl) fun z hz ↦ (k8 z hz).2.1,
      flatMap_rows (by rw [r9]; rfl) fun z hz ↦ (k9 z hz).1]
  · rw [tableFlushes_ten hT,
      flatMap_rows (by rw [r0]; rfl) fun z hz ↦ (k0 z hz).2.2,
      flatMap_rows (by rw [r1]; rfl) fun z hz ↦ (k1 z hz).2.2,
      flatMap_rows (by rw [r2]; rfl) fun z hz ↦ (k2 z hz).2.2,
      flatMap_rows (by rw [r3]; rfl) fun z hz ↦ (k3 z hz).2.2,
      flatMap_rows (by rw [r4]; rfl) fun z hz ↦ (k4 z hz).2.2,
      flatMap_rows (by rw [r5]; rfl) fun z hz ↦ (k5 z hz).2.2,
      flatMap_rows (by rw [r6]; rfl) fun z hz ↦ (k6 z hz).2.2,
      flatMap_rows (by rw [r7]; rfl) fun z hz ↦ (k7 z hz).2.2,
      flatMap_rows (by rw [r8]; rfl) fun z hz ↦ (k8 z hz).2.2,
      flatMap_rows (by rw [r9]; rfl) fun z hz ↦ (k9 z hz).2]
  · intro l hl z hz
    interval_cases l
    · exact (k5 z hz).1
    · exact (k6 z hz).1
    · exact (k7 z hz).1

private theorem SphincsCtx.mem_tablePushes (h : SphincsCtx c pi w) {u : Tuple} :
    u ∈ tableFlushes .push c w ↔
      (∃ z < 768, u ∈ sphincsChainsPushes z (w.cell 0 z)) ∨
      (∃ z < 4, u ∈ sphincsSigPushes z (w.cell 3 z)) ∨
      (∃ z < 96, u ∈ sphincsForsPushes z (w.cell 4 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 0 8 z (w.cell 5 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 1 8 z (w.cell 6 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 2 10 z (w.cell 7 z)) ∨
      (∃ z < 2, u ∈ sphincsClaimsPushes z (w.cell 8 z)) := by
  rw [h.flushes.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.not_mem_nil, and_false,
    exists_false, false_or, or_false]

private theorem SphincsCtx.mem_pushes (h : SphincsCtx c pi w) {u : Tuple} :
    u ∈ pushes c pi w ↔
      u = publicTuple c pi ∨
      (∃ z < 768, u ∈ sphincsChainsPushes z (w.cell 0 z)) ∨
      (∃ z < 4, u ∈ sphincsSigPushes z (w.cell 3 z)) ∨
      (∃ z < 96, u ∈ sphincsForsPushes z (w.cell 4 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 0 8 z (w.cell 5 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 1 8 z (w.cell 6 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPushes 2 10 z (w.cell 7 z)) ∨
      (∃ z < 2, u ∈ sphincsClaimsPushes z (w.cell 8 z)) ∨
      u ∈ keccakFlushes c w := by
  rw [LeanCircuitFormal.mem_pushes, h.mem_tablePushes]
  simp only [or_assoc]

private theorem SphincsCtx.mem_pulls (h : SphincsCtx c pi w) {u : Tuple} :
    u ∈ pulls c w ↔
      (∃ z < 768, u ∈ sphincsChainsPulls z (w.cell 0 z)) ∨
      (∃ z < 48, u ∈ sphincsLeafPulls z (w.cell 1 z)) ∨
      (∃ z < 8, u ∈ sphincsForsKeyPulls z (w.cell 2 z)) ∨
      (∃ z < 4, u ∈ sphincsSigPulls z (w.cell 3 z)) ∨
      (∃ z < 96, u ∈ sphincsForsPulls z (w.cell 4 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPulls 0 8 z (w.cell 5 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPulls 1 8 z (w.cell 6 z)) ∨
      (∃ z < 4, u ∈ sphincsLayerPulls 2 10 z (w.cell 7 z)) ∨
      (∃ z < 2, u ∈ sphincsClaimsPulls z (w.cell 8 z)) ∨
      u ∈ sphincsStmtPulls (w.cell 9 0) := by
  rw [LeanCircuitFormal.mem_pulls, h.flushes.2.1]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, Nat.lt_one_iff, exists_eq_left]

private theorem SphincsCtx.pull_chains (h : SphincsCtx c pi w) {z : Nat} (hz : z < 768) {u : Tuple}
    (hu : u ∈ sphincsChainsPulls z (w.cell 0 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inl ⟨z, hz, hu⟩)

private theorem SphincsCtx.pull_leaf (h : SphincsCtx c pi w) {z : Nat} (hz : z < 48) {u : Tuple}
    (hu : u ∈ sphincsLeafPulls z (w.cell 1 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inl ⟨z, hz, hu⟩))

private theorem SphincsCtx.pull_forsKey (h : SphincsCtx c pi w) {z : Nat} (hz : z < 8) {u : Tuple}
    (hu : u ∈ sphincsForsKeyPulls z (w.cell 2 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inl ⟨z, hz, hu⟩)))

private theorem SphincsCtx.pull_sig (h : SphincsCtx c pi w) {z : Nat} (hz : z < 4) {u : Tuple}
    (hu : u ∈ sphincsSigPulls z (w.cell 3 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩))))

private theorem SphincsCtx.pull_fors (h : SphincsCtx c pi w) {z : Nat} (hz : z < 96) {u : Tuple}
    (hu : u ∈ sphincsForsPulls z (w.cell 4 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩)))))

private theorem SphincsCtx.pull_layer (h : SphincsCtx c pi w) {l z : Nat} (hl : l < 3) (hz : z < 4)
    {u : Tuple} (hu : u ∈ sphincsLayerPulls l (layerH l) z (w.cell (5 + l) z)) : u ∈ pulls c w := by
  interval_cases l
  · exact h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩))))))
  · exact h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩)))))))
  · exact h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩))))))))

private theorem SphincsCtx.pull_claims (h : SphincsCtx c pi w) {z : Nat} (hz : z < 2) {u : Tuple}
    (hu : u ∈ sphincsClaimsPulls z (w.cell 8 z)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, hz, hu⟩)))))))))

private theorem SphincsCtx.pull_stmt (h : SphincsCtx c pi w) {u : Tuple}
    (hu : u ∈ sphincsStmtPulls (w.cell 9 0)) : u ∈ pulls c w :=
  h.mem_pulls.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hu)))))))))

/-! ### Push membership characterizations -/

private theorem mem_chainsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ sphincsChainsPushes z r ↔
      u = tupleOf [word (chanId 18), gp (z + z / 64 + 1),
        r 16 * gDigitK (r 5) (r 6) (r 7), sphincsAccLowK z r, sphincsAccHighK z r,
        r 0, r 1, r 2, r 3, r 4] ∨
      u = tupleOf [word (chanId 19), gp z, r 14, r 15] := by
  simp [sphincsChainsPushes]

private theorem mem_sigPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ sphincsSigPushes z r ↔
      (∃ tree < 24,
        u = tupleOf [word forsKeyCh4, gp (tree + 24 * z), r 0, r 1, sigTreeLane r 0,
          sigKeyPairLane r 0 + word (typeLane FORS_TREE), word tree.toUInt64] ∨
        u = tupleOf ([word forsBitsCh4, gp (tree + 24 * z)] ++
          (List.range 10).map fun j ↦ sigDigestBit r (10 * tree + 9 - j))) ∨
      u = tupleOf [word (chanId 21), gp z, r 0, r 1, sigTreeLane r 0,
        sigKeyPairLane r 0 + word (typeLane FORS_ROOTS)] ∨
      (∃ l < 3, u = tupleOf ([word (keyCh4 l), gp z, r 0, r 1, sigTreeLane r l, sigKeyPairLane r l] ++
        (List.range (layerH l)).map fun j ↦ sigIndexBit r (layerLow l + j))) := by
  simp only [sphincsSigPushes, FORS_TREES, FORS_HEIGHT, LAYERS, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, eq_comm, or_assoc]

private theorem mem_forsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ sphincsForsPushes z r ↔ u = tupleOf [word rootCh4, gp z, r 61, r 62] := by
  simp [sphincsForsPushes]

private theorem mem_layerPushes {l h z : Nat} {r : Row} {u : Tuple} :
    u ∈ sphincsLayerPushes l h z r ↔
      u = tupleOf [word (chanId 18), gp (65 * l + 195 * z), 1, 0, 0,
        r 0, r 1, word (l.toUInt64 <<< 24), r 2, r 3 + word (typeLane WOTS_HASH)] ∨
      u = tupleOf [word (chanId 20), gp (l + 3 * z),
        r 0, r 1, word (l.toUInt64 <<< 24), r 2, r 3 + word (typeLane WOTS_PK)] ∨
      u = tupleOf [word (nextCh4 l), gp z, layerCur0 h r h, layerCur1 h r h] := by
  simp [sphincsLayerPushes]

private theorem mem_claimsPushes {z : Nat} {r : Row} {u : Tuple} :
    u ∈ sphincsClaimsPushes z r ↔
      (z = 0 ∧ u = tupleOf [word (chanId 22), gp 1, r 17, r 18, r 19, r 20, r 21, r 22, r 23]) ∨
      (z = 0 ∧ u = tupleOf [word claimCh4, gp 0, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]) ∨
      (z = 0 ∧ u = tupleOf [word claimCh4, gp 1, r 8, r 9, r 10, r 11, r 12, r 13, r 14, r 15]) ∨
      (z = 0 ∧ u = tupleOf [word claimCh4, gp 2, r 16, r 17, r 18, r 19, r 20, r 21, r 22, r 23]) ∨
      (z = 1 ∧ u = tupleOf [word claimCh4, gp 3, r 7, r 8, r 9, r 10, r 11, r 12, r 13, r 14]) := by
  simp only [sphincsClaimsPushes, List.mem_append, mem_gated, ind_eq_one, List.mem_singleton, or_assoc]

/-! ### Keccak discipline -/

private theorem reqs_gated_nil {g : K} {l : List Tuple} (h : reqs l = []) :
    reqs (gated g l) = [] :=
  List.eq_nil_of_sublist_nil (h ▸ reqs_gated g l)

private theorem reqs_kout16 (req v0 v1 : K) (l : List Tuple) :
    reqs (kout16 req v0 v1 :: l) = reqs l := reqs_kout0 _ _ _

private theorem reqs_koutWide (req : K) (O : Nat → K) : reqs (koutWide req O) = [] := by
  rw [koutWide, reqs_kout0, reqs_kout1, reqs_nil]

private theorem reqs_koutFull (req : K) (O : Nat → K) : reqs (koutFull req O) = [] := by
  rw [koutFull, reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil]

private theorem reqs_chainsPulls (z : Nat) (r : Row) :
    reqs (sphincsChainsPulls z r) <+ (List.range 3).map fun s ↦ gp (1181 + 3 * z + s) := by
  rw [sphincsChainsPulls, reqs_chan (n := 18) (by decide) (by decide), reqs_flatMap]
  have hsub : ∀ s, reqs (gated (r (5 + s))
      (kin (gp (1181 + s + 3 * z)) (oneBlockLanes (sphincsChainMsg r z s)) ++
        [kout16 (gp (1181 + s + 3 * z)) (r (8 + 2 * (s + 1))) (r (9 + 2 * (s + 1)))])) <+
      [gp (1181 + 3 * z + s)] := fun s ↦ by
    refine (reqs_gated _ _).trans ?_
    rw [reqs_append, reqs_kin, reqs_kout16, reqs_nil, List.append_nil,
      show 1181 + s + 3 * z = 1181 + 3 * z + s by omega]
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil]
  exact (hsub 0).append ((hsub 1).append (hsub 2))

private theorem reqs_leafPulls (z : Nat) (r : Row) :
    reqs (sphincsLeafPulls z r) = (List.range 2).map fun s ↦ gp (3485 + 2 * z + s) := by
  have hitems : reqs ((List.range 17).flatMap fun k ↦
      match leafItemAt (z % 4) k with
      | some i => [tupleOf [word (chanId 19), gp (64 * (z / 4) + (i ^^^ 60)), r (2 * k), r (2 * k + 1)]]
      | none => []) = [] := by
    apply reqs_eq_nil
    intro u hu
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hu
    cases h : leafItemAt (z % 4) k with
    | none => simp [h] at hk
    | some i =>
      simp only [h, List.mem_singleton] at hk
      rw [hk]
      exact chanId_ne_in0 (n := 19) (by decide) (by decide)
  have hgate : reqs (gated (ind (z % 4 = 0))
      [tupleOf [word (chanId 20), gp (z / 4), r 0, r 1, r 2, r 3, r 4]]) = [] :=
    reqs_gated_nil (by rw [reqs_chan (n := 20) (by decide) (by decide), reqs_nil])
  rw [sphincsLeafPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append, hgate]
  erw [hitems]
  rw [reqs_kin, reqs_koutFull, reqs_kin, reqs_gated_nil (reqs_koutFull _ _)]
  simp only [List.nil_append, List.append_nil, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.cons_append, Nat.add_zero]
  rw [show 3486 + 2 * z = 3485 + 2 * z + 1 by omega]

private theorem reqs_forsKeyPulls (z : Nat) (r : Row) :
    reqs (sphincsForsKeyPulls z r) = (List.range 2).map fun s ↦ gp (3581 + 2 * z + s) := by
  have hitems : reqs ((List.range 17).flatMap fun k ↦
      match forsKeyItemAt (z % 2) k with
      | some i => [tupleOf [word rootCh4, gp (24 * (z / 2) + i), r (2 * k), r (2 * k + 1)]]
      | none => []) = [] := by
    apply reqs_eq_nil
    intro u hu
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hu
    cases h : forsKeyItemAt (z % 2) k with
    | none => simp [h] at hk
    | some i =>
      simp only [h, List.mem_singleton] at hk
      rw [hk]
      exact chanId_ne_in0 (n := 10) (by decide) (by decide)
  have hgate : reqs (gated (ind (z % 2 = 0))
      [tupleOf [word (chanId 21), gp (z / 2), r 0, r 1, r 3, r 4]]) = [] :=
    reqs_gated_nil (by rw [reqs_chan (n := 21) (by decide) (by decide), reqs_nil])
  rw [sphincsForsKeyPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append, hgate]
  erw [hitems]
  rw [reqs_kin, reqs_koutFull, reqs_kin, reqs_gated_nil (reqs_koutFull _ _)]
  simp only [List.nil_append, List.append_nil, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.cons_append, Nat.add_zero]
  rw [show 3582 + 2 * z = 3581 + 2 * z + 1 by omega]

private theorem reqs_sigPulls (z : Nat) (r : Row) :
    reqs (sphincsSigPulls z r) = (List.range 2).map fun s ↦ gp (1 + 2 * z + s) := by
  rw [sphincsSigPulls, reqs_append, reqs_append, reqs_append, reqs_append,
    reqs_chan (n := 7) (by decide) (by decide), reqs_nil, reqs_kin, reqs_koutWide, reqs_kin,
    reqs_kout16, reqs_chan (n := 11) (by decide) (by decide), reqs_nil]
  simp only [List.nil_append, List.append_nil, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.cons_append, Nat.add_zero]
  rw [show 2 + 2 * z = 1 + 2 * z + 1 by omega]

private theorem flatMap_singleton_eq_map {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun x ↦ [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem reqs_forsPulls (z : Nat) (r : Row) :
    reqs (sphincsForsPulls z r) = (List.range 11).map fun s ↦ gp (9 + 11 * z + s) := by
  have hnodes : reqs ((List.range 10).flatMap fun j ↦
      kin (gp (10 + j + 11 * z)) (oneBlockLanes (forsNodeMsg r j)) ++
        [kout16 (gp (10 + j + 11 * z)) (r (43 + 2 * j)) (r (44 + 2 * j))]) =
      (List.range 10).map fun j ↦ gp (9 + 11 * z + (j + 1)) := by
    rw [reqs_flatMap]
    trans ((List.range 10).flatMap fun j ↦ [gp (9 + 11 * z + (j + 1))])
    · refine List.flatMap_congr fun j _ ↦ ?_
      rw [reqs_append, reqs_kin, reqs_kout16, reqs_nil, List.append_nil,
        show 10 + j + 11 * z = 9 + 11 * z + (j + 1) by omega]
    · exact flatMap_singleton_eq_map _ _
  rw [sphincsForsPulls, reqs_append, reqs_append, reqs_append,
    reqs_chan (n := 8) (by decide) (by decide), List.cons_append,
    reqs_chan (n := 9) (by decide) (by decide), reqs_nil,
    reqs_kin, reqs_kout16, reqs_nil, hnodes]
  rw [show List.range 11 = 0 :: (List.range 10).map (· + 1) by decide]
  simp only [List.nil_append, List.cons_append, List.map_cons, List.map_map, Function.comp_def,
    Nat.add_zero]

private theorem reqs_layerPulls {l : Nat} (hl : l < 3) (z : Nat) (r : Row) :
    reqs (sphincsLayerPulls l (layerH l) z r) =
      gp (reqEnc4 l + z) :: (List.range (layerH l)).map fun j ↦ gp (pathReq4 l + layerH l * z + j) := by
  have hkey : reqs [tupleOf ([word (keyCh4 l), gp z, r 0, r 1, r 2, r 3] ++
      (List.range (layerH l)).map fun b ↦ r (4 + b))] = [] := by
    rw [List.cons_append]
    interval_cases l <;> simp only [keyCh4]
    · rw [reqs_chan (n := 12) (by decide) (by decide), reqs_nil]
    · rw [reqs_chan (n := 13) (by decide) (by decide), reqs_nil]
    · rw [reqs_chan (n := 14) (by decide) (by decide), reqs_nil]
  have hmsg : reqs (if l = 0 then [kout16 (gp (3584 + 4 * z)) (r (4 + layerH l)) (r (5 + layerH l))]
      else [tupleOf [word (msgCh4 l), gp z, r (4 + layerH l), r (5 + layerH l)]]) = [] := by
    interval_cases l
    · simp only [↓reduceIte]; rw [reqs_kout16, reqs_nil]
    · simp only [Nat.one_ne_zero, ↓reduceIte, msgCh4]
      rw [reqs_chan (n := 16) (by decide) (by decide), reqs_nil]
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, msgCh4]
      rw [reqs_chan (n := 17) (by decide) (by decide), reqs_nil]
  have hpath : reqs ((List.range (layerH l)).flatMap fun j ↦
      kin (gp (pathReq4 l + j + layerH l * z)) (oneBlockLanes (layerNodeMsg l (layerH l) r j)) ++
        [kout16 (gp (pathReq4 l + j + layerH l * z)) (r (42 + 3 * layerH l + 2 * j))
          (r (43 + 3 * layerH l + 2 * j))]) =
      (List.range (layerH l)).map fun j ↦ gp (pathReq4 l + layerH l * z + j) := by
    rw [reqs_flatMap]
    trans ((List.range (layerH l)).flatMap fun j ↦ [gp (pathReq4 l + layerH l * z + j)])
    · refine List.flatMap_congr fun j _ ↦ ?_
      rw [reqs_append, reqs_kin, reqs_kout16, reqs_nil, List.append_nil,
        show pathReq4 l + j + layerH l * z = pathReq4 l + layerH l * z + j by omega]
    · exact flatMap_singleton_eq_map _ _
  rw [sphincsLayerPulls, reqs_append, reqs_append, reqs_append, reqs_append,
    hkey, hmsg, reqs_kin, reqs_kout16, reqs_chan (n := 18) (by decide) (by decide),
    reqs_kout16, reqs_nil, hpath]
  simp

private theorem reqs_claimsPulls (z : Nat) (r : Row) :
    reqs (sphincsClaimsPulls z r) = (List.range 1).map fun s ↦ gp (3597 + 1 * z + s) := by
  rw [sphincsClaimsPulls, reqs_append, reqs_append,
    reqs_gated_nil (by rw [reqs_chan (n := 22) (by decide) (by decide), reqs_nil]),
    reqs_kin, reqs_gated_nil (reqs_koutFull _ _)]
  simp

private theorem reqs_stmtPulls (r : Row) :
    reqs (sphincsStmtPulls r) = (List.range 1).map fun s ↦ gp (3599 + 1 * 0 + s) := by
  rw [sphincsStmtPulls, show shared16.publicId = chanId 1 from rfl, reqs_append, reqs_append,
    reqs_chan (n := 1) (by decide) (by decide), reqs_koutWide, reqs_kin, reqs_koutWide]
  simp

private theorem SphincsCtx.discipline (h : SphincsCtx c pi w) : KeccakDiscipline c w where
  channels := h.keccakChannels ▸ kch_nodup
  publicChannel := by
    rw [h.keccakChannels, h.publicChannel]
    exact chanId_not_mem_kch (n := 1) (by decide) (by decide)
  tablePushes u hu := by
    rw [h.keccakChannels]
    rcases h.mem_tablePushes.1 hu with ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ |
      ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩
    · rcases mem_chainsPushes.1 hu with rfl | rfl
      · exact chanId_not_mem_kch (n := 18) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 19) (by decide) (by decide)
    · rcases mem_sigPushes.1 hu with ⟨_, -, rfl | rfl⟩ | rfl | ⟨l, hl, rfl⟩
      · exact chanId_not_mem_kch (n := 8) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 9) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 21) (by decide) (by decide)
      · interval_cases l <;> simp only [keyCh4]
        · exact chanId_not_mem_kch (n := 12) (by decide) (by decide)
        · exact chanId_not_mem_kch (n := 13) (by decide) (by decide)
        · exact chanId_not_mem_kch (n := 14) (by decide) (by decide)
    · rw [mem_forsPushes.1 hu]; exact chanId_not_mem_kch (n := 10) (by decide) (by decide)
    · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
      · exact chanId_not_mem_kch (n := 18) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 20) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 16) (by decide) (by decide)
    · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
      · exact chanId_not_mem_kch (n := 18) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 20) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 17) (by decide) (by decide)
    · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
      · exact chanId_not_mem_kch (n := 18) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 20) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 11) (by decide) (by decide)
    · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact chanId_not_mem_kch (n := 22) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)
      · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)
  requests := by
    rw [h.keccakChannels, h.flushes.2.1]
    change (reqs _).Nodup
    simp only [reqs_append, reqs_flatMap]
    -- Helper for each layer table: `[reqEnc + z] ++ [pathReq + h*z .. + h - 1]` maps from a concrete range.
    have hlayerReqs : ∀ (l : Nat) (hl : l < 3) (cell : Nat → Row),
        ((List.range 4).flatMap fun z ↦ reqs (sphincsLayerPulls l (layerH l) z (cell z))) =
        ((List.range 4).flatMap fun z ↦ (reqEnc4 l + z) ::
          (List.range (layerH l)).map fun j ↦ pathReq4 l + layerH l * z + j).map gp := by
      intro l hl cell
      rw [List.map_flatMap]
      refine List.flatMap_congr fun z _ ↦ ?_
      rw [reqs_layerPulls hl, List.map_cons, List.map_map]
      rfl
    have hsub :
        ((List.range 768).flatMap (fun z ↦ reqs (sphincsChainsPulls z (w.cell 0 z))) ++
        ((List.range 48).flatMap (fun z ↦ reqs (sphincsLeafPulls z (w.cell 1 z))) ++
        ((List.range 8).flatMap (fun z ↦ reqs (sphincsForsKeyPulls z (w.cell 2 z))) ++
        ((List.range 4).flatMap (fun z ↦ reqs (sphincsSigPulls z (w.cell 3 z))) ++
        ((List.range 96).flatMap (fun z ↦ reqs (sphincsForsPulls z (w.cell 4 z))) ++
        ((List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 0 8 z (w.cell 5 z))) ++
        ((List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 1 8 z (w.cell 6 z))) ++
        ((List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 2 10 z (w.cell 7 z))) ++
        ((List.range 2).flatMap (fun z ↦ reqs (sphincsClaimsPulls z (w.cell 8 z))) ++
        (List.range 1).flatMap (fun _ ↦ reqs (sphincsStmtPulls (w.cell 9 0)))))))))))) <+
        ((List.range' 1181 (3 * 768) ++
          (List.range' 3485 (2 * 48) ++
          (List.range' 3581 (2 * 8) ++
          (List.range' 1 (2 * 4) ++
          (List.range' 9 (11 * 96) ++
          (((List.range 4).flatMap fun z ↦ (reqEnc4 0 + z) :: (List.range 8).map fun j ↦ pathReq4 0 + 8 * z + j) ++
          (((List.range 4).flatMap fun z ↦ (reqEnc4 1 + z) :: (List.range 8).map fun j ↦ pathReq4 1 + 8 * z + j) ++
          (((List.range 4).flatMap fun z ↦ (reqEnc4 2 + z) :: (List.range 10).map fun j ↦ pathReq4 2 + 10 * z + j) ++
          (List.range' 3597 (1 * 2) ++
          List.range' 3599 (1 * 1)))))))))).map gp) := by
      have h5 : (List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 0 8 z (w.cell 5 z))) <+
          ((List.range 4).flatMap fun z ↦ (reqEnc4 0 + z) :: (List.range 8).map fun j ↦ pathReq4 0 + 8 * z + j).map gp := by
        erw [hlayerReqs 0 (by decide) (w.cell 5)]; exact List.Sublist.refl _
      have h6 : (List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 1 8 z (w.cell 6 z))) <+
          ((List.range 4).flatMap fun z ↦ (reqEnc4 1 + z) :: (List.range 8).map fun j ↦ pathReq4 1 + 8 * z + j).map gp := by
        erw [hlayerReqs 1 (by decide) (w.cell 6)]; exact List.Sublist.refl _
      have h7 : (List.range 4).flatMap (fun z ↦ reqs (sphincsLayerPulls 2 10 z (w.cell 7 z))) <+
          ((List.range 4).flatMap fun z ↦ (reqEnc4 2 + z) :: (List.range 10).map fun j ↦ pathReq4 2 + 10 * z + j).map gp := by
        erw [hlayerReqs 2 (by decide) (w.cell 7)]; exact List.Sublist.refl _
      simp only [List.map_append]
      exact
        (block_sublist 1181 3 768 (fun z ↦ reqs (sphincsChainsPulls z (w.cell 0 z)))
          fun z _ ↦ reqs_chainsPulls z (w.cell 0 z)).append <|
        (block_sublist 3485 2 48 (fun z ↦ reqs (sphincsLeafPulls z (w.cell 1 z)))
          fun z _ ↦ by simp [reqs_leafPulls]).append <|
        (block_sublist 3581 2 8 (fun z ↦ reqs (sphincsForsKeyPulls z (w.cell 2 z)))
          fun z _ ↦ by simp [reqs_forsKeyPulls]).append <|
        (block_sublist 1 2 4 (fun z ↦ reqs (sphincsSigPulls z (w.cell 3 z)))
          fun z _ ↦ by simp [reqs_sigPulls]).append <|
        (block_sublist 9 11 96 (fun z ↦ reqs (sphincsForsPulls z (w.cell 4 z)))
          fun z _ ↦ by simp [reqs_forsPulls]).append <|
        h5.append <| h6.append <| h7.append <|
        (block_sublist 3597 1 2 (fun z ↦ reqs (sphincsClaimsPulls z (w.cell 8 z)))
          fun z _ ↦ by simp [reqs_claimsPulls]).append <|
        block_sublist 3599 1 1 (fun _ ↦ reqs (sphincsStmtPulls (w.cell 9 0)))
          fun z hz ↦ by obtain rfl : z = 0 := (by omega); simp [reqs_stmtPulls]
    refine List.Nodup.sublist hsub ?_
    -- Split the 3 concrete small layer lists (length 36 + 36 + 44 = 116) via `decide` on bounds & nodup!
    have hL0_nodup : ((List.range 4).flatMap fun z ↦
        (reqEnc4 0 + z) :: (List.range 8).map fun j ↦ pathReq4 0 + 8 * z + j).Nodup := by decide
    have hL1_nodup : ((List.range 4).flatMap fun z ↦
        (reqEnc4 1 + z) :: (List.range 8).map fun j ↦ pathReq4 1 + 8 * z + j).Nodup := by decide
    have hL2_nodup : ((List.range 4).flatMap fun z ↦
        (reqEnc4 2 + z) :: (List.range 10).map fun j ↦ pathReq4 2 + 10 * z + j).Nodup := by decide
    have hL0_mem : ∀ x, x ∈ ((List.range 4).flatMap fun z ↦
        (reqEnc4 0 + z) :: (List.range 8).map fun j ↦ pathReq4 0 + 8 * z + j) →
        (1065 ≤ x ∧ x < 1069) ∨ (1077 ≤ x ∧ x < 1109) := by
      intro x hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map, reqEnc4, pathReq4] at hx
      obtain ⟨z, hz, rfl | ⟨j, hj, rfl⟩⟩ := hx <;> omega
    have hL1_mem : ∀ x, x ∈ ((List.range 4).flatMap fun z ↦
        (reqEnc4 1 + z) :: (List.range 8).map fun j ↦ pathReq4 1 + 8 * z + j) →
        (1069 ≤ x ∧ x < 1073) ∨ (1109 ≤ x ∧ x < 1141) := by
      intro x hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map, reqEnc4, pathReq4] at hx
      obtain ⟨z, hz, rfl | ⟨j, hj, rfl⟩⟩ := hx <;> omega
    have hL2_mem : ∀ x, x ∈ ((List.range 4).flatMap fun z ↦
        (reqEnc4 2 + z) :: (List.range 10).map fun j ↦ pathReq4 2 + 10 * z + j) →
        (1073 ≤ x ∧ x < 1077) ∨ (1141 ≤ x ∧ x < 1181) := by
      intro x hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map, reqEnc4, pathReq4] at hx
      obtain ⟨z, hz, rfl | ⟨j, hj, rfl⟩⟩ := hx <;> omega
    refine List.Nodup.map_on (fun x hx y hy hxy ↦ gpow_inj ?_ ?_ hxy) ?_
    · simp only [List.mem_append, List.mem_range'_1] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := hL0_mem x hx; omega
      · have := hL1_mem x hx; omega
      · have := hL2_mem x hx; omega
      · omega
      · omega
    · simp only [List.mem_append, List.mem_range'_1] at hy
      rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := hL0_mem y hy; omega
      · have := hL1_mem y hy; omega
      · have := hL2_mem y hy; omega
      · omega
      · omega
    · simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
      refine ⟨List.nodup_range', ⟨List.nodup_range', ⟨List.nodup_range', ⟨List.nodup_range',
        ⟨List.nodup_range', ⟨hL0_nodup, ⟨hL1_nodup, ⟨hL2_nodup, ⟨List.nodup_range', List.nodup_range',
          fun a ha b hb ↦ by omega⟩,
          fun a ha b hb ↦ by have := hL2_mem a ha; rcases hb with hb | hb <;> omega⟩,
          fun a ha b hb ↦ by
            have := hL1_mem a ha
            rcases hb with hb | hb | hb
            · have := hL2_mem b hb; omega
            · omega
            · omega⟩,
          fun a ha b hb ↦ by
            have := hL0_mem a ha
            rcases hb with hb | hb | hb | hb
            · have := hL1_mem b hb; omega
            · have := hL2_mem b hb; omega
            · omega
            · omega⟩,
        fun a ha b hb ↦ by
          rcases hb with hb | hb | hb | hb | hb
          · have := hL0_mem b hb; omega
          · have := hL1_mem b hb; omega
          · have := hL2_mem b hb; omega
          · omega
          · omega⟩,
        fun a ha b hb ↦ by
          rcases hb with hb | hb | hb | hb | hb | hb
          · omega
          · have := hL0_mem b hb; omega
          · have := hL1_mem b hb; omega
          · have := hL2_mem b hb; omega
          · omega
          · omega⟩,
        fun a ha b hb ↦ by
          rcases hb with hb | hb | hb | hb | hb | hb | hb
          · omega
          · omega
          · have := hL0_mem b hb; omega
          · have := hL1_mem b hb; omega
          · have := hL2_mem b hb; omega
          · omega
          · omega⟩,
        fun a ha b hb ↦ by
          rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
          · omega
          · omega
          · omega
          · have := hL0_mem b hb; omega
          · have := hL1_mem b hb; omega
          · have := hL2_mem b hb; omega
          · omega
          · omega⟩,
        fun a ha b hb ↦ by
          rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
          · omega
          · omega
          · omega
          · omega
          · have := hL0_mem b hb; omega
          · have := hL1_mem b hb; omega
          · have := hL2_mem b hb; omega
          · omega
          · omega⟩

/-! ### Channel push classification and distinct keys -/

private theorem SphincsCtx.keccak_chan (h : SphincsCtx c pi w) {u : Tuple} (hu : u ∈ keccakFlushes c w) :
    ∃ m : UInt64, 2 ≤ m.toNat ∧ m.toNat ≤ 6 ∧ u 0 = word (chanId m) := by
  obtain ⟨z, -, hz⟩ := mem_keccakFlushes.1 hu
  rw [h.keccakChannels] at hz
  rcases mem_keccakRowFlushes.1 hz with rfl | rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [⟨2, by decide, by decide, rfl⟩, ⟨3, by decide, by decide, rfl⟩,
    ⟨4, by decide, by decide, rfl⟩, ⟨5, by decide, by decide, rfl⟩, ⟨6, by decide, by decide, rfl⟩]

private theorem SphincsCtx.push_table (h : SphincsCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    {n : UInt64} (h0 : u 0 = word (chanId n)) (h7 : 7 ≤ n.toNat) (h32 : n.toNat < 32) :
    (∃ z < 768, u ∈ sphincsChainsPushes z (w.cell 0 z)) ∨
    (∃ z < 4, u ∈ sphincsSigPushes z (w.cell 3 z)) ∨
    (∃ z < 96, u ∈ sphincsForsPushes z (w.cell 4 z)) ∨
    (∃ z < 4, u ∈ sphincsLayerPushes 0 8 z (w.cell 5 z)) ∨
    (∃ z < 4, u ∈ sphincsLayerPushes 1 8 z (w.cell 6 z)) ∨
    (∃ z < 4, u ∈ sphincsLayerPushes 2 10 z (w.cell 7 z)) ∨
    (∃ z < 2, u ∈ sphincsClaimsPushes z (w.cell 8 z)) := by
  rcases h.mem_pushes.1 hu with rfl | hu | hu | hu | hu | hu | hu | hu | hu
  · refine absurd h0 ?_
    change word c.publicChannel ≠ _
    rw [h.publicChannel]
    exact chanId_ne32 (by decide) h32 (by simp; omega)
  · exact .inl hu
  · exact .inr (.inl hu)
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr (.inl hu)))
  · exact .inr (.inr (.inr (.inr (.inl hu))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hu)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hu)))))
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne32 (by omega) h32 (by omega))

set_option hygiene false in
local macro "sp_absurd" : tactic => `(tactic|
  (simp only [tupleOf_cons_zero, List.cons_append] at h0
   exact absurd h0 (chanId_ne32 (by decide) (by decide) (by decide))))

/-- Eliminate all non-matching tables on a channel push `u 0 = word (chanId n)`. -/
private theorem SphincsCtx.push_cases (h : SphincsCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    {n : UInt64} (h0 : u 0 = word (chanId n)) (h7 : 7 ≤ n.toNat) (h32 : n.toNat < 32) :
    (n = 18 ∧ (∃ z < 768, u = tupleOf [word (chanId 18), gp (z + z / 64 + 1),
        w.cell 0 z 16 * gDigitK (w.cell 0 z 5) (w.cell 0 z 6) (w.cell 0 z 7),
        sphincsAccLowK z (w.cell 0 z), sphincsAccHighK z (w.cell 0 z),
        w.cell 0 z 0, w.cell 0 z 1, w.cell 0 z 2, w.cell 0 z 3, w.cell 0 z 4]) ∨
      n = 18 ∧ (∃ l < 3, ∃ z < 4, u = tupleOf [word (chanId 18), gp (65 * l + 195 * z), 1, 0, 0,
        w.cell (5 + l) z 0, w.cell (5 + l) z 1, word (l.toUInt64 <<< 24),
        w.cell (5 + l) z 2, w.cell (5 + l) z 3 + word (typeLane WOTS_HASH)])) ∨
    (n = 19 ∧ ∃ z < 768, u = tupleOf [word (chanId 19), gp z, w.cell 0 z 14, w.cell 0 z 15]) ∨
    (n = 8 ∧ ∃ z < 4, ∃ tree < 24,
      u = tupleOf [word forsKeyCh4, gp (tree + 24 * z), w.cell 3 z 0, w.cell 3 z 1,
        sigTreeLane (w.cell 3 z) 0, sigKeyPairLane (w.cell 3 z) 0 + word (typeLane FORS_TREE),
        word tree.toUInt64]) ∨
    (n = 9 ∧ ∃ z < 4, ∃ tree < 24,
      u = tupleOf ([word forsBitsCh4, gp (tree + 24 * z)] ++
        (List.range 10).map fun j ↦ sigDigestBit (w.cell 3 z) (10 * tree + 9 - j))) ∨
    (n = 21 ∧ ∃ z < 4, u = tupleOf [word (chanId 21), gp z, w.cell 3 z 0, w.cell 3 z 1,
      sigTreeLane (w.cell 3 z) 0, sigKeyPairLane (w.cell 3 z) 0 + word (typeLane FORS_ROOTS)]) ∨
    (∃ l < 3, n = (12 + l).toUInt64 ∧ ∃ z < 4,
      u = tupleOf ([word (keyCh4 l), gp z, w.cell 3 z 0, w.cell 3 z 1,
        sigTreeLane (w.cell 3 z) l, sigKeyPairLane (w.cell 3 z) l] ++
        (List.range (layerH l)).map fun j ↦ sigIndexBit (w.cell 3 z) (layerLow l + j))) ∨
    (n = 10 ∧ ∃ z < 96, u = tupleOf [word rootCh4, gp z, w.cell 4 z 61, w.cell 4 z 62]) ∨
    (n = 20 ∧ ∃ l < 3, ∃ z < 4, u = tupleOf [word (chanId 20), gp (l + 3 * z),
      w.cell (5 + l) z 0, w.cell (5 + l) z 1, word (l.toUInt64 <<< 24),
      w.cell (5 + l) z 2, w.cell (5 + l) z 3 + word (typeLane WOTS_PK)]) ∨
    (n = 16 ∧ ∃ z < 4, u = tupleOf [word (chanId 16), gp z, layerCur0 8 (w.cell 5 z) 8, layerCur1 8 (w.cell 5 z) 8]) ∨
    (n = 17 ∧ ∃ z < 4, u = tupleOf [word (chanId 17), gp z, layerCur0 8 (w.cell 6 z) 8, layerCur1 8 (w.cell 6 z) 8]) ∨
    (n = 11 ∧ ∃ z < 4, u = tupleOf [word finalCh4, gp z, layerCur0 10 (w.cell 7 z) 10, layerCur1 10 (w.cell 7 z) 10]) ∨
    (n = 22 ∧ u = tupleOf [word (chanId 22), gp 1, w.cell 8 0 17, w.cell 8 0 18, w.cell 8 0 19,
      w.cell 8 0 20, w.cell 8 0 21, w.cell 8 0 22, w.cell 8 0 23]) ∨
    (n = 7 ∧ ∃ s < 4, u = tupleOf (word claimCh4 :: gp s ::
      (List.range 8).map fun k ↦ if s < 3 then w.cell 8 0 (8 * s + k) else w.cell 8 1 (7 + k))) := by
  have heq : ∀ {a : UInt64}, a.toNat < 32 → word (chanId a) = word (chanId n) → n = a := fun ha he ↦
    ((LeanCircuitFormal.Xmss.word_chanId_inj (by omega) (by omega)).1 he).symm
  rcases h.push_table hu h0 h7 h32 with ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ |
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | rfl
    · exact .inl (.inl ⟨heq (by decide) h0, z, hz, rfl⟩)
    · exact .inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩)
  · rcases mem_sigPushes.1 hu with ⟨tree, htree, rfl | rfl⟩ | rfl | ⟨l, hl, rfl⟩
    · exact .inr (.inr (.inl ⟨heq (by decide) h0, z, hz, tree, htree, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, tree, htree, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩))))
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨l, hl, ?_, z, hz, rfl⟩)))))
      interval_cases l
      · exact heq (by decide) h0
      · exact heq (by decide) h0
      · exact heq (by decide) h0
  · rw [mem_forsPushes.1 hu] at h0 ⊢
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩))))))
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
    · exact .inl (.inr ⟨heq (by decide) h0, 0, by decide, z, hz, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, 0, by decide, z, hz, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩))))))))
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
    · exact .inl (.inr ⟨heq (by decide) h0, 1, by decide, z, hz, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, 1, by decide, z, hz, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩)))))))))
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl
    · exact .inl (.inr ⟨heq (by decide) h0, 2, by decide, z, hz, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, 2, by decide, z, hz, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, z, hz, rfl⟩))))))))))
  · rcases mem_claimsPushes.1 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨heq (by decide) h0, rfl⟩)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq (by decide) h0, 0, by decide, rfl⟩)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq (by decide) h0, 1, by decide, rfl⟩)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq (by decide) h0, 2, by decide, rfl⟩)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨heq (by decide) h0, 3, by decide, rfl⟩)))))))))))

private theorem SphincsCtx.push1 (h : SphincsCtx c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 1)) : u = publicTuple c pi := by
  rcases h.mem_pushes.1 hu with rfl | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ |
    ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · rfl
  · rcases mem_chainsPushes.1 hu with rfl | rfl <;> sp_absurd
  · rcases mem_sigPushes.1 hu with ⟨_, -, rfl | rfl⟩ | rfl | ⟨l, hl, rfl⟩
    · sp_absurd
    · sp_absurd
    · sp_absurd
    · interval_cases l <;> simp only [keyCh4] at h0 <;> sp_absurd
  · rw [mem_forsPushes.1 hu] at h0; sp_absurd
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl <;> sp_absurd
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl <;> sp_absurd
  · rcases mem_layerPushes.1 hu with rfl | rfl | rfl <;> sp_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> sp_absurd
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne32 (by omega) (by decide) (by simp; omega))

/-- Every data channel `n ∈ [7..22]` has unique keys among `pushes c pi w`. -/
private theorem SphincsCtx.keys_chan (h : SphincsCtx c pi w) {n : UInt64}
    (h7 : 7 ≤ n.toNat) (h32 : n.toNat < 32) :
    ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w,
      p 0 = word (chanId n) → q 0 = word (chanId n) → p 1 = q 1 → p = q := by
  intro p hp q hq hp0 hq0 h1
  have hp' := h.push_cases hp hp0 h7 h32
  have hq' := h.push_cases hq hq0 h7 h32
  rcases hp' with (⟨rfl, z, hz, rfl⟩ | ⟨rfl, l, hl, z, hz, rfl⟩) | ⟨rfl, z, hz, rfl⟩ |
    ⟨rfl, z, hz, t, ht, rfl⟩ | ⟨rfl, z, hz, t, ht, rfl⟩ | ⟨rfl, z, hz, rfl⟩ |
    ⟨l, hl, rfl, z, hz, rfl⟩ | ⟨rfl, z, hz, rfl⟩ | ⟨rfl, l, hl, z, hz, rfl⟩ |
    ⟨rfl, z, hz, rfl⟩ | ⟨rfl, z, hz, rfl⟩ | ⟨rfl, z, hz, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, s, hs, rfl⟩
  -- n = 18 (chains wire, from table 0)
  · rcases hq' with (⟨-, z', hz', rfl⟩ | ⟨-, l', hl', z', hz', rfl⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨hn, _⟩
    · have he := gp_inj (by omega) (by omega) h1
      have hz'eq : z = z' := by omega
      subst hz'eq; rfl
    · have he := gp_inj (by omega) (by omega) h1; omega
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 18 (chains wire, from layer l)
  · rcases hq' with (⟨-, z', hz', rfl⟩ | ⟨-, l', hl', z', hz', rfl⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨hn, _⟩
    · have he := gp_inj (by omega) (by omega) h1; omega
    · have he := gp_inj (by omega) (by omega) h1
      have : l = l' := by omega
      have : z = z' := by omega
      subst_vars; rfl
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 19 (chains tip)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨-, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 8 (forsKeyCh4)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨-, z', hz', t', ht', rfl⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1
      have : z = z' := by omega
      have : t = t' := by omega
      subst_vars; rfl
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 9 (forsBitsCh4)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, z', hz', t', ht', rfl⟩ |
      ⟨hn, _⟩ | ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1
      have : z = z' := by omega
      have : t = t' := by omega
      subst_vars; rfl
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 21 (forsKey header)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, z', hz', rfl⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals first | cases hn | (interval_cases l' <;> cases hn)
  -- n = 12 + l (keyCh4 l)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · interval_cases l <;> cases hn
    · interval_cases l <;> cases hn
    · interval_cases l <;> cases hn
    · interval_cases l <;> cases hn
    · interval_cases l <;> cases hn
    · interval_cases l <;> cases hn
    · have hll : l = l' := by interval_cases l <;> interval_cases l' <;> first | rfl | cases hn
      subst hll
      have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals (interval_cases l <;> cases hn)
  -- n = 10 (rootCh4)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨-, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals cases hn
  -- n = 20 (leaves header)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨-, l', hl', z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1
      have : l = l' := by omega
      have : z = z' := by omega
      subst_vars; rfl
    all_goals cases hn
  -- n = 16 (msgCh4 1)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals cases hn
  -- n = 17 (msgCh4 2)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals cases hn
  -- n = 11 (finalCh4)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, z', hz', rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl
    all_goals cases hn
  -- n = 22 (claims wire)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, rfl⟩ | ⟨hn, _⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · rfl
    · cases hn
  -- n = 7 (claimCh4)
  · rcases hq' with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ |
      ⟨l', hl', hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨-, s', hs', rfl⟩
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · interval_cases l' <;> cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · have he := gp_inj (by omega) (by omega) h1; subst he; rfl

/-! ### Generic Keccak call extraction -/

private theorem SphincsCtx.kcall (h : SphincsCtx c pi w) {req : K} {I O : Nat → K} {n : Nat}
    (hn : n ≤ 25) (hI : ∀ u ∈ kin req I, u ∈ pulls c w) (h0 : kout0 req O ∈ pulls c w)
    (h1 : 2 < n → kout1 req O ∈ pulls c w) (h2 : 16 < n → kout2 req O ∈ pulls c w) :
    KCall I O n := by
  have out_state : ∀ {u : Tuple} (_ : u ∈ pulls c w) (k : Fin 3) (_ : u 0 = word (outPart kch k).1),
      ∃ s, InPulled c w (u 1) s ∧ u = tupleOf (word (outPart kch k).1 :: u 1 ::
        lanes (keccakF1600 s) (outPart kch k).2.1 (outPart kch k).2.2) := by
    intro u hu k hk
    obtain ⟨s, ha, hb, he⟩ := keccak_out h.sat h.discipline hu k (by rw [h.keccakChannels]; exact hk)
    rw [h.keccakChannels] at ha hb he
    exact ⟨s, ⟨ha, hb⟩, he⟩
  have state_eq : ∀ {s s' : KeccakState}, InPulled c w req s → InPulled c w req s' → s = s' := by
    intro s s' hs hs'
    have e0 := keccak_in_unique h.sat h.discipline hs.1 hs'.1 rfl
      (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
    have e1 := keccak_in_unique h.sat h.discipline hs.2 hs'.2 rfl
      (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
    have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
    have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
    simp only [List.cons.injEq, true_and] at l0 l1
    exact state_eq_of_lanes l0 l1
  have in_lanes : ∀ {s : KeccakState}, InPulled c w req s →
      ∀ l < 25, I l = word (LeanVM.Semantics.Keccak.lane s l) := by
    intro s hs
    have e0 := keccak_in_unique h.sat h.discipline (hI _ List.mem_cons_self) hs.1 rfl
      (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
    have e1 := keccak_in_unique h.sat h.discipline
      (hI _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs.2 rfl
      (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
    have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
    have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
    simp only [List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range,
      Nat.zero_add] at l0 l1
    intro l hl
    by_cases hl14 : l < 14
    · exact l0 l hl14
    · have := l1 (l - 14) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
  obtain ⟨s, hs, e0⟩ := out_state h0 0 rfl
  refine ⟨s, in_lanes hs, fun l hl ↦ ?_⟩
  by_cases h2' : l < 2
  · have l0 := list_eq_of_tupleOf e0 (by simp [outPart]) (by simp)
    simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range,
      Nat.zero_add] at l0
    exact l0.2 l h2'
  · by_cases h16 : l < 16
    · obtain ⟨s', hs', e1⟩ := out_state (h1 (by omega)) 1 rfl
      obtain rfl := state_eq hs hs'
      have l1 := list_eq_of_tupleOf e1 (by simp [outPart]) (by simp)
      simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range] at l1
      simpa [Nat.add_sub_cancel' (by omega : 2 ≤ l)] using l1.2 (l - 2) (by omega)
    · obtain ⟨s', hs', e2⟩ := out_state (h2 (by omega)) 2 rfl
      obtain rfl := state_eq hs hs'
      have l2 := list_eq_of_tupleOf e2 (by simp [outPart]) (by simp)
      simp only [outPart, List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range] at l2
      simpa [Nat.add_sub_cancel' (by omega : 16 ≤ l)] using l2.2 (l - 16) (by omega)

/-! ### Main theorem: `SphincsLinks` from a satisfying witness -/

private theorem SphincsCtx.links (h : SphincsCtx c pi w) : SphincsLinks w.cell pi where
  chainsRow _ hz := h.flushes.2.2.1 _ hz
  leafRow _ hz := h.flushes.2.2.2.1 _ hz
  forsKeyRow _ hz := h.flushes.2.2.2.2.1 _ hz
  sigRow _ hz := h.flushes.2.2.2.2.2.1 _ hz
  forsRow _ hz := h.flushes.2.2.2.2.2.2.1 _ hz
  layerRow l hl s hs := h.flushes.2.2.2.2.2.2.2.1 l hl s hs
  claimsRow _ hz := h.flushes.2.2.2.2.2.2.2.2 _ hz
  claimWire k hk := by
    have hu := h.pull_claims (z := 1) (by decide)
      (mem_append_left _ (mem_append_left _ (mem_gated.2 ⟨ind_eq_one.2 rfl, mem_singleton_self _⟩)))
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, by decide,
      mem_claimsPushes.2 (.inl ⟨rfl, rfl⟩)⟩))))))))
    have he := pull_eq_push h.sat (h.keys_chan (n := 22) (by decide) (by decide)) hu hp rfl rfl rfl
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and] at hl
    interval_cases k <;> tauto
  sigClaim s hs k hk := by
    have hu := h.pull_sig hs (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_singleton_self _)))))
    have hp : tupleOf (word claimCh4 :: gp s ::
        (List.range 8).map fun j ↦ if s < 3 then w.cell 8 0 (8 * s + j) else w.cell 8 1 (7 + j)) ∈
        pushes c pi w := by
      refine h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
      interval_cases s
      · exact ⟨0, by decide, mem_claimsPushes.2 (.inr (.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨0, by decide, mem_claimsPushes.2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
      · exact ⟨0, by decide, mem_claimsPushes.2 (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
      · exact ⟨1, by decide, mem_claimsPushes.2 (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
    have he := pull_eq_push h.sat (h.keys_chan (n := 7) (by decide) (by decide)) hu hp rfl rfl rfl
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and] at hl
    have hk' := congrArg (fun l ↦ l.getD k 0) hl
    interval_cases k <;> simpa [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] using hk'
  forsKeyLink s hs tree htree := by
    have hz : 24 * s + tree < 96 := by omega
    have hu := h.pull_fors hz (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_cons_self))))
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨s, hs,
      mem_sigPushes.2 (.inl ⟨tree, htree, .inl rfl⟩)⟩)))
    have he := pull_eq_push h.sat (h.keys_chan (n := 8) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hl
    exact ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2⟩
  forsBitsLink s hs tree htree j hj := by
    have hz : 24 * s + tree < 96 := by omega
    have hu := h.pull_fors hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_cons_of_mem _ mem_cons_self))))
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨s, hs,
      mem_sigPushes.2 (.inl ⟨tree, htree, .inr rfl⟩)⟩)))
    have he := pull_eq_push h.sat (h.keys_chan (n := 9) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hl
    have := List.map_inj_left.mp hl.2 j (List.mem_range.2 hj)
    exact this
  forsKeyHeader s hs := by
    have hz : 2 * s < 8 := by omega
    have hu := h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_append_left _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩))))))
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨s, hs, mem_sigPushes.2 (.inr (.inl rfl))⟩)))
    have he := pull_eq_push h.sat (h.keys_chan (n := 21) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hl
    exact ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
  forsKeyItem z hz k hk i hi := by
    have hi24 : i < 24 := by
      dsimp only [forsKeyItemAt] at hi
      split_ifs at hi with hcond
      cases hi; omega
    have hmem : tupleOf [word rootCh4, gp (24 * (z / 2) + i), w.cell 2 z (2 * k), w.cell 2 z (2 * k + 1)] ∈
        ((List.range 17).flatMap fun k ↦
          match forsKeyItemAt (z % 2) k with
          | some i => [tupleOf [word rootCh4, gp (24 * (z / 2) + i), w.cell 2 z (2 * k), w.cell 2 z (2 * k + 1)]]
          | none => []) :=
      List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp [hi]⟩
    have hu := h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_append_right _ hmem)))))
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inl ⟨24 * (z / 2) + i, by omega,
      mem_forsPushes.2 rfl⟩))))
    have he := pull_eq_push h.sat (h.keys_chan (n := 10) (by decide) (by decide)) hu hp rfl rfl rfl
    have hl := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hl
    exact ⟨hl.1, hl.2⟩
  layerKeyLink l hl s hs := by
    have hu := h.pull_layer hl hs (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_singleton_self _)))))
    have hp := h.mem_pushes.2 (.inr (.inr (.inl ⟨s, hs,
      mem_sigPushes.2 (.inr (.inr ⟨l, hl, rfl⟩))⟩)))
    have he : tupleOf ([word (keyCh4 l), gp s, w.cell (5 + l) s 0, w.cell (5 + l) s 1,
          w.cell (5 + l) s 2, w.cell (5 + l) s 3] ++
          (List.range (layerH l)).map fun b ↦ w.cell (5 + l) s (4 + b)) =
        tupleOf ([word (keyCh4 l), gp s, w.cell 3 s 0, w.cell 3 s 1,
          sigTreeLane (w.cell 3 s) l, sigKeyPairLane (w.cell 3 s) l] ++
          (List.range (layerH l)).map fun j ↦ sigIndexBit (w.cell 3 s) (layerLow l + j)) := by
      interval_cases l
      · exact pull_eq_push h.sat (h.keys_chan (n := 12) (by decide) (by decide)) hu hp rfl rfl rfl
      · exact pull_eq_push h.sat (h.keys_chan (n := 13) (by decide) (by decide)) hu hp rfl rfl rfl
      · exact pull_eq_push h.sat (h.keys_chan (n := 14) (by decide) (by decide)) hu hp rfl rfl rfl
    have hlen16 : 6 + layerH l ≤ 16 := by interval_cases l <;> decide
    have hlist := list_eq_of_tupleOf he (by simp) (by simp; omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hlist
    refine ⟨hlist.1, hlist.2.1, hlist.2.2.1, hlist.2.2.2.1, fun b hb ↦ ?_⟩
    exact List.map_inj_left.mp hlist.2.2.2.2 b (List.mem_range.2 hb)
  layerMsgLink l hl1 hl3 s hs := by
    have hl : l < 3 := hl3
    have hu : tupleOf [word (msgCh4 l), gp s, w.cell (5 + l) s (4 + layerH l),
        w.cell (5 + l) s (5 + layerH l)] ∈ pulls c w :=
      h.pull_layer hl hs (mem_append_left _ (mem_append_left _ (mem_append_left _
        (mem_append_right _ (by simp [show l ≠ 0 by omega])))))
    interval_cases l
    · have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inl ⟨s, hs,
        mem_layerPushes.2 (.inr (.inr rfl))⟩)))))
      have he := pull_eq_push h.sat (h.keys_chan (n := 16) (by decide) (by decide)) hu hp rfl rfl rfl
      have hlist := list_eq_of_tupleOf he (by simp) (by simp)
      simp only [List.cons.injEq, msgCh4, nextCh4, true_and, and_true] at hlist
      exact ⟨hlist.1, hlist.2⟩
    · have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs,
        mem_layerPushes.2 (.inr (.inr rfl))⟩))))))
      have he := pull_eq_push h.sat (h.keys_chan (n := 17) (by decide) (by decide)) hu hp rfl rfl rfl
      have hlist := list_eq_of_tupleOf he (by simp) (by simp)
      simp only [List.cons.injEq, msgCh4, nextCh4, true_and, and_true] at hlist
      exact ⟨hlist.1, hlist.2⟩
  finalLink s hs := by
    have hu := h.pull_sig hs (mem_append_right _ (mem_cons_of_mem _ mem_cons_self))
    have hp := h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs,
      mem_layerPushes.2 (.inr (.inr rfl))⟩)))))))
    have he := pull_eq_push h.sat (h.keys_chan (n := 11) (by decide) (by decide)) hu hp rfl rfl rfl
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, finalCh4, nextCh4, true_and, and_true] at hlist
    exact ⟨hlist.1, hlist.2⟩
  chainStart l hl s hs := by
    have hz : 64 * (3 * s + l) < 768 := by omega
    have hu := h.pull_chains hz mem_cons_self
    have hp : tupleOf [word (chanId 18), gp (65 * l + 195 * s), 1, 0, 0,
        w.cell (5 + l) s 0, w.cell (5 + l) s 1, word (l.toUInt64 <<< 24),
        w.cell (5 + l) s 2, w.cell (5 + l) s 3 + word (typeLane WOTS_HASH)] ∈ pushes c pi w := by
      interval_cases l
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inl rfl)⟩)))))
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inl rfl)⟩))))))
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inl rfl)⟩)))))))
    have he := pull_eq_push h.sat (h.keys_chan (n := 18) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hlist
    exact ⟨hlist.2.1, hlist.2.2.1, hlist.2.2.2.1, hlist.2.2.2.2.1, hlist.2.2.2.2.2.1,
      hlist.2.2.2.2.2.2.1, hlist.2.2.2.2.2.2.2.1, hlist.2.2.2.2.2.2.2.2⟩
  chainStep g hg k hk := by
    have hz1 : 64 * g + k + 1 < 768 := by omega
    have hu := h.pull_chains hz1 mem_cons_self
    have hp := h.mem_pushes.2 (.inr (.inl ⟨64 * g + k, by omega, mem_chainsPushes.2 (.inl rfl)⟩))
    have he := pull_eq_push h.sat (h.keys_chan (n := 18) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hlist
    exact ⟨hlist.2.1, hlist.2.2.1, hlist.2.2.2.1, hlist.2.2.2.2.1, hlist.2.2.2.2.2.1,
      hlist.2.2.2.2.2.2.1, hlist.2.2.2.2.2.2.2.1, hlist.2.2.2.2.2.2.2.2⟩
  chainEnd l hl s hs := by
    have hu := h.pull_layer hl hs (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ mem_cons_self)))
    have hp := h.mem_pushes.2 (.inr (.inl ⟨64 * (3 * s + l) + 63, by omega,
      mem_chainsPushes.2 (.inl rfl)⟩))
    have he := pull_eq_push h.sat (h.keys_chan (n := 18) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hlist
    exact ⟨hlist.2.1.symm, hlist.2.2.1.symm, hlist.2.2.2.1.symm, hlist.2.2.2.2.1.symm,
      hlist.2.2.2.2.2.1.symm, hlist.2.2.2.2.2.2.1.symm, hlist.2.2.2.2.2.2.2.1.symm,
      hlist.2.2.2.2.2.2.2.2.symm⟩
  leafHeader l hl s hs := by
    have hz : 4 * (3 * s + l) < 48 := by omega
    have hu := h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_append_left _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩))))))
    have hp : tupleOf [word (chanId 20), gp (l + 3 * s), w.cell (5 + l) s 0, w.cell (5 + l) s 1,
        word (l.toUInt64 <<< 24), w.cell (5 + l) s 2, w.cell (5 + l) s 3 + word (typeLane WOTS_PK)] ∈
        pushes c pi w := by
      interval_cases l
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inr (.inl rfl))⟩)))))
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inr (.inl rfl))⟩))))))
      · exact h.mem_pushes.2 (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, mem_layerPushes.2 (.inr (.inl rfl))⟩)))))))
    have he := pull_eq_push h.sat (h.keys_chan (n := 20) (by decide) (by decide)) hu hp rfl rfl
      (gp_congr (by omega))
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hlist
    exact ⟨hlist.2.1, hlist.2.2.1, hlist.2.2.2.1, hlist.2.2.2.2.1, hlist.2.2.2.2.2⟩
  leafItem z hz k hk i hi := by
    have hi64 : i < 64 := by
      dsimp only [leafItemAt] at hi
      split_ifs at hi with hcond
      cases hi; omega
    have hxor64 : i ^^^ 60 < 64 := Nat.xor_lt_two_pow (n := 6) (by omega) (by decide)
    have hmem : tupleOf [word (chanId 19), gp (64 * (z / 4) + (i ^^^ 60)),
          w.cell 1 z (2 * k), w.cell 1 z (2 * k + 1)] ∈
        ((List.range 17).flatMap fun k ↦
          match leafItemAt (z % 4) k with
          | some i => [tupleOf [word (chanId 19), gp (64 * (z / 4) + (i ^^^ 60)),
              w.cell 1 z (2 * k), w.cell 1 z (2 * k + 1)]]
          | none => []) :=
      List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp [hi]⟩
    have hu := h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_append_right _ hmem)))))
    have hp := h.mem_pushes.2 (.inr (.inl ⟨64 * (z / 4) + (i ^^^ 60), by omega,
      mem_chainsPushes.2 (.inr rfl)⟩))
    have he := pull_eq_push h.sat (h.keys_chan (n := 19) (by decide) (by decide)) hu hp rfl rfl rfl
    have hlist := list_eq_of_tupleOf he (by simp) (by simp)
    simp only [List.cons.injEq, true_and, and_true] at hlist
    exact ⟨hlist.1, hlist.2⟩
  hmsg0 s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_sig hs (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ hu)))))
    (h.pull_sig hs (mem_append_left _ (mem_append_left _ (mem_append_right _ mem_cons_self))))
    (fun _ ↦ h.pull_sig hs (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ mem_cons_self)))))
    (by omega)
  hmsg1 s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_sig hs (mem_append_left _ (mem_append_right _ hu)))
    (h.pull_sig hs (mem_append_right _ mem_cons_self))
    (by omega) (by omega)
  forsLeafCall z hz := h.kcall (by decide)
    (fun _ hu ↦ h.pull_fors hz (mem_append_left _ (mem_append_left _ (mem_append_right _ hu))))
    (h.pull_fors hz (mem_append_left _ (mem_append_right _ (mem_singleton_self _))))
    (by omega) (by omega)
  forsNodeCall z hz j hj := h.kcall (by decide)
    (fun _ hu ↦ h.pull_fors hz (mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, mem_append_left _ hu⟩)))
    (h.pull_fors hz (mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, mem_append_right _ (mem_singleton_self _)⟩)))
    (by omega) (by omega)
  forsKeyA z hz := h.kcall (by decide)
    (fun _ hu ↦ h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ hu)))))
    (h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_right _ mem_cons_self))))
    (fun _ ↦ h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ mem_cons_self)))))
    (fun _ ↦ h.pull_forsKey hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))
  forsKeyB s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_forsKey (z := 2 * s) (by omega) (mem_append_left _ (mem_append_right _ hu)))
    (by
      have hu := h.pull_forsKey (z := 2 * s + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_self⟩))
      rwa [show 3580 + 2 * (2 * s + 1) = 3582 + 2 * (2 * s) by omega] at hu)
    (fun _ ↦ by
      have hu := h.pull_forsKey (z := 2 * s + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_of_mem _ mem_cons_self⟩))
      rwa [show 3580 + 2 * (2 * s + 1) = 3582 + 2 * (2 * s) by omega] at hu)
    (fun _ ↦ by
      have hu := h.pull_forsKey (z := 2 * s + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩))
      rwa [show 3580 + 2 * (2 * s + 1) = 3582 + 2 * (2 * s) by omega] at hu)
  forsKeyOut s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_forsKey (z := 2 * s + 1) (by omega) (mem_append_left _ (mem_append_right _ hu)))
    (by
      have hu : kout16 (gp (3584 + 4 * s)) (w.cell 5 s 12) (w.cell 5 s 13) ∈ pulls c w :=
        h.pull_layer (l := 0) (by decide) hs (mem_append_left _ (mem_append_left _
          (mem_append_left _ (mem_append_right _ (by simp [layerH])))))
      rwa [show 3584 + 4 * s = 3582 + 2 * (2 * s + 1) by omega] at hu)
    (by omega) (by omega)
  encCall l hl s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_layer hl hs (mem_append_left _ (mem_append_left _ (mem_append_right _ hu))))
    (h.pull_layer hl hs (mem_append_left _ (mem_append_right _ mem_cons_self)))
    (by omega) (by omega)
  chainCall z hz step hstep hgate := h.kcall (by decide)
    (fun _ hu ↦ h.pull_chains hz (mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨step, List.mem_range.2 hstep, mem_gated.2 ⟨hgate, mem_append_left _ hu⟩⟩)))
    (h.pull_chains hz (mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨step, List.mem_range.2 hstep, mem_gated.2 ⟨hgate, mem_append_right _ (mem_singleton_self _)⟩⟩)))
    (by omega) (by omega)
  leafA z hz := h.kcall (by decide)
    (fun _ hu ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ hu)))))
    (h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _ mem_cons_self))))
    (fun _ ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ mem_cons_self)))))
    (fun _ ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))
  leafB g hg b hb := h.kcall (by decide)
    (fun _ hu ↦ h.pull_leaf (z := 4 * g + b) (by omega) (mem_append_left _ (mem_append_right _ hu)))
    (by
      have hu := h.pull_leaf (z := 4 * g + b + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_self⟩))
      rwa [show 3484 + 2 * (4 * g + b + 1) = 3486 + 2 * (4 * g + b) by omega] at hu)
    (fun _ ↦ by
      have hu := h.pull_leaf (z := 4 * g + b + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_of_mem _ mem_cons_self⟩))
      rwa [show 3484 + 2 * (4 * g + b + 1) = 3486 + 2 * (4 * g + b) by omega] at hu)
    (fun _ ↦ by
      have hu := h.pull_leaf (z := 4 * g + b + 1) (by omega) (mem_append_right _
        (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩))
      rwa [show 3484 + 2 * (4 * g + b + 1) = 3486 + 2 * (4 * g + b) by omega] at hu)
  leafOut l hl s hs := h.kcall (by decide)
    (fun _ hu ↦ h.pull_leaf (z := 4 * (3 * s + l) + 3) (by omega)
      (mem_append_left _ (mem_append_right _ hu)))
    (by
      have hu := h.pull_layer hl hs (mem_append_left _ (mem_append_right _
        (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
      rwa [show 3492 + 8 * l + 24 * s = 3486 + 2 * (4 * (3 * s + l) + 3) by omega] at hu)
    (by omega) (by omega)
  layerPathCall l hl s hs j hj := h.kcall (by decide)
    (fun _ hu ↦ h.pull_layer hl hs (mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, mem_append_left _ hu⟩)))
    (h.pull_layer hl hs (mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, mem_append_right _ (mem_singleton_self _)⟩)))
    (by omega) (by omega)
  claims0Call := h.kcall (by decide)
    (fun _ hu ↦ h.pull_claims (z := 0) (by decide) (mem_append_left _ (mem_append_right _ hu)))
    (h.pull_claims (z := 1) (by decide) (mem_append_right _
      (mem_gated.2 ⟨ind_eq_one.2 (by decide), mem_cons_self⟩)))
    (fun _ ↦ h.pull_claims (z := 1) (by decide) (mem_append_right _
      (mem_gated.2 ⟨ind_eq_one.2 (by decide), mem_cons_of_mem _ mem_cons_self⟩)))
    (fun _ ↦ h.pull_claims (z := 1) (by decide) (mem_append_right _
      (mem_gated.2 ⟨ind_eq_one.2 (by decide), mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩)))
  claims1Call := h.kcall (by decide)
    (fun _ hu ↦ h.pull_claims (z := 1) (by decide) (mem_append_left _ (mem_append_right _ hu)))
    (h.pull_stmt (mem_cons_of_mem _ (mem_append_left _ (mem_append_left _ mem_cons_self))))
    (fun _ ↦ h.pull_stmt (mem_cons_of_mem _ (mem_append_left _ (mem_append_left _
      (mem_cons_of_mem _ mem_cons_self)))))
    (by omega)
  stmtCall := h.kcall (by decide)
    (fun _ hu ↦ h.pull_stmt (mem_cons_of_mem _ (mem_append_left _ (mem_append_right _ hu))))
    (h.pull_stmt (mem_cons_of_mem _ (mem_append_right _ mem_cons_self)))
    (fun _ ↦ h.pull_stmt (mem_cons_of_mem _ (mem_append_right _ (mem_cons_of_mem _ mem_cons_self))))
    (by omega)
  stmtPublic i hi := by
    have hu := h.pull_stmt (mem_append_left _ (mem_append_left _ mem_cons_self))
    have he := h.push1 (pull_mem_pushes h.sat hu) rfl
    have := congrFun he ⟨i + 1, by unfold busWidth; omega⟩
    interval_cases i <;> simpa [tupleOf_apply, publicTuple, List.getD_eq_getElem?_getD] using this

end Context

/-- Every satisfying witness of `buildSphincsCircuit 4` satisfies `SphincsLinks`. -/
theorem sphincsLinks_of_satisfied {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (hb : buildSphincsCircuit 4 = .ok c) (hs : Satisfied c pi w) :
    SphincsLinks w.cell pi :=
  SphincsCtx.links ⟨hb, hs⟩

end LeanCircuitFormal.Sphincs

end
