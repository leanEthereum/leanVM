module

public import LeanCircuitFormal.Sphincs.Tables.Chains
public import LeanCircuitFormal.Sphincs.Tables.Leaf
public import LeanCircuitFormal.Sphincs.Tables.ForsKey
public import LeanCircuitFormal.Sphincs.Tables.Sig
public import LeanCircuitFormal.Sphincs.Tables.Fors
public import LeanCircuitFormal.Sphincs.Tables.Layer
public import LeanCircuitFormal.Sphincs.Tables.ClaimsStmt

/-!
# `buildSphincsCircuit 4` assembles the ten tables of its vocabulary
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss LeanCircuitFormal.Xmss.Chains

/-- What `buildSphincsCircuit 4 = .ok c` establishes about `c`: its channels, its Keccak row count,
and the shape, row predicate, and flush lists of each of its ten tables. -/
structure SphincsCircuitSpec (c : Circuit) : Prop where
  publicChannel : c.publicChannel = shared16.publicId
  keccakChannels : c.keccakChannels = kch
  keccakRows : c.keccakRows = 2063
  tables : ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9,
    c.tables = #[t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] ∧
    (t0.rows = 768 ∧ t0.logHeight = 10 ∧ ∀ z < 768, ∀ r, RowOk t0 z r →
      SphincsChainsRow r ∧ rowFlushes .push t0 r = sphincsChainsPushes z r ∧
        rowFlushes .pull t0 r = sphincsChainsPulls z r) ∧
    (t1.rows = 48 ∧ t1.logHeight = 6 ∧ ∀ z < 48, ∀ r, RowOk t1 z r →
      SphincsLeafRow z r ∧ rowFlushes .push t1 r = [] ∧
        rowFlushes .pull t1 r = sphincsLeafPulls z r) ∧
    (t2.rows = 8 ∧ t2.logHeight = 3 ∧ ∀ z < 8, ∀ r, RowOk t2 z r →
      SphincsForsKeyRow z r ∧ rowFlushes .push t2 r = [] ∧
        rowFlushes .pull t2 r = sphincsForsKeyPulls z r) ∧
    (t3.rows = 4 ∧ t3.logHeight = 2 ∧ ∀ z < 4, ∀ r, RowOk t3 z r →
      SphincsSigRow r ∧ rowFlushes .push t3 r = sphincsSigPushes z r ∧
        rowFlushes .pull t3 r = sphincsSigPulls z r) ∧
    (t4.rows = 96 ∧ t4.logHeight = 7 ∧ ∀ z < 96, ∀ r, RowOk t4 z r →
      SphincsForsRow r ∧ rowFlushes .push t4 r = sphincsForsPushes z r ∧
        rowFlushes .pull t4 r = sphincsForsPulls z r) ∧
    (t5.rows = 4 ∧ t5.logHeight = 2 ∧ ∀ z < 4, ∀ r, RowOk t5 z r →
      SphincsLayerRow 8 r ∧ rowFlushes .push t5 r = sphincsLayerPushes 0 8 z r ∧
        rowFlushes .pull t5 r = sphincsLayerPulls 0 8 z r) ∧
    (t6.rows = 4 ∧ t6.logHeight = 2 ∧ ∀ z < 4, ∀ r, RowOk t6 z r →
      SphincsLayerRow 8 r ∧ rowFlushes .push t6 r = sphincsLayerPushes 1 8 z r ∧
        rowFlushes .pull t6 r = sphincsLayerPulls 1 8 z r) ∧
    (t7.rows = 4 ∧ t7.logHeight = 2 ∧ ∀ z < 4, ∀ r, RowOk t7 z r →
      SphincsLayerRow 10 r ∧ rowFlushes .push t7 r = sphincsLayerPushes 2 10 z r ∧
        rowFlushes .pull t7 r = sphincsLayerPulls 2 10 z r) ∧
    (t8.rows = 2 ∧ t8.logHeight = 1 ∧ ∀ z < 2, ∀ r, RowOk t8 z r →
      SphincsClaimsRow z r ∧ rowFlushes .push t8 r = sphincsClaimsPushes z r ∧
        rowFlushes .pull t8 r = sphincsClaimsPulls z r) ∧
    (t9.rows = 1 ∧ t9.logHeight = 0 ∧ ∀ r, RowOk t9 0 r →
      rowFlushes .push t9 r = [] ∧ rowFlushes .pull t9 r = sphincsStmtPulls r)

theorem buildSphincs4_spec {c : Circuit} (h : buildSphincsCircuit 4 = .ok c) :
    SphincsCircuitSpec c := by
  unfold buildSphincsCircuit at h
  have hsh : SharedChannels.fresh {} = (shared16, { next := 6 }) := rfl
  have h0 : (4 == 0) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte, hsh, Channels.fresh, Requests.take,
    FORS_HEIGHT, FORS_TREES, LAYERS, LAYER_HEIGHTS, V, GROUP,
    List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
    UInt64.reduceAdd, UInt64.reduceMul,
    show (4 : Nat).toUInt64 = 4 from rfl,
    show (10 : Nat).toUInt64 = 10 from rfl,
    show (24 : Nat).toUInt64 = 24 from rfl,
    show (3 : Nat).toUInt64 = 3 from rfl,
    show (8 : Nat).toUInt64 = 8 from rfl] at h
  obtain ⟨⟨chains, chainsTbl, ch1, reqs1⟩, hchains, h⟩ := except_bind_ok h
  obtain ⟨rfl, rfl, rfl, ht0r, ht0lh, ht0⟩ := sphincsChainsTable hchains
  obtain ⟨⟨leaves, leavesTbl, ch2, reqs2⟩, hleaves, h⟩ := except_bind_ok h
  obtain ⟨rfl, rfl, rfl, ht1r, ht1lh, ht1⟩ := sphincsLeafTable hleaves
  obtain ⟨⟨forsKey, forsKeyTbl, ch3, reqs3⟩, hfk, h⟩ := except_bind_ok h
  obtain ⟨rfl, rfl, rfl, ht2r, ht2lh, ht2⟩ := sphincsForsKeyTable hfk
  obtain ⟨⟨_, sigTbl⟩, hsig, h⟩ := except_bind_ok h
  obtain ⟨ht3r, ht3lh, ht3⟩ := sphincsSigTable hsig
  obtain ⟨⟨_, forsTbl⟩, hfors, h⟩ := except_bind_ok h
  obtain ⟨ht4r, ht4lh, ht4⟩ := sphincsForsTable hfors
  have h3 : ([0:3] : Std.Legacy.Range).size = 3 := by simp [Std.Legacy.Range.size]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range' (r := [0:3]), h3, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil,
    List.getElem!_cons_zero, List.getElem!_cons_succ,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] at h
  obtain ⟨tables', hloop, h⟩ := except_bind_ok h
  obtain ⟨s0, hs0, hloop⟩ := except_bind_ok hloop
  obtain ⟨⟨_, l0Tbl⟩, hl0, hs0⟩ := except_bind_ok hs0
  obtain ⟨ht5r, ht5lh, ht5⟩ := sphincsLayerTable 0 (by decide) hl0
  simp only [pure, Except.pure, Except.ok.injEq] at hs0; subst hs0
  obtain ⟨s1, hs1, hloop⟩ := except_bind_ok hloop
  obtain ⟨⟨_, l1Tbl⟩, hl1, hs1⟩ := except_bind_ok hs1
  obtain ⟨ht6r, ht6lh, ht6⟩ := sphincsLayerTable 1 (by decide) hl1
  simp only [pure, Except.pure, Except.ok.injEq] at hs1; subst hs1
  obtain ⟨s2, hs2, hloop⟩ := except_bind_ok hloop
  obtain ⟨⟨_, l2Tbl⟩, hl2, hs2⟩ := except_bind_ok hs2
  obtain ⟨ht7r, ht7lh, ht7⟩ := sphincsLayerTable 2 (by decide) hl2
  simp only [pure, Except.pure, Except.ok.injEq] at hs2; subst hs2
  simp only [pure, Except.pure, Except.ok.injEq] at hloop
  subst hloop
  obtain ⟨⟨claimsInfo, claimsTbl, ch4, reqs4⟩, hcl, h⟩ := except_bind_ok h
  obtain ⟨rfl, rfl, rfl, ht8r, ht8lh, ht8⟩ := sphincsClaimsTable hcl
  obtain ⟨⟨_, stmtTbl, _⟩, hst, h⟩ := except_bind_ok h
  obtain ⟨_, _, ht9r, ht9lh, ht9⟩ := sphincsStmtTable hst
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact
    { publicChannel := rfl
      keccakChannels := rfl
      keccakRows := rfl
      tables := ⟨chainsTbl, leavesTbl, forsKeyTbl, sigTbl, forsTbl, l0Tbl, l1Tbl, l2Tbl, claimsTbl,
        stmtTbl, rfl,
        ⟨ht0r, ht0lh, ht0⟩, ⟨ht1r, ht1lh, ht1⟩, ⟨ht2r, ht2lh, ht2⟩, ⟨ht3r, ht3lh, ht3⟩,
        ⟨ht4r, ht4lh, ht4⟩, ⟨ht5r, ht5lh, ht5⟩, ⟨ht6r, ht6lh, ht6⟩, ⟨ht7r, ht7lh, ht7⟩,
        ⟨ht8r, ht8lh, ht8⟩, ⟨ht9r, ht9lh, ht9⟩⟩ }

end LeanCircuitFormal.Sphincs

end
