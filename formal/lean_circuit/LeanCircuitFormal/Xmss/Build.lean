module

public import LeanCircuitFormal.Xmss.Tables.Chains
public import LeanCircuitFormal.Xmss.Tables.Leaf
public import LeanCircuitFormal.Xmss.Tables.Sig
public import LeanCircuitFormal.Xmss.Tables.Path
public import LeanCircuitFormal.Xmss.Tables.Claims
public import LeanCircuitFormal.Xmss.Tables.Statement

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

theorem fresh_eq (n : UInt64) : Channels.fresh { next := n } = (chanId (n + 1), { next := n + 1 }) :=
  rfl

theorem sharedFresh_eq : SharedChannels.fresh {} = (shared16, { next := 6 }) := rfl

theorem take_eq (a k : UInt64) : Requests.take { next := a } k = (a, { next := a + k }) := rfl

theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

theorem leafShape_eq :
    ({ name := "xmss leaf", groups := 32, header := #[.pulled, .pulled, .pulled, .constant 0],
       items := V, itemChannel := chains16.tip, itemStride := GROUP.toUInt64,
       itemOffset := fun i => ChainsInfo.tipExponent xmssChainSpec 0 i, free := 0,
       wideDigest := false } : SpongeShape) = leafShape := rfl

/-- What the chains table's module proves of it. -/
def ChainsT (tbl : Table) : Prop :=
  tbl.rows = 2048 ∧ tbl.logHeight = 11 ∧ ∀ z < 2048, ∀ r, RowOk tbl z r →
    ChainsRow z r ∧ rowFlushes .push tbl r = chainsPushes z r ∧ rowFlushes .pull tbl r = chainsPulls z r

/-- What the leaf table's module proves of it. -/
def LeafT (tbl : Table) : Prop :=
  tbl.rows = 128 ∧ tbl.logHeight = 7 ∧ ∀ z < 128, ∀ r, RowOk tbl z r →
    LeafRow z r ∧ rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = leafPulls z r

/-- What the signature table's module proves of it. -/
def SigT (tbl : Table) : Prop :=
  tbl.rows = 16 ∧ tbl.logHeight = 4 ∧ ∀ z < 16, ∀ r, RowOk tbl z r →
    rowFlushes .push tbl r = sigPushes z r ∧ rowFlushes .pull tbl r = sigPulls z r

/-- What the path table's module proves of it. -/
def PathT (tbl : Table) : Prop :=
  tbl.rows = 512 ∧ tbl.logHeight = 9 ∧ ∀ z < 512, ∀ r, RowOk tbl z r →
    PathRow r ∧ rowFlushes .push tbl r = pathPushes z r ∧ rowFlushes .pull tbl r = pathPulls z r

/-- What the claim list table's module proves of it. -/
def ClaimsT (tbl : Table) : Prop :=
  tbl.rows = 8 ∧ tbl.logHeight = 3 ∧ ∀ z < 8, ∀ r, RowOk tbl z r →
    ClaimsRow z r ∧ rowFlushes .push tbl r = claimsPushes z r ∧ rowFlushes .pull tbl r = claimsPulls z r

/-- What the statement table's module proves of it. -/
def StmtT (tbl : Table) : Prop :=
  tbl.rows = 1 ∧ tbl.logHeight = 0 ∧ ∀ r, RowOk tbl 0 r →
    rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = stmtPulls r

/-- **The leaf circuit's shape**: its channels and its six tables. -/
theorem build_ok {c : Circuit} (h : buildXmssCircuit 16 = .ok c) :
    c.publicChannel = chanId 1 ∧ c.keccakChannels = kch ∧
      ∃ t0 t1 t2 t3 t4 t5, c.tables = #[t0, t1, t2, t3, t4, t5] ∧ ChainsT t0 ∧ LeafT t1 ∧
        SigT t2 ∧ PathT t3 ∧ ClaimsT t4 ∧ StmtT t5 := by
  simp only [buildXmssCircuit, sharedFresh_eq, fresh_eq, take_eq, show Nat.toUInt64 16 = 16 from rfl,
    LEVELS, show ((16 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, UInt64.reduceAdd,
    UInt64.reduceMul] at h
  rcases h0 : buildChains "xmss chains" xmssChainSpec shared16 { next := 9 } { next := 545 } 32 with
    _ | ⟨info0, t0, ch0, reqs0⟩
  · rw [h0] at h; cases h
  obtain ⟨rfl, rfl, rfl, c0⟩ := chainsTable h0
  simp only [h0, ok_bind, leafShape_eq] at h
  rcases h1 : buildSponge shared16 { next := 11 } { next := 6689 } leafShape with
    _ | ⟨info1, t1, ch1, reqs1⟩
  · rw [h1] at h; cases h
  obtain ⟨rfl, rfl, rfl, c1⟩ := leafTable h1
  simp only [h1, ok_bind] at h
  rcases h2 : TB.run "xmss sig" 16 shared16.cmap
      (xmssSigBody 16 (chanId 7) 1 (chanId 8) (chanId 9) chains16 sponge16) with _ | ⟨⟨⟩, t2⟩
  · rw [h2] at h; cases h
  have c2 := sigTable h2
  simp only [h2, ok_bind] at h
  rcases h3 : TB.run "xmss path" 512 shared16.cmap
      (xmssPathBody 512 33 (chanId 8) (chanId 9) sponge16) with _ | ⟨⟨⟩, t3⟩
  · rw [h3] at h; cases h
  have c3 := pathTable h3
  simp only [h3, ok_bind] at h
  rcases h4 : buildClaimList shared16 { next := 12 } (chanId 7) { next := 6945 } 16 with
    _ | ⟨info4, t4, ch4, reqs4⟩
  · rw [h4] at h; cases h
  obtain ⟨rfl, rfl, rfl, c4⟩ := claimsTable h4
  simp only [h4, ok_bind, ClaimListInfo.finalRequest, UInt64.reduceAdd, UInt64.reduceSub] at h
  rcases h5 : buildStatement shared16 { next := 6953 }
      #[.list 6952, .constant emptyListDigest, .constant #[0, 0, 0, 0]] with _ | ⟨req5, t5, reqs5⟩
  · rw [h5] at h; cases h
  obtain ⟨-, -, c5⟩ := stmtTable h5
  simp only [h5, ok_bind] at h
  cases h
  exact ⟨rfl, rfl, t0, t1, t2, t3, t4, t5, rfl, c0, c1, c2, c3, c4, c5⟩

end LeanCircuitFormal.Xmss

end
