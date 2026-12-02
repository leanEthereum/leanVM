module

public import LeanCircuitFormal.Da.Tables.Cells
public import LeanCircuitFormal.Da.Tables.Weights
public import LeanCircuitFormal.Da.Tables.Merkle
public import LeanCircuitFormal.Da.Tables.Blobs
public import LeanCircuitFormal.Da.Tables.Head
public import LeanCircuitFormal.Da.Tables.Statement
public import LeanCircuitFormal.Xmss.Build

/-!
# `buildFixedDaCircuit`'s shape: its channels and its six tables
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.FixedDa
open LeanCircuitFormal.Xmss (chanId kch shared16 RowOk fresh_eq sharedFresh_eq take_eq ok_bind)

def CellsT (tbl : Table) : Prop :=
  tbl.rows = 32768 ∧ tbl.logHeight = 15 ∧ ∀ z < 32768, ∀ r, RowOk tbl z r →
    CellsRow z r ∧ rowFlushes .push tbl r = cellsPushes z r ∧
      rowFlushes .pull tbl r = cellsPulls z r

def WeightsT (tbl : Table) : Prop :=
  tbl.rows = 16384 ∧ tbl.logHeight = 14 ∧ ∀ z < 16384, ∀ r, RowOk tbl z r →
    WeightsRow z r ∧ rowFlushes .push tbl r = weightsPushes z r ∧
      rowFlushes .pull tbl r = weightsPulls z r

def MerkleT (tbl : Table) : Prop :=
  tbl.rows = 4095 ∧ tbl.logHeight = 12 ∧ ∀ z < 4095, ∀ r, RowOk tbl z r →
    rowFlushes .push tbl r = merklePushes z r ∧ rowFlushes .pull tbl r = merklePulls z r

def BlobsT (tbl : Table) : Prop :=
  tbl.rows = 32 ∧ tbl.logHeight = 5 ∧ ∀ z < 32, ∀ r, RowOk tbl z r →
    BlobsRow r ∧ rowFlushes .push tbl r = blobsPushes z r ∧
      rowFlushes .pull tbl r = blobsPulls z r

def HeadT (tbl : Table) : Prop :=
  tbl.rows = 1 ∧ tbl.logHeight = 0 ∧ ∀ r, RowOk tbl 0 r →
    rowFlushes .push tbl r = headPushes r ∧ rowFlushes .pull tbl r = headPulls r

def DaStmtT (tbl : Table) : Prop :=
  tbl.rows = 1 ∧ tbl.logHeight = 0 ∧ ∀ r, RowOk tbl 0 r →
    rowFlushes .push tbl r = [] ∧ rowFlushes .pull tbl r = daStmtPulls r

private theorem cellsShape_eq :
    ({ name := "da cells", groups := LEAVES.toUInt64, header := #[], items := 0,
       itemChannel := 0, itemStride := 0, itemOffset := fun _ ↦ 0, free := 2 * CELL_SYMBOLS,
       wideDigest := true, extend := some (daCellsExtend weightCh accCh) } : SpongeShape) =
      cellsSpongeShape := rfl

private theorem cellsDigestReqs_eq : cellsSpongeInfo.digestRequests = (4113, 16) := rfl

/-- **The fixed-key LeanDA circuit's shape**: its channels and its six tables. -/
theorem build_ok {c : Circuit} (h : buildFixedDaCircuit = .ok c) :
    c.publicChannel = chanId 1 ∧ c.keccakChannels = kch ∧
      ∃ t0 t1 t2 t3 t4 t5, c.tables = #[t0, t1, t2, t3, t4, t5] ∧ CellsT t0 ∧ WeightsT t1 ∧
        MerkleT t2 ∧ BlobsT t3 ∧ HeadT t4 ∧ DaStmtT t5 := by
  unfold buildFixedDaCircuit at h
  simp only [sharedFresh_eq, fresh_eq, take_eq,
    show (6 : UInt64) + 1 = 7 from rfl, show (7 : UInt64) + 1 = 8 from rfl,
    show (8 : UInt64) + 1 = 9 from rfl, show (9 : UInt64) + 1 = 10 from rfl,
    show (10 : UInt64) + 1 = 11 from rfl, show (11 : UInt64) + 1 = 12 from rfl,
    show (1 : UInt64) + (LEAVES.toUInt64 - 1) = 4096 from rfl,
    show (4096 : UInt64) + 2 = 4098 from rfl,
    show (4096 : UInt64) + 1 = 4097 from rfl] at h
  rw [cellsShape_eq] at h
  rcases h0 : buildSponge shared16 { next := 12 } { next := 4098 } cellsSpongeShape with
    _ | ⟨info0, t0, ch0, reqs0⟩
  · rw [h0] at h; cases h
  obtain ⟨rfl, rfl, rfl, c0⟩ := cellsTable h0
  simp only [h0, ok_bind, cellsDigestReqs_eq] at h
  rcases h1 : TB.run "da weights" CODEWORD_SYMBOLS.toUInt64 shared16.cmap
      (daWeightsBody (AdditiveNtt.standard POSITION_BITS) zCh weightCh) with _ | ⟨⟨⟩, t1⟩
  · rw [h1] at h; cases h
  have c1 := weightsTable h1
  simp only [h1, ok_bind] at h
  rcases h2 : TB.run "da merkle" (LEAVES.toUInt64 - 1) shared16.cmap
      (daMerkleBody 1 4113 16 blobRootCh) with _ | ⟨⟨⟩, t2⟩
  · rw [h2] at h; cases h
  have c2 := merkleTable h2
  simp only [h2, ok_bind] at h
  rcases h3 : TB.run "da blobs" DA_MAX_ROWS.toUInt64 shared16.cmap
      (daBlobsBody blobRootCh activeCh countCh) with _ | ⟨⟨⟩, t3⟩
  · rw [h3] at h; cases h
  have c3 := blobsTable h3
  simp only [h3, ok_bind] at h
  rcases h4 : TB.run "da head" 1 shared16.cmap
      (daHeadBody 1 4096 zCh accCh activeCh countCh) with _ | ⟨⟨⟩, t4⟩
  · rw [h4] at h; cases h
  have c4 := headTable h4
  simp only [h4, ok_bind] at h
  rcases h5 : buildStatement shared16 { next := 69634 }
      #[.constant emptyListDigest, .constant emptyListDigest, .list 4097] with _ | ⟨req5, t5, reqs5⟩
  · rw [h5] at h; cases h
  obtain ⟨-, -, c5⟩ := daStmtTable h5
  simp only [h5, ok_bind] at h
  cases h
  exact ⟨rfl, rfl, t0, t1, t2, t3, t4, t5, rfl, c0, c1, c2, c3, c4, c5⟩

end LeanCircuitFormal.Da

end
