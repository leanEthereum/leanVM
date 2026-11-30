module

public import X86.Pilot.FvPNodeModel
public import X86.Pilot.NodeAggKit3

/-!
# `leanvm_fv_prove`: the heap through the node's setup

Between 1480 and the node's call only frame bytes change (data memory at the entry), so every value the node reads
in a block none of whose bytes was data memory at the entry (`Fr`) reads as before (`FrS`): a header there
(`hdr_fr`), a vector's claims and elements (`claimsV_fr`, `vecV_fr`), a DA commitment (`daAt_fr`), a child as the
node reads it (`ChildN`, `childN_fr`), the children's vector (`kids_fr`).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.NodeAggKit X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts

@[expose] public section

/-- The `n` bytes at `p` were not data memory at the entry. -/
def Fr (m : MachineData) (p : BitVec 64) (n : Nat) : Prop := ∀ t < n, m.dmem.get? (p + BitVec.ofNat 64 t) = none

theorem Fr.sub {m : MachineData} {p : BitVec 64} {n o k : Nat} (h : Fr m p n) (hk : o + k ≤ n) :
    Fr m (p + BitVec.ofNat 64 o) k := fun t ht => by rw [← add_ofNat_add]; exact h _ (by omega)

/-- What a change of data memory at the entry only keeps. -/
structure FrS [AllocModel] (m : MachineData) (d d' : DataMem) : Prop where
  same : ∀ q, m.dmem.get? q = none → d'.get? q = d.get? q
  live : ∀ q, live d' q = live d q
  kept : Kept d d'

section
variable [AllocModel] {m : MachineData} {d d' : DataMem}

theorem FrS.wd (h : FrS m d d') {p : BitVec 64} {n o : Nat} (hf : Fr m p n) (ho : o + 8 ≤ n) :
    X86.word d' (p + BitVec.ofNat 64 o) = X86.word d (p + BitVec.ofNat 64 o) :=
  word_congr fun i hi => h.same _ (hf.sub ho i hi)

theorem FrS.wd0 (h : FrS m d d') {p : BitVec 64} {n : Nat} (hf : Fr m p n) (ho : 8 ≤ n) :
    X86.word d' p = X86.word d p := by
  have := h.wd hf (o := 0) ho
  rwa [BitVec.add_zero] at this

/-- A header in fresh bytes reads as before. -/
theorem hdr_fr (h : FrS m d d') {v : BitVec 64} (hf : Fr m v 24) : HdrEq d v d' v :=
  ⟨h.wd0 hf (by omega), h.wd hf (o := 8) (by omega), by unfold lenAt; rw [h.wd hf (o := 16) (by omega)]⟩

/-- A vector whose header reads as before. -/
theorem vec_fr (h : FrS m d d') {v : BitVec 64} {e : Nat} (hv : VecAt d v e) (hh : HdrEq d v d' v) : VecAt d' v e :=
  hv.keep hh.1 hh.2.1 hh.2.2 h.live h.kept

/-- A block's bytes. -/
theorem blk_get (h : FrS m d d') {v : BitVec 64} {e : Nat} (hb : Fr m (blkR d v e).1 (blkR d v e).2) {q : BitVec 64}
    (hq : InRange (ptrAt d v) (blkAt d v e) q) : d'.get? q = d.get? q :=
  in_blk (P := fun q => d'.get? q = d.get? q) (fun i hi => h.same _ (hb i hi)) hq

/-- **A vector's claims** in a fresh block. -/
theorem claimsV_fr (h : FrS m d d') {v v' : BitVec 64} (hv : VecAt d v 64) (hh : HdrEq d v d' v')
    (hb : Fr m (blkR d v 64).1 (blkR d v 64).2) : claimsV d' v' = claimsV d v :=
  claimsV_move hv hh fun _ hq => blk_get h hb hq

/-- **A vector's elements** in a fresh block. -/
theorem vecV_fr (h : FrS m d d') {v : BitVec 64} (hv : VecAt d v 16) (hh : HdrEq d v d' v)
    (hb : Fr m (blkR d v 16).1 (blkR d v 16).2) : vecV d' v = vecV d v := by
  unfold vecV elV
  rw [hh.2.1, hh.2.2]
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hle := hv.le
  have hcap := hv.capOk
  have h0 : capAt d v ≠ 0 := by omega
  refine word128_congr fun j hj => ?_
  refine blk_get h hb ?_
  unfold InRange blkAt
  rw [ite_eq_right h0, BitVec.add_assoc, BitVec.add_comm (ptrAt d v), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at hcap ⊢; omega)]
  omega

/-- **A DA commitment** in fresh bytes. -/
theorem daAt_fr (h : FrS m d d') {p : BitVec 64} (hf : Fr m p 33) : daAt d' p = daAt d p := by
  have h0 : d'.get? p = d.get? p := by
    have := h.same _ (hf 0 (by omega)); rwa [BitVec.add_zero] at this
  unfold daAt bytesAt
  rw [h0]
  congr 1
  refine congrArg some (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  rw [BitVec.add_assoc, show (1#64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (1 + i) from by
    rw [BitVec.ofNat_add], h.same _ (hf _ (by omega))]

/-- **A child in fresh bytes**, its three vectors' blocks fresh. -/
theorem childN_fr (h : FrS m d d') {a : BitVec 64} {c : ClaimsW × ProofW} (hc : ChildN d a c) (hf : Fr m a 160)
    (h1 : Fr m (blkR d a 64).1 (blkR d a 64).2) (h2 : Fr m (blkR d (a + 24#64) 64).1 (blkR d (a + 24#64) 64).2)
    (h3 : Fr m (blkR d (a + 88#64) 16).1 (blkR d (a + 88#64) 16).2) : ChildN d' a c := by
  obtain ⟨v0, c0, v1, c1, da, tg, v2, p2⟩ := hc
  have e0 : HdrEq d a d' a := hdr_fr h (fun t ht => hf t (by omega))
  have e1 : HdrEq d (a + 24#64) d' (a + 24#64) := hdr_fr h (hf.sub (o := 24) (by omega))
  have e2 : HdrEq d (a + 88#64) d' (a + 88#64) := hdr_fr h (hf.sub (o := 88) (by omega))
  have e48 : d'.get? (a + 48#64) = d.get? (a + 48#64) := by
    have := (hf.sub (o := 48) (k := 1) (by omega)) 0 (by omega)
    rw [BitVec.add_zero] at this
    exact h.same _ this
  refine ⟨vec_fr h v0 e0, (claimsV_fr h v0 e0 h1).trans c0, vec_fr h v1 e1, (claimsV_fr h v1 e1 h2).trans c1,
    (daAt_fr h (hf.sub (o := 48) (by omega))).trans da, by rw [e48]; exact tg, vec_fr h v2 e2,
    (vecV_fr h v2 e2 h3).trans p2⟩

end

end

end X86.Pilot.FvPNode
