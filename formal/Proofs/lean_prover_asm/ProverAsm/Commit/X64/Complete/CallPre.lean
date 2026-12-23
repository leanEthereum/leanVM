module

public import ProverAsm.Commit.X64.Complete.Inv

/-!
# `MerkleBuilder::complete`: `hash_many_from_state_uninit`'s precondition

A call of `hash_many_from_state_uninit` from the frame's base (`rspOf c.m0 - fsz`) on `m` nodes of level `j`
from `f` into their parents' slots: its precondition (`call_pre`). Its stack lies in `complete`'s below the
frame (`callee_apart`); the nodes it reads and writes are inside the nodes' buffer (`np_sub`), so apart from
the stack, the tables and the GOT; the tables and the GOT slot are as at the entry (`fr_keep`: memory differs
from the entry's only on the stack and in the builder's buffers).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

namespace PreC

variable (hp : PreC c)
include hp

/-- **A byte off the stack and off the builder's regions is the entry's.** -/
theorem fr_keep {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units }) {h : Nat}
    (hN : c.N = 2 ^ h) {d : MachineData} (hF : c.Fr stc d) {x : BitVec 64} (hs : ¬scratch c.m0 c.S x)
    (hr : ∀ r ∈ c.rs, ¬InRange r.1 r.2 x) : d.dmem.get? x = c.m0.dmem.get? x := by
  refine hF x fun hw => ?_
  rcases hw with hw | hw | ⟨j, hj, hw⟩
  · exact hs hw
  · exact hr (c.np, 32 * c.len) (by rw [Call.rs_eq]; simp) (hp.slot_in hN hst hw)
  · exact hr (c.ups.getD j 0, 8 * unitCount c.st j) (by
      rw [Call.rs_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))) hw

/-- A range apart from the stack and the return address: none of its bytes is on the stack. -/
theorem not_scratch {x : BitVec 64} {n i : Nat} (hnw : NoWrap x n)
    (hap : Apart x n (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8)) (hi : i < n) :
    ¬scratch c.m0 c.S (x + BitVec.ofNat 64 i) := by
  obtain ⟨hs1, hs2, -⟩ := hp.stackOk
  unfold scratch
  refine fun h => not_inRange_of_apart' hap hnw ?_ (inRange_add x hi) ?_
  · unfold NoWrap; rw [toNat_sub_ofNat hs1]; omega
  · unfold InRange at h ⊢; omega

/-- A table's byte is the entry's. -/
theorem table_keep {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units }) {h : Nat}
    (hN : c.N = 2 ^ h) {d : MachineData} (hF : c.Fr stc d) {t : Label × List UInt8} (ht : t ∈ absorbTables)
    {i : Nat} (hi : i < t.2.length) :
    d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      c.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨-, ⟨-, hnw, hap⟩, -⟩ := hp.tables t ht
  refine hp.fr_keep hst hN hF (hp.not_scratch hnw hap hi) fun r hr hin => ?_
  exact not_inRange_of_apart' (hp.apartTables r hr t ht) (hp.offRs r hr).1 hnw hin (inRange_add _ hi)

/-- The nodes' buffer's facts. -/
theorem np_facts : NoWrap c.np (32 * c.len) ∧ Apart c.np (32 * c.len) (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
    ApartTables c.np (32 * c.len) absorbTables ∧ Apart (gotAddr "memcpy") 8 c.np (32 * c.len) ∧
    Mapped c.m0.dmem c.np (32 * c.len) := by
  have hr : (c.np, 32 * c.len) ∈ c.rs := by rw [Call.rs_eq]; simp
  obtain ⟨hnw, hap⟩ := hp.offRs _ hr
  exact ⟨hnw, hap, hp.apartTables _ hr, (hp.got.1 "memcpy" (by simp)).2.2.2 _ hr,
    hp.b.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **A range inside the nodes' buffer**: data memory, not wrapping, apart from the stack, the tables and
the GOT slot. -/
theorem np_sub {x : BitVec 64} {n : Nat} (h1 : c.np.toNat ≤ x.toNat) (h2 : x.toNat + n ≤ c.np.toNat + 32 * c.len) :
    NoWrap x n ∧ Apart x n (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧ ApartTables x n absorbTables ∧
      Apart (gotAddr "memcpy") 8 x n ∧ Mapped c.m0.dmem x n := by
  obtain ⟨hnw, hap, hat, hg, hmap⟩ := hp.np_facts
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; omega, by unfold Apart at hap ⊢; omega,
    fun t ht => by have := hat t ht; unfold Apart at this ⊢; omega, by unfold Apart at hg ⊢; omega,
    fun i hi => ?_⟩
  have e : x + BitVec.ofNat 64 i = c.np + BitVec.ofNat 64 (x.toNat - c.np.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact hmap _ (by omega)

/-- Nodes `i .. i + q` of a level from the cut up are in the nodes' buffer. -/
theorem slots_in {h : Nat} (hN : c.N = 2 ^ h) {j i q : Nat} (hc : c.cut ≤ j) (hj : j ≤ h) (hq : 0 < q)
    (hiq : i + q ≤ 2 ^ (h - j)) {a : BitVec 64} (ha : InRange (c.nodeAddr j i) (32 * q) a) :
    InRange c.np (32 * c.len) a := by
  obtain ⟨hnw, -, -, -, -⟩ := hp.np_facts
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hD := Call.nodeAddr_toNat (c := c) hN hnw hc hj (show i < 2 ^ (h - j) by omega)
  have hDl := idx_lt_len hN hc hj (show i + q < 2 ^ (h - j) by omega)
  have hidx : ∀ j' x, idx c.N c.cut j' x = flatStart c.N j' - flatStart c.N c.cut + x := fun _ _ => rfl
  rw [hidx] at hD hDl
  have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  have hb : (c.nodeAddr j i).toNat + 32 * (q + 1) ≤ c.np.toNat + 32 * c.len := by rw [hD]; omega
  rw [inRange_iff (by omega)] at ha
  rw [inRange_iff hnw]
  omega

/-- **`hash_many_from_state_uninit`'s precondition** on `m` nodes of level `j` from `f`, into their
parents' slots, `ZERO_STATE` the state. -/
theorem call_pre {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units })
    {d : MachineData} (hF : c.Fr stc d) (hk : Kept c.m0.dmem d.dmem) (hdf : d.df = false)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {j f m : Nat} (hc : c.cut ≤ j) (hj : j + 1 ≤ h)
    (hm : m % 2 = 0) (hm0 : 0 < m) (hfm : f + m ≤ 2 ^ (h - j))
    (hrdi : reg d .rdi = c.nodeAddr j f) (hrsi : (reg d .rsi).toNat = 32 * m) (hrdx : (reg d .rdx).toNat = 64)
    (hrcx : reg d .rcx = (Kraken.label! zeroStateTable.1).toBitVec)
    (hr8 : reg d .r8 = c.nodeAddr (j + 1) (f / 2)) (hr9 : (reg d .r9).toNat = 32 * (m / 2)) :
    HashManyPre c.S0 d := by
  obtain ⟨hnw, -, -, -, -⟩ := hp.np_facts
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hidx : ∀ j' x, idx c.N c.cut j' x = flatStart c.N j' - flatStart c.N c.cut + x := fun _ _ => rfl
  have hpow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
    rw [show h - j = (h - (j + 1)) + 1 by omega, Nat.pow_succ]; omega
  -- The two ranges in the buffer: the children, then the parents, a level up.
  have hD := Call.nodeAddr_toNat (c := c) hN hnw hc (by omega) (show f < 2 ^ (h - j) by omega)
  have hDl := idx_lt_len hN hc (show j ≤ h by omega) (show f + m - 1 < 2 ^ (h - j) by omega)
  have hO := Call.nodeAddr_toNat (c := c) hN hnw (show c.cut ≤ j + 1 by omega) hj
    (show f / 2 < 2 ^ (h - (j + 1)) by omega)
  have hOl := idx_lt_len hN (show c.cut ≤ j + 1 by omega) hj (show f / 2 + m / 2 - 1 < 2 ^ (h - (j + 1)) by omega)
  have hDO := idx_lt_next hN hc (show j ≤ h by omega) (show f + m - 1 < 2 ^ (h - j) by omega)
  have hmono := idx_mono hN (show c.cut ≤ j + 1 by omega) (Nat.le_refl _) (show j + 1 ≤ h + 1 by omega)
  rw [hidx] at hD hDl hO hOl hDO hmono
  rw [hidx] at hDO
  obtain ⟨dnw, dap, -, -, dmap⟩ := hp.np_sub (x := c.nodeAddr j f) (n := 32 * m) (by omega) (by omega)
  obtain ⟨onw, oap, oat, og, omap⟩ := hp.np_sub (x := c.nodeAddr (j + 1) (f / 2)) (n := 32 * (m / 2))
    (by omega) (by omega)
  have hz : zeroStateTable ∈ absorbTables := List.mem_cons_self
  obtain ⟨-, ⟨zmap, znw, zap⟩, -⟩ := hp.tables _ hz
  have hNB := hp.nodesBound
  have hnb : 32 * c.len < 2 ^ 63 := hNB
  refine ⟨hdf, callee_stackOk hp.stackOk hp.stack hrsp hk, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- the tables, as at the entry
    have ht' : t ∈ absorbTables := List.mem_cons_of_mem _ ht
    obtain ⟨tb, ⟨tmap, tnw, tap⟩, tal⟩ := hp.tables t ht'
    refine ⟨fun i hi => ?_, ⟨fun i hi => hk _ (tmap i hi), tnw, callee_apart hp.stackOk hp.stack hrsp tap⟩,
      tal⟩
    rw [hp.table_keep hst hN hF ht' hi]
    exact tb i hi
  · show (reg d .r9).toNat % 32 = 0
    rw [hr9]; omega
  · show (reg d .r9).toNat < 2 ^ 63
    rw [hr9]; omega
  · show (reg d .rsi).toNat = (reg d .r9).toNat / 32 * (reg d .rdx).toNat
    rw [hrsi, hr9, hrdx]; omega
  · show BufAt d _ (reg d .rdi) (reg d .rsi).toNat
    rw [hrdi, hrsi]
    exact ⟨fun i hi => hk _ (dmap i hi), dnw, callee_apart hp.stackOk hp.stack hrsp dap⟩
  · show BufAt d _ (reg d .rcx) 200
    rw [hrcx]
    exact ⟨fun i hi => hk _ (zmap i hi), znw, callee_apart hp.stackOk hp.stack hrsp zap⟩
  · show BufAt d _ (reg d .r8) (reg d .r9).toNat
    rw [hr8, hr9]
    exact ⟨fun i hi => hk _ (omap i hi), onw, callee_apart hp.stackOk hp.stack hrsp oap⟩
  · show Apart (reg d .r8) (reg d .r9).toNat (reg d .rdi) (reg d .rsi).toNat
    rw [hr8, hr9, hrdi, hrsi]
    unfold Apart
    omega
  · show Apart (reg d .r8) (reg d .r9).toNat (reg d .rcx) 200
    rw [hr8, hr9, hrcx]
    exact oat _ hz
  · show ApartTables (reg d .r8) (reg d .r9).toNat hashManyTables
    rw [hr8, hr9]
    exact fun t ht => oat t (List.mem_cons_of_mem _ ht)
  · show GotAt d _ [(reg d .r8, (reg d .r9).toNat)] ["memcpy"]
    rw [hr8, hr9]
    have hg := hp.got
    refine GotAt.transport hg (fun l hl i hi => ?_) (fun l hl => ?_) (fun l hl a ha => ?_)
    · obtain rfl : l = "memcpy" := by simpa using hl
      obtain ⟨-, snw, sap, sar⟩ := hg.1 _ hl
      exact hp.fr_keep hst hN hF (hp.not_scratch snw sap hi) fun r hr hin =>
        not_inRange_of_apart' (sar r hr) snw (hp.offRs r hr).1 (inRange_add _ hi) hin
    · obtain rfl : l = "memcpy" := by simpa using hl
      exact callee_apart hp.stackOk hp.stack hrsp (hg.1 _ hl).2.2.1
    · obtain rfl : l = "memcpy" := by simpa using hl
      obtain rfl : a = _ := by simpa using ha
      exact og

end PreC

end

end

end ProverAsm.Commit.X64.Complete
