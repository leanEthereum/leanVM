module

public import ProverAsm.Commit.X64.Complete.Inv
public import ProverAsm.Runtime.MerkleSite
public import ProverAsm.Commit.X64.Absorb.SiteBytes
public import ProverAsm.Heavy

/-!
# `complete`'s memory represents the site's builder

`repMem_of_mem`: memory that represents the call's builder `c.st` at `complete`'s entry (`RepMem`, the nodes'
buffer `c.np` at `base`, level `j`'s counters `ups[j]` at `uptr j`) represents, at a cut where memory holds
the model's state `st'` (`Mem`, `Fr`) that keeps every node `c.st` wrote, `st'`; and off the stack and the
builder's nodes and counters memory is the entry's.

A node `st'` holds is in its slot (`Mem`); a node it does not hold was not written at the entry either, and
its slot is apart from the stack, from every written node's slot (`slot_inj`) and from the counters, so it
keeps the entry's bytes, which `RepMem` says are `d0`'s. The site's units `InUnits N j u` are the contract's
counters, `j < ups.length` and `u < unitCount c.st j`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete
open ProverAsm.Commit.X64.Absorb (site_digestBytes usizeAt_byte nodeAddr_eq slot_inj)
open ProverAsm.Commit.X64.Finish (length_digestBytes)

@[expose] public section

/-- **`complete`'s memory represents the site's builder.** -/
theorem repMem_of_mem [Kraken.Labels] {c : Call} (hp : PreC c) {base : BitVec 64} {uptr : Nat → BitVec 64}
    {d0 : DataMem} {st' : Builder} {d : MachineData}
    (hbase : c.np = base) (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j)
    (hR : RepMem base uptr c.N c.cut d0 c.m0.dmem c.st)
    (hM : c.Mem st' d) (hF : c.Fr st' d)
    (hgrow : ∀ j i, (c.st.nodes j i).isSome → (st'.nodes j i).isSome) :
    RepMem base uptr c.N c.cut d0 d.dmem st' ∧
      ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder base uptr c.N c.cut a → d.dmem.get? a = c.m0.dmem.get? a := by
  subst hbase
  obtain ⟨h, hN, -, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  obtain ⟨⟨nd, us, rfl⟩, hNA, hUA⟩ := hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  have hrsN : (c.np, 32 * c.len) ∈ c.rs := by rw [Call.rs_eq]; simp
  have hnw : NoWrap c.np (32 * c.len) := (hp.offStack hrsN).1
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hctrRest : ∀ j < c.ups.length, (c.ups.getD j 0, 8 * unitCount c.st j) ∈ c.rest := fun j hj =>
    List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  -- the site's units are the contract's counters
  have hlen' : c.ups.length = h + 1 := by rw [hlen]; exact congrArg (· + 1) hlog
  have hunits : ∀ j u, InUnits c.N j u ↔ j < c.ups.length ∧ u < unitCount c.st j := fun j u => by
    have e : unitCount c.st j = (c.N >>> j + unitSize - 1) / unitSize := rfl
    show (j ≤ Nat.log2 c.N ∧ _) ↔ _
    rw [hlog, e, hlen']
    omega
  have hrsC : ∀ j < c.ups.length, (c.ups.getD j 0, 8 * unitCount c.st j) ∈ c.rs := fun j hj => by
    rw [Call.rs_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hctrRest j hj)))
  -- a node's slot from the cut up is in the nodes' buffer
  have hbuf : ∀ j i k, c.cut ≤ j → j ≤ h → i < 2 ^ (h - j) → k < 32 →
      InRange c.np (32 * c.len) (c.nodeAddr j i + BitVec.ofNat 64 k) := fun j i k hc hj hi hk => by
    have := idx_lt_len hN hc hj hi
    unfold NoWrap at hnw
    rw [inRange_iff hnw, Call.slot_toNat hN hnw hc hj hi hk]
    omega
  -- the bytes `Fr` lets change are the builder's nodes and counters
  have hslot : ∀ a, NodeSlots c.np { c.st with nodes := nd, units := us } a →
      InBuilder c.np uptr c.N c.cut a := by
    rintro a ⟨j, i, hc, hj, hi, -, hr⟩
    exact .inl ⟨j, i, ⟨hc, hj, hi⟩, by rw [nodeAddr_eq c.np hc]; exact hr⟩
  have hctr : ∀ a, c.Ctr a → InBuilder c.np uptr c.N c.cut a := by
    rintro a ⟨j, hj, hr⟩
    have hnwj : NoWrap (c.ups.getD j 0) (8 * unitCount c.st j) :=
      (hp.offStack (hrsC j hj)).1
    unfold NoWrap at hnwj
    rw [inRange_iff hnwj] at hr
    refine .inr ⟨j, (a.toNat - (c.ups.getD j 0).toNat) / 8, (hunits _ _).mpr ⟨hj, by omega⟩, ?_⟩
    unfold unitAddr
    rw [← hups j hj, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  have hout : ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder c.np uptr c.N c.cut a →
      d.dmem.get? a = c.m0.dmem.get? a := fun a hs hb =>
    hF a fun hw => hw.elim hs fun hw => hw.elim (fun h' => hb (hslot a h')) fun h' => hb (hctr a h')
  refine ⟨⟨rfl, rfl, fun j i hin k hk => ?_, fun j u hin k hk => ?_⟩, hout⟩
  · -- a node from the cut up
    obtain ⟨hc, hjl, hiw⟩ := hin
    have hj : j ≤ h := hlog ▸ hjl
    have hi : i < 2 ^ (h - j) := by rw [← shiftRight_two_pow hN hj]; exact hiw
    rw [nodeAddr_eq c.np hc]
    dsimp only
    rcases hv : nd j i with _ | v
    · -- unwritten: not written at the entry either, and its slot kept
      have hv0 : c.st.nodes j i = none := by
        rcases h0 : c.st.nodes j i with _ | v0
        · rfl
        · have := hgrow j i (by rw [h0]; rfl)
          change (nd j i).isSome = true at this
          rw [hv] at this; cases this
      have hr := hR.nodes_eq j i ⟨hc, hjl, hiw⟩ k hk
      rw [hv0, nodeAddr_eq c.np hc] at hr
      dsimp only at hr ⊢
      rw [← hr]
      have hin := hbuf j i k hc hj hi hk
      refine hF _ fun hw => ?_
      rcases hw with hw | ⟨j', i', hc', hj', hi', hs', hr'⟩ | ⟨j', hj', hr'⟩
      · exact (hp.offStack hrsN).2 _ hin hw
      · -- another written node's slot: the same node
        change c.cut ≤ j' at hc'
        change j' ≤ Nat.log2 c.N at hj'
        rw [hlog] at hj'
        change i' < c.N >>> j' at hi'
        rw [shiftRight_two_pow hN hj'] at hi'
        change InRange (c.nodeAddr j' i') 32 _ at hr'
        have ha' := Call.nodeAddr_toNat hN hnw hc' hj' hi'
        have := idx_lt_len hN hc' hj' hi'
        unfold NoWrap at hnw
        rw [inRange_iff (by rw [ha']; omega), ha', Call.slot_toNat hN hnw hc hj hi hk] at hr'
        have heq : idx c.N c.cut j i = idx c.N c.cut j' i' := by omega
        unfold idx at heq
        rw [hN] at heq
        obtain ⟨rfl, rfl⟩ := slot_inj hc hj hi hc' hj' hi' heq
        change (nd j i).isSome = true at hs'
        rw [hv] at hs'; cases hs'
      · -- a counter: apart from the nodes' buffer
        have hap := hp.pw'.2.1 _ (List.mem_cons_of_mem _ (hctrRest j' hj'))
        exact not_inRange_of_apart' hap hnw (hp.offStack (hrsC j' hj')).1 hin hr'
    · -- written: in its slot
      have hb := hNA j i v hc hjl hiw hv
      dsimp only
      rw [hb k (by rw [length_digestBytes]; exact hk), site_digestBytes v hk, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_digestBytes]; exact hk), Option.getD_some]
  · -- a unit's counter
    obtain ⟨hj, hu⟩ := (hunits j u).mp hin
    unfold unitAddr
    rw [← hups j hj]
    exact usizeAt_byte (hUA j hj u hu) hk

end

#guard_axioms repMem_of_mem

end ProverAsm.Commit.X64.Keep
