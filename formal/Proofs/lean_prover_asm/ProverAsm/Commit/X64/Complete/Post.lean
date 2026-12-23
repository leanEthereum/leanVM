module

public import ProverAsm.Commit.X64.Complete.Climb
public import ProverAsm.Commit.X64.Mem

/-!
# `MerkleBuilder::complete`: the builder at the return

`builderAt_of`: memory that holds the model's state `stc` (`Mem`) and is the entry's but on the stack, in
the slots of `stc`'s nodes and in the counters (`Fr`) holds the builder of `stc` (`BuilderAt`): the builder's
own bytes, the counters' outer box and the flags are the entry's. `frame_of`: such memory changed only in
the stack and `BuilderWrites` of `stc`.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Bytes kept -/

section
variable {d d' : DataMem} {R : BitVec 64 → Prop} (hR : ∀ a, R a → d'.get? a = d.get? a)
include hR

theorem bytes_tr {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hin : ∀ i < bs.length, R (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi => (hR _ (hin i hi)).trans (h i hi)

theorem usize_tr {a : BitVec 64} {v : Nat} (h : UsizeAt d a v)
    (hin : ∀ i < 8, R (a + BitVec.ofNat 64 i)) : UsizeAt d' a v :=
  ⟨h.1, bytes_tr hR h.2 fun i hi => hin i (by simpa [NativeRustc.length_wordBytes] using hi)⟩

theorem word_tr {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hin : ∀ i < n, R (a + BitVec.ofNat 64 i)) : WordAt d' a n v := by
  refine ⟨fun i hi => by rw [hR _ (hin i hi)]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  exact congrArg List.sum (List.map_congr_left fun i hi => by rw [hR _ (hin i (List.mem_range.mp hi))])

theorem mapped_tr {a : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hin : ∀ i < n, R (a + BitVec.ofNat 64 i)) : Mapped d' a n :=
  fun i hi => by rw [hR _ (hin i hi)]; exact h i hi

end

theorem length_stateBytes (s : KeccakState) : (stateBytes s).length = 200 := by
  unfold stateBytes
  have : ∀ l : List UInt64, (l.flatMap wordBytes).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons y l ih => rw [List.flatMap_cons, List.length_append, ih, NativeRustc.length_wordBytes,
        List.length_cons]; omega
  rw [this, Vector.length_toList]

/-! ## The builder's regions -/

namespace Call

variable {c : Call}

/-- The counters' boxes, the flags. -/
abbrev rest (c : Call) : List (BitVec 64 × Nat) :=
  (List.range c.ups.length).map (fun j ↦ (c.ups.getD j 0, 8 * unitCount c.st j)) ++ c.fp.toList

theorem rs_eq : c.rs = (c.p, builderBytes) :: (c.np, 32 * c.len) :: (c.up, 16 * c.ups.length) :: c.rest := by
  simp [Call.rs, builderRegions, Call.rest]

/-- The bytes `complete` reads and never writes: the builder's, the counters' outer box', the flags'. -/
def Ro (c : Call) (x : BitVec 64) : Prop :=
  InRange c.p builderBytes x ∨ InRange c.up (16 * c.ups.length) x ∨ ∃ f n, c.fp = some (f, n) ∧ InRange f n x

/-- A byte of the builder at an offset. -/
theorem ro_p (c : Call) {k i : Nat} (h : k + i < builderBytes) :
    c.Ro (c.p + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
  .inl (inRange_off c.p h)

end Call


namespace PreC

variable [Kraken.Labels] {c : Call} (hp : PreC c)
include hp

theorem pw' : (∀ r ∈ (c.np, 32 * c.len) :: (c.up, 16 * c.ups.length) :: c.rest, Apart c.p builderBytes r.1 r.2) ∧
    (∀ r ∈ (c.up, 16 * c.ups.length) :: c.rest, Apart c.np (32 * c.len) r.1 r.2) ∧
    (∀ r ∈ c.rest, Apart c.up (16 * c.ups.length) r.1 r.2) ∧
    c.rest.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have h := hp.pw
  rw [Call.rs_eq] at h
  simp only [List.pairwise_cons] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem offStack {r : BitVec 64 × Nat} (hr : r ∈ c.rs) : NoWrap r.1 r.2 ∧ ∀ x, InRange r.1 r.2 x → ¬scratch c.m0 c.S x := by
  obtain ⟨hnw, hap⟩ := hp.offRs r hr
  refine ⟨hnw, fun x h1 h2 => ?_⟩
  have hs := hp.stackOk
  unfold scratch at h2
  have hS : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S + 8) ≤ 2 ^ 64 := by
    rw [toNat_sub_ofNat hs.1]; have := hs.1; have := hs.2.1; omega
  have := not_inRange_of_apart' hap hnw hS h1
  apply this
  unfold InRange at h2 ⊢
  omega

/-- A slot of a node the model holds is in the nodes' buffer. -/
theorem slot_in {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder}
    (hst : ∃ nodes units, stc = { c.st with nodes, units }) {x : BitVec 64} (hx : NodeSlots c.np stc x) :
    InRange c.np (32 * c.len) x := by
  obtain ⟨nd, us, rfl⟩ := hst
  obtain ⟨j, i, hc, hj, hi, -, hr⟩ := hx
  have hnw : NoWrap c.np (32 * c.len) := (hp.offStack (r := (c.np, 32 * c.len)) (by rw [Call.rs_eq]; simp)).1
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  change c.cut ≤ j at hc
  change j ≤ Nat.log2 c.N at hj
  rw [hlog] at hj
  change i < c.N >>> j at hi
  rw [shiftRight_two_pow hN hj] at hi
  change InRange (c.nodeAddr j i) 32 x at hr
  have ha := Call.nodeAddr_toNat hN hnw hc hj hi
  have hl := idx_lt_len hN hc hj hi
  have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [ha]; omega), ha] at hr
  rw [inRange_iff hnw]
  omega

/-- **The bytes `complete` only reads are as at the entry.** -/
theorem ro_kept {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder}
    (hst : ∃ nodes units, stc = { c.st with nodes, units }) {d : MachineData} (hF : c.Fr stc d)
    {x : BitVec 64} (hx : c.Ro x) : d.dmem.get? x = c.m0.dmem.get? x := by
  obtain ⟨hpnp, hnpr, hupr, hrest⟩ := hp.pw'
  have mem : ∀ r ∈ c.rest, r ∈ c.rs := fun r hr => by rw [Call.rs_eq]; simp [hr]
  have hnwn : NoWrap c.np (32 * c.len) := (hp.offStack (r := (c.np, 32 * c.len)) (by rw [Call.rs_eq]; simp)).1
  have hfpl : ∀ f n, c.fp = some (f, n) → (f, n) ∈ c.fp.toList := fun f n he => by rw [he]; simp
  have hctr : ∀ j < c.ups.length, (c.ups.getD j 0, 8 * unitCount c.st j) ∈ c.rest := fun j hj =>
    List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hfp : ∀ f n, c.fp = some (f, n) → (f, n) ∈ c.rest := fun f n he =>
    List.mem_append_right _ (by rw [he]; simp)
  refine hF x fun hw => ?_
  -- Each region `complete` reads only: off the stack, apart from the buffer and the counters.
  have key : ∀ b n, (b, n) ∈ c.rs → InRange b n x → Apart b n c.np (32 * c.len) →
      (∀ j < c.ups.length, (b, n) ≠ (c.ups.getD j 0, 8 * unitCount c.st j) →
        Apart b n (c.ups.getD j 0) (8 * unitCount c.st j)) →
      (∀ j < c.ups.length, (b, n) ≠ (c.ups.getD j 0, 8 * unitCount c.st j)) → False := by
    intro b n hr hin hapn haps hne
    obtain ⟨hnw, hsc⟩ := hp.offStack hr
    rcases hw with hw | hw | ⟨j, hj, hw⟩
    · exact hsc x hin hw
    · exact not_inRange_of_apart' hapn hnw hnwn hin (hp.slot_in hN hst hw)
    · exact not_inRange_of_apart' (haps j hj (hne j hj)) hnw (hp.offStack (mem _ (hctr j hj))).1 hin hw
  rcases hx with hx | hx | ⟨f, n, he, hx⟩
  · refine key _ _ (by rw [Call.rs_eq]; exact List.mem_cons_self) hx (hpnp _ List.mem_cons_self)
      (fun j hj _ => hpnp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hctr j hj)))) fun j hj he' => ?_
    · have := hpnp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hctr j hj)))
      rw [← he'] at this
      unfold Apart at this
      unfold InRange at hx
      simp only [builderBytes] at this hx
      omega
  · refine key _ _ (by rw [Call.rs_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hx
      (Apart.symm (hnpr _ List.mem_cons_self)) (fun j hj _ => hupr _ (hctr j hj)) fun j hj he' => ?_
    have := hupr _ (hctr j hj)
    rw [← he'] at this
    simp only at this
    unfold Apart at this
    unfold InRange at hx
    omega
  · have hr := hfp f n he
    refine key _ _ (mem _ hr) hx (Apart.symm (hnpr _ (List.mem_cons_of_mem _ hr))) (fun j hj hne => ?_) fun j hj he' => ?_
    · have hpa := List.pairwise_append.mp hrest
      exact Apart.symm (hpa.2.2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ (hfpl f n he))
    · -- the flags are not a counters' box: they are apart from each, and nonempty
      have hpa := List.pairwise_append.mp hrest
      have := hpa.2.2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ (hfpl f n he)
      rw [← he'] at this
      unfold Apart at this
      unfold InRange at hx
      omega


/-- **The builder of the model's state at the return**: memory holding `stc`'s nodes and counters, as at
the entry but on the stack, in `stc`'s slots and in the counters. -/
theorem builderAt_of {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} {d : MachineData} (hM : c.Mem stc d)
    (hF : c.Fr stc d) (hk : Kept c.m0.dmem d.dmem) :
    BuilderAt d.dmem c.p 4 stc c.np c.up c.ups c.fp := by
  obtain ⟨hst, hNA, hUA⟩ := hM
  have hR : ∀ a, c.Ro a → d.dmem.get? a = c.m0.dmem.get? a := fun a ha => hp.ro_kept hN hst hF ha
  obtain ⟨hl, hpow, hcut, hleaf, ⟨cap, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩, h248, h256, h264, h312, h320, hnw, hmap,
    -, h272, h280, hlen, hups, hfp⟩ := hp.b
  have hp' := hp
  obtain ⟨nd, us, rfl⟩ := hst
  have u8 : ∀ {k v : Nat}, k + 8 ≤ builderBytes → UsizeAt c.m0.dmem (off c.p k) v → UsizeAt d.dmem (off c.p k) v :=
    fun hk' hu => usize_tr hR hu fun i hi => c.ro_p (by omega)
  refine ⟨hl, hpow, hcut, ?_, ⟨cap, ?_, ?_, ?_, hv4, hv5, hv6, hv7⟩, u8 (by decide) h248, u8 (by decide) h256,
    u8 (by decide) h264, u8 (by decide) h312, u8 (by decide) h320, hnw, hmap.of_kept hk, ?_, u8 (by decide) h272,
    u8 (by decide) h280, hlen, fun j hj => ⟨?_, ?_, fun u hu => ?_⟩, ?_⟩
  · unfold LeafHasherAt at hleaf ⊢
    obtain ⟨hrb, hif⟩ := hleaf
    refine ⟨u8 (by decide) hrb, ?_⟩
    split at hif
    · rw [ite_eq_left (by assumption)]
      refine ⟨usize_tr hR hif.1 fun i hi => .inl (inRange_add c.p (by simp [builderBytes]; omega)),
        bytes_tr hR hif.2 fun i hi => c.ro_p ?_⟩
      rw [length_stateBytes] at *
      simp only [builderBytes]; omega
    · rw [ite_eq_right (by assumption)]
      refine ⟨usize_tr hR hif.1 fun i hi => .inl (inRange_add c.p (by simp [builderBytes]; omega)),
        u8 (by decide) hif.2.1, bytes_tr hR hif.2.2 fun i hi => c.ro_p ?_⟩
      rw [length_stateBytes] at *
      simp only [builderBytes]; omega
  · exact u8 (by decide) hv1
  · exact usize_tr hR hv2 fun i hi => by show c.Ro (c.p + BitVec.ofNat 64 224 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i); rw [addr_add c.p 224 8]; exact c.ro_p (by simp [builderBytes]; omega)
  · exact usize_tr hR hv3 fun i hi => by show c.Ro (c.p + BitVec.ofNat 64 224 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i); rw [addr_add c.p 224 16]; exact c.ro_p (by simp [builderBytes]; omega)
  · intro j i v hc hj hi hv
    exact hNA j i v hc hj hi hv
  · exact usize_tr hR (hups j hj).1 fun i hi => .inr (.inl (inRange_off c.up (by omega)))
  · exact usize_tr hR (hups j hj).2.1 fun i hi => .inr (.inl (inRange_off c.up (by omega)))
  · have := hUA j hj u hu
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  · cases hf : c.fp with
    | none =>
      rw [hf] at hfp
      exact word_tr hR hfp fun i hi => c.ro_p (by simp [builderBytes]; omega)
    | some fn =>
      obtain ⟨f, n⟩ := fn
      rw [hf] at hfp
      obtain ⟨hw, h288, h296, hm⟩ := hfp
      exact ⟨word_tr hR hw fun i hi => c.ro_p (by simp [builderBytes]; omega), u8 (by decide) h288,
        u8 (by decide) h296, hm.of_kept hk⟩

omit [Kraken.Labels] hp in
/-- **The return's frame**: memory changed only on the stack and in `BuilderWrites` of the model's state. -/
theorem frame_of {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units }) {d : MachineData}
    (hF : c.Fr stc d) :
    SameOutside c.m0.dmem d.dmem fun a => scratch c.m0 c.S a ∨ BuilderWrites c.p c.np c.up c.ups stc a := by
  obtain ⟨nd, us, rfl⟩ := hst
  refine hF.mono fun a h => ?_
  rcases h with h | h | ⟨j, hj, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨(c.ups.getD j 0, 8 * unitCount c.st j), ?_, h⟩)
    simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

end PreC


end

end ProverAsm.Commit.X64.Complete
