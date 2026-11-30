module

public import X86.Pilot.LeafBalanceRootKit2

/-!
# `prove_balance`: pieces for writes into owned blocks

`Body.ownedKeep`: `Body` through writes to the stack and the owned blocks, data memory kept. `Own.keepK`: `Own` through
a change keeping the registry and data memory. `muByte`: the walks' test of `mu`'s low bit.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk esAt vecE)

@[expose] public section

/-- The walks' test of `mu`'s low bit (byte 0 of frame 80). -/
theorem muByte [Labels] (E : Env) {mu : Nat} (hmu : E.load 0 112 1 = BitVec.ofNat 64 (mu % 256)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 112 1) (.lit 1)) (.lit 0)).eval E = decide (mu % 2 = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hmu]
  simp only [low, ext, Width.bits]
  have : ((BitVec.ofNat 64 (mu % 256)).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).toNat = mu % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.and_one_is_mod]
    omega
  generalize (BitVec.setWidth 8 (BitVec.ofNat 64 (mu % 256)) &&& BitVec.setWidth 8 1#64) = X at this ⊢
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 X) = X := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := X.isLt
    omega
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    rw [h] at this
    simp at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [this, h]
    rfl

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHost] in
/-- **`Own` through a change** keeping the registry, data memory, the prover state's bytes and its vectors' blocks. -/
theorem Own.keepK {d d' : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') (hps : ∀ q, PsBytes d' (psR m) q → PsBytes d (psR m) q)
    (hpc : ∀ q, PsCap d' (psR m) q → PsCap d (psR m) q) : Own K m d' rs :=
  ⟨fun r hr h0 => by
    obtain ⟨o1, o2, o3⟩ := h.live r hr h0
    exact ⟨by rw [hl]; exact o1, o2.of_kept hk, o3⟩, h.new, h.sep, fun r hr i hi hp => h.ps r hr i hi (hps _ hp),
    fun r hr i hi hp => h.pc r hr i hi (hpc _ hp)⟩

/-- What a write to the stack or an owned block misses: the prover state's 280 bytes, the registry, the bytes `psOf`
reads, the prover state's vectors' blocks. -/
theorem owned_miss (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {rs : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem rs) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q ∨ ∃ r ∈ rs, InRange r.1 r.2 q) :
    ¬InRange (psR m) 280 q ∧ ¬InRange base size q ∧ ¬PsBytes st.data.dmem (psR m) q ∧
      ¬PsCap st.data.dmem (psR m) q := by
  rcases hq with hs | ⟨r, hr, hq⟩
  · exact ⟨LeafBalanceStepKit.stack_notPs hpre hs, LeafBalanceStepKit.stack_notBase hpre hs,
      fun h => (hbd.psS q h).2.1 hs, fun h => (hbd.pc q h).1 hs⟩
  · have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
    obtain ⟨-, -, rN⟩ := hown.live r hr h0
    have hoff : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := LeafBalanceFree.at_off
    have hi : (q - r.1).toNat < r.2 := hq
    refine ⟨LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := (psR m, 280)) (by simp) (by simp)) rN
      hpre.psN hq, fun hb => ?_, fun h => hown.ps r hr _ hi (by rw [show at' r.1 _ = q from hoff]; exact h),
      fun h => hown.pc r hr _ hi (by rw [show at' r.1 _ = q from hoff]; exact h)⟩
    have hs0 : size ≠ 0 := by unfold InRange at hb; omega
    exact LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := (base, size)) (by simp) hs0) rN base_nw hq hb

/-- **`Body` through writes to the stack and owned blocks**, data memory kept. -/
theorem Body.ownedKeep (hpre : Pre C I K m) {st st' : MachineState} (h : Body K m st) {rs : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem rs) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ ∃ r ∈ rs, InRange r.1 r.2 q)
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hk : Kept st.data.dmem st'.data.dmem)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = rspOf m - 8#64) (hdf : st'.data.df = m.df) :
    Body K m st' := by
  have hmiss := fun q hq => owned_miss hpre h hown (hX q hq)
  have hps : ∀ q, InRange (psR m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).1 hq
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => (hmiss _ hx).2.1 (inRange_add base_nw hi)
  have hag : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).2.2.1 hq
  have hpb : ∀ q, PsBytes st'.data.dmem (psR m) q ↔ PsBytes st.data.dmem (psR m) q :=
    ConstraintsProvePs.psBytes_congr hag
  have hmk : ∀ q, StackOpenHead.MkBytes st'.data.dmem (psR m) q ↔ StackOpenHead.MkBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.mk_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst : ∀ q, StackOpenHead.StBytes st'.data.dmem (psR m) q ↔ StackOpenHead.StBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.st_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inr (.inl (.inl hq))))
  refine LeafBalanceStepKit.Body.keep h (X := X) (fun q hq => ?_) hf (fun q _ _ hs => hk q hs) hsv hws ?_ ?_ hrsp
    hrbp hdf (fun q hq => ?_) (fun q hq => h.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr
      ((hst q).mp h))) (LeafBalanceStepKit.Body.pc_n4 h hps).1 (LeafBalanceStepKit.Body.pc_n4 h hps).2
    (LeafBalanceStepKit.Body.soMks h (LeafBalanceStepKit.hdr_of_280 hps) hmk).1
    (LeafBalanceStepKit.Body.soMks h (LeafBalanceStepKit.hdr_of_280 hps) hmk).2
  · rcases hX q hq with hs | ⟨r, hr, hq'⟩
    · exact .inr (.inl hs)
    · have hi : (q - r.1).toNat < r.2 := hq'
      have := hown.new r hr _ hi
      rw [show at' r.1 _ = q from LeafBalanceFree.at_off] at this
      rcases this with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr (.inr h'))))
  · refine StackOpenHead.psOk_keep2 h.psOk (fun q hq => hps q ?_) hk fun q _ => hlv q
    exact StackOpenPs.inR_shift (o := 232) (m := 48) hq (by decide)
  · rw [← h.ground]
    exact word_congr fun i hi => hps _ (inRange_add hpre.psN (by omega))
  · have hq' := (hpb q).mp hq
    obtain ⟨h1, h2, h3⟩ := h.psS q hq'
    exact ⟨by rw [hag q hq']; exact h1, h2, h3⟩

omit [XHost] in
/-- **A vector of levels one longer**: its header's capacity and pointer kept, its length one more, its first levels
and their blocks kept, the new top in place. -/
theorem levelsPush {d d' : DataMem} {v : BitVec 64} {ls : List (List V × Ones)} {lv : List V × Ones}
    (h : LevelsAt d v ls) (hcap : ls.length < capAt d v)
    (h0 : word d' v = word d v) (h8 : ptrAt d' v = ptrAt d v) (h16 : lenAt d' v = ls.length + 1)
    (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hm : Mapped d' (ptrAt d v) (capAt d v * 48))
    (hel : ∀ i < ls.length, Ag d d' (at' (ptrAt d v) (48 * i)) 48)
    (he : ∀ i < ls.length, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), Ag d d' r.1 r.2)
    (hle : ∀ i < ls.length, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), r.2 ≠ 0 → live d' r.1 = live d r.1)
    (htop : LvAt d' (at' (ptrAt d v) (48 * ls.length)) lv) :
    LevelsAt d' v (ls ++ [lv]) ∧
      levBlks d' v = levBlks d v ++ lvBlks d' (at' (ptrAt d v) (48 * ls.length)) := by
  obtain ⟨hv, hlen, hels⟩ := h
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hE : ∀ i (hi : i < ls.length), LvAt d' (at' (ptrAt d v) (48 * i)) ls[i] ∧
      lvBlks d' (at' (ptrAt d v) (48 * i)) = lvBlks d (at' (ptrAt d v) (48 * i)) := fun i hi =>
    LvAt.congr (hels i hi) (hel i hi) (he i hi) (hle i hi)
  refine ⟨⟨⟨by rw [h16, hc]; omega, by rw [hc]; exact hv.capOk, fun hc0 => ?_⟩, by
    rw [h16, List.length_append]; rfl, fun i hi => ?_⟩, ?_⟩
  · rw [hc] at hc0 ⊢
    rw [h8]
    obtain ⟨o1, o2, -, o4, o5, o6⟩ := hv.own hc0
    exact ⟨o1, by rw [hlv hc0]; exact o2, hm, o4, o5, o6⟩
  · rw [h8]
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ls.length
    · rw [List.getElem_append_left hlt]; exact (hE i hlt).1
    · obtain rfl : i = ls.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using htop
  · unfold levBlks
    rw [h16, List.range_succ, List.flatMap_append, h8, hlen]
    have hb : blkR d' v 48 = blkR d v 48 := by simp only [blkR, blkAt, capAt, h0, h8]; rfl
    rw [hb, flatMap_congr' fun i hi => (hE i (List.mem_range.mp hi)).2]
    simp

omit [XHost] in
/-- **The top pushed back alone**: its values' header rewritten as it was, its runs empty. -/
theorem lvTop {d d' : DataMem} {a : BitVec 64} {vs : List V} (hv : VecAt d a 16) (he : vecE d a = vs)
    (w0 : word d' a = word d a) (w8 : ptrAt d' a = ptrAt d a) (w16 : lenAt d' a = lenAt d a)
    (hb : Ag d d' (ptrAt d a) (capAt d a * 16))
    (hl : capAt d a ≠ 0 → live d' (ptrAt d a) = live d (ptrAt d a))
    (r0 : word d' (at' a 24) = 0#64) (r16 : word d' (at' a 40) = 0#64) :
    LvAt d' a (vs, []) ∧ lvBlks d' a = [blkR d a 16, (ptrAt d' (at' a 24), 0)] := by
  have hc : capAt d' (at' a 24) = 0 := by unfold capAt; rw [r0]; rfl
  have hl0 : lenAt d' (at' a 24) = 0 := by
    unfold lenAt; rw [show at' a 24 + BitVec.ofNat 64 16 = at' a 40 from at_at _ _ _, r16]; rfl
  refine ⟨⟨vecAt_move hv (by decide) w0 w8 (Nat.le_of_eq w16) hl hb fun hc => (hv.own hc).2.2.2.2.2,
    by rw [vecE_move hv w8 w16 (by rw [Nat.mul_comm]; exact hb)]; exact he,
    ⟨⟨by rw [hl0, hc]; exact Nat.le_refl _, by rw [hc]; decide, fun h => absurd hc h⟩, by rw [hl0]; rfl⟩⟩, ?_⟩
  have hbv : blkR d' a 16 = blkR d a 16 := by simp only [blkR, blkAt, capAt, w0, w8]; rfl
  unfold lvBlks
  rw [hbv]
  simp only [blkR, blkAt, hc, ite_true]

end

end

end X86.Pilot.LeafBalanceRoot
