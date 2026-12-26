module

public import ProverAsm.Transcript.X64Tier.AddScalar.Slot

/-!
# `add_scalar`: the store, with room for the scalar

`stored_facts`: the state after the scalar's store from `join`. `room_leaf`: with 24 bytes free in
the proof's block, `slot`.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.sub InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

variable [Host] {k : Nat}


/-- The condition of the proof's room test (`jbe .LBB148_5`): fewer than 24 bytes free. -/
abbrev full : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23)).or
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23))

/-- The store's writes to the state: the limbs (ghosts 19 to 21) and the tag at lane `4 c`, the
count. -/
abbrev storedAt (c : Nat) (j : Nat) : Option (Sym × Nat) :=
  stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) (.var 19) (.var 20) (.var 21) c j

/-- **At the store's end, before the room test**: from `join` with `c` scalars waiting, the store
leaves the state `observed`, the rest of the `ProverState` as at the entry, and memory as at the
entry outside the stack and the state. -/
theorem stored_facts {c : Call} (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join (X c) (Pj c) g st) {cc : Nat} (hcc : (g 18).toNat = cc)
    {S : SState} {st' : MachineState} (hm : Match (join.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hlim1 : ∀ a, InLim (join.envAt k g st.data) lim a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Kept c.m0.dmem st'.data.dmem ∧
    SameOutside c.m0.dmem st'.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) ∧
    FsAt st'.data.dmem c.ps (observed c.sponge c.x) ∧
    BytesVecAt c.σ st.data.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧
    BytesVecAt c.σ st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧
    OpenAt c c.σ st'.data.dmem ∧ Limbs c.x g := by
  obtain ⟨⟨s, hfs, hlen, hobs⟩, hc4, hlimbs, hfine, -⟩ := hA.p
  rw [hcc] at hlen hc4
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  obtain ⟨hk, hs⟩ := hA.leaf hm hlim
  have hfine0 : SameOutside c.m0.dmem st.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :=
    hfine.mono fun a h => he.fine_in hA.fixed h
  have hfine' : SameOutside c.m0.dmem st'.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :=
    (hfine0.trans hs).mono fun a h => h.elim id (hlim1 a)
  have hav : ∀ p, (InRange c.stk.1 c.stk.2 p ∨ InRange c.ps stateSize p) →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) vecSize p ∧ ∀ b ∈ c.old, ¬InRange b.1 b.2 p :=
    fun p hp => ⟨fun h => (he.avoid p hp).2 (InRange.mono h (by decide)),
      fun b hb => (he.avoid p hp).1 b (Entry.old_mem b hb)⟩
  have hkst : Kept c.m0.dmem st.data.dmem := hA.kept
  refine ⟨hk, hfine', ?_, BytesVecAt.keep_proof he.ps.2.1 hkst hfine0 hav,
    BytesVecAt.keep_proof he.ps.2.1 hk hfine' hav, ?_, hlimbs⟩
  · have hxl : c.x.toBytes.length = 24 := length_toBytes c.x
    rw [← h5, ← hobs]
    exact fsAt_stored hm hA.wf rfl (by decide) hfs hlen hc4 hfw (fun t ht => (hlimbs t ht).1)
      (fun t ht => (hlimbs t ht).2.1) (fun t ht => (hlimbs t ht).2.2)
  · refine OpenAt.keep ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩ hk hfine'
      fun p hp => ⟨fun h => (he.avoid p hp).2 ?_, fun b hb => (he.avoid p hp).1 b ?_⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add]
      have nP := he.geo.2.2.1
      unfold NoWrap at nP
      have hPS : psSize = 288 := rfl
      have hPO : proofOff = 240 := rfl
      have hOO : openingsOff = 264 := rfl
      have hVS : vecSize = 24 := rfl
      unfold InRange
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [PsCall.oblocks, List.mem_append] at hb
      simp only [PsHeap.blocks, List.mem_append]
      rcases hb with hb | hb
      · exact .inl (.inr hb)
      · exact .inr hb

omit [Host] in
/-- The proof's capacity, pointer and length as an environment over the `ProverState` (region 1)
loads them. -/
theorem vec_loads {c : Call} {σ : RtState} {hv : VecHdr} [Kraken.Labels] {E : Env}
    (h : BytesVecAt σ E.mem0 (c.ps + BitVec.ofNat 64 proofOff) hv c.proof) (hb : E.base 1 = c.ps) :
    E.load 1 240 8 = hv.cap ∧ E.load 1 248 8 = hv.ptr ∧
      E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨h0, h8, h16, -⟩, -⟩ := h
  have e0 : c.ps + BitVec.ofNat 64 proofOff = E.base 1 + BitVec.ofNat 64 240 := by rw [hb]
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e0] at h0
  rw [e8] at h8
  rw [e16] at h16
  refine ⟨?_, ?_, load_of_wordAt h16⟩
  · rw [load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The ghosts at `slot` from a store leaf: region 3 the block's pointer plus the length, ghost 23
the length. -/
abbrev σRoom : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.load 1 248 8) (.load 1 256 8)), (23, .load 1 256 8)]

/-- **With room**: from the store's leaf at `.LBB148_6`, the proof's block has 24 bytes free;
`slot`, its region 3 in the proof's block. -/
theorem room_leaf (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st) {cc : Nat}
    (hcc : (g 18).toNat = cc) {S : SState} {st' : MachineState}
    (hm : Match (join.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + slot.i))
    (hcond : full.eval (join.envAt k g st.data) = false)
    (hok : edgeOk σRoom join slot 3 S [(1, 0, stateSize)] = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Eventually (step1 Host.exe) (Done c) st' := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; simp only [psSize, stateSize] at nw1g ⊢; omega
  have hlimOk : writesWithin S [(1, 0, stateSize)] = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨hk, hso, hfs', hvecSt, hvec', hopen, hlimbs⟩ := stored_facts he hA hcc hm
    (lim := [(1, 0, stateSize)]) hlimOk (fun a h => .inr (h5 ▸ inLim_single rfl nwS5 h)) hfw
  obtain ⟨hcap, hptr, hlen⟩ := vec_loads (E := join.envAt k g st.data) hvecSt h5
  have hle := hvecSt.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hroom : c.proof.length + scalarSize ≤ c.h.proof.cap.toNat := by
    by_contra hlt
    simp only [scalarSize] at hlt
    have : full.eval (join.envAt k g st.data) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcap, hlen]
      have hd : (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat =
          c.h.proof.cap.toNat - c.proof.length := by
        rw [BitVec.toNat_sub, hlenN]
        omega
      rcases Nat.lt_or_ge (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat 23 with h | h
      · rw [Bool.or_eq_true]
        exact .inl (decide_eq_true h)
      · have : c.h.proof.cap - BitVec.ofNat 64 c.proof.length = 23#64 :=
          BitVec.eq_of_toNat_eq (by rw [hd]; simp only [BitVec.toNat_ofNat]; omega)
        simp [this]
    rw [hcond] at this
    exact absurd this (by decide)
  have hob := VecHdr.block_of_lt (size := 1) (show c.proof.length < c.h.proof.cap.toNat by
    simp only [scalarSize] at hroom; omega)
  have hoL := he.ps.2.1.2.1 _ (by rw [hob]; exact List.mem_singleton_self _)
  have nwB : NoWrap c.h.proof.ptr c.h.proof.cap.toNat := by simpa using hoL.2.2
  have hXS : scalarSize = 24 := rfl
  have hslotN : (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length).toNat =
      c.h.proof.ptr.toNat + c.proof.length := toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  -- The old block is apart from the stack, the `ProverState` and the scalar.
  have hoM : (c.h.proof.ptr, 1 * c.h.proof.cap.toNat) ∈ c.h.blocks :=
    Entry.old_mem _ (by show _ ∈ c.h.proof.block 1; rw [hob]; exact List.mem_singleton_self _)
  obtain ⟨nS, nX, nP, -, -, -, -, -, -, -, aB⟩ := he.geo
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart c.h.proof.ptr c.h.proof.cap.toNat b n →
      Apart (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length) scalarSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have aStk : Apart c.h.proof.ptr c.h.proof.cap.toNat c.stk.1 c.stk.2 := by
    have h := (aB _ hoM).1
    unfold Apart at h ⊢
    simp only [Nat.one_mul] at h
    omega
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hσ22 : gOf σRoom (join.envAt k g st.data) 22 =
      c.h.proof.ptr + BitVec.ofNat 64 c.proof.length := by
    show BinOp.apply .add .W64 ((join.envAt k g st.data).load 1 248 8)
      ((join.envAt k g st.data).load 1 256 8) = _
    rw [hptr, hlen]
    rfl
  have hσ23 : gOf σRoom (join.envAt k g st.data) 23 = BitVec.ofNat 64 c.proof.length := hlen
  refine slot_spec hp he
    (hA.next (B := slot) hm hpc (σ := σRoom) (p := 3) (lim := [(1, 0, stateSize)]) hok ?fr
      (fun q hq => ?al) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => .inr (.inr (.inl (.inl (h5 ▸ InRange.mono
        (inLim_single rfl nwS5 h) (by decide))))))
      ⟨⟨⟨c.σ, c.h.proof, ?mid, hσ22⟩, hlimbs, hm.df.trans hA.p.2.2.2.2⟩, hσ23⟩).toRel
  case fr =>
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (slot.regions (gOf σRoom (join.envAt k g st.data)))[r]? = none :=
        List.getElem?_eq_none (by simp [slot, grown, afterDuplex, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (gOf σRoom (join.envAt k g st.data) 22, scalarSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hσ22]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_⟩
    · rw [addr_add]
      exact hoL.2.1 _ (by simp only [scalarSize] at hi; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (slot.regions (gOf σRoom (join.envAt k g st.data)))[r2]? = none :=
          List.getElem?_eq_none (by simp [slot, grown, afterDuplex, Cut.regions]; omega)
        rw [this] at hb2
        cases hb2
      interval_cases r2
      · have hb2' : some (g 17, frameSize + 8) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact aSlot (Apart.sub aStk.symm fs1 fs2).symm
      · have hb2' : some (g 5, psSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h5]
        exact aSlot (by
          have h := (he.psBlocks _ hoM).1
          unfold Apart at h ⊢
          simp only [Nat.one_mul] at h
          omega)
      · have hb2' : some (g 4, scalarSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (by
          have h := (aB _ hoM).2
          unfold Apart at h ⊢
          simp only [Nat.one_mul] at h
          omega)
  case al =>
    simp only [slot, List.mem_singleton] at hq
    subst hq
    obtain ⟨-, hptr', -⟩ := vec_loads (E := slot.envAt k (gOf σRoom (join.envAt k g st.data))
      st'.data) hvec' h5
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hptr']
    show c.h.proof.ptr + gOf σRoom (join.envAt k g st.data) 23 =
      gOf σRoom (join.envAt k g st.data) 22 + BitVec.ofInt 64 0
    rw [hσ22, hσ23, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  case mid =>
    exact {
      inv := c.rt.inv_frame c.σ _ _ he.inv fun p hp => hso p fun h => h.elim
        (fun h => he.stkNO p h hp) fun h => by
          obtain ⟨j, hj, rfl⟩ := InRange.exists h
          exact he.psNO j (by simp only [stateSize, psSize] at hj ⊢; omega) hp
      liveApart := LibcWitness.LiveApart.kept he.liveApart hk
      got := he.got_keep he.got hso
      threads := ⟨rfl, rfl⟩
      vecNO := fun p ⟨r, hr, hin⟩ => by
        rw [List.mem_singleton] at hr
        subst hr
        obtain ⟨j, hj, rfl⟩ := InRange.exists hin
        rw [addr_add]
        exact he.psNO _ (by simp only [proofOff, psSize] at hj ⊢; omega)
      own := fun p h => .inl h
      swap := fun b => ⟨fun h => if hb : b ∈ c.old then .inr hb else .inl ⟨h, hb⟩,
        fun h => h.elim (·.1) fun hb => (he.ps.2.1.2.1 b hb).1⟩
      moved := .inl rfl
      fs := hfs'
      vec := hvec'
      room := hroom
      openings := hopen.1
      oblocks := hopen.2.1
      slotsLen := he.ps.2.2.2.2.1
      slots := hopen.2.2
      disj := he.ps.2.2.2.2.2.2
      stkApart := fun b hb => (aB b (Entry.old_mem b hb)).1 }

end

end ProverAsm.Transcript.X64Tier.AddScalar
