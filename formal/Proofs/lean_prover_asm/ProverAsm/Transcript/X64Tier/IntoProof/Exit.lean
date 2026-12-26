module

public import ProverAsm.Transcript.X64Tier.IntoProof.Grow

/-!
# `into_proof`: its ends

The function ends with a `ret` (`At2.exit`) or with a tail jump to `free` (`At2.tail`: the
registers and the stack as at the entry, the return address in place). `Ctx.post_of` gives
`IntoProofPost` from the heap at the end: the result at `out` holding the proof and the openings,
the state's blocks other than the proof's taken back.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## A tail jump -/

/-- A leaf that jumps out of the function with the frame popped: RSP at the return address, the
callee-saved registers as at the entry, the writes in `lim`. -/
def tailOk (fsz : Nat) (A : Cut) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  (match S.reg .rsp with
    | some (.ptr r o) => (A.rs[r]?.map (·.1)) == some 17 && o == ((fsz : Nat) : Int)
    | _ => false) &&
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)) &&
    writesWithin S lim

/-- Two memories with the same 8 bytes at `a`, data memory: the same word. -/
theorem word_congr {d d' : DataMem} {a : BitVec 64} (hmap : Mapped d a 8)
    (he : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    word d' a = word d a := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, loadInt_of_get? d' a 8 _ fun i hi => (he i hi).trans (hget i hi)]

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState}

/-- **A tail jump's leaf**: RSP and the callee-saved registers as at the entry, and the frame. -/
theorem At2.tail {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hok : tailOk fsz A.toCut S lim = true) :
    rspOf st'.data = rspOf m0 ∧ SavedRel rel m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hsp, hcs⟩, hlim⟩ := hok
  have hk := hm.kept_ro hA.wf
  refine ⟨?_, SavedRel.of (fun q hq => ?_) (hA.kept.trans hk),
    (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun q h => ?_⟩
  · split at hsp
    · rename_i r o h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      obtain ⟨hr, rfl⟩ := hsp
      cases hq : A.rs[r]? with
      | none => rw [hq] at hr; cases hr
      | some q =>
        rw [hq] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        have hb : (A.envAt k g st.data).base r = g 17 := by
          show ((A.regions g)[r]?.map (·.1)).getD 0 = _
          rw [Cut.regions_get, hq, ← hr]
          rfl
        rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
        show (A.envAt k g st.data).base r + BitVec.ofInt 64 ((fsz : Nat) : Int) = _
        rw [hb, BitVec.ofInt_natCast, hA.fixed.base]
    · cases hsp
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q
  · rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (inLim_append.mpr (.inr h))

end

/-! ## The state's blocks -/

/-- A block of positive size on the right of a list of pairwise apart blocks is not on its left. -/
theorem not_mem_left {l1 l2 : List Region} (hp : (l1 ++ l2).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {x : Region} (hx : x ∈ l2) (hpos : 0 < x.2) : x ∉ l1 := fun h1 => by
  have := apart_self ((List.pairwise_append.mp hp).2.2 x h1 x hx)
  omega

theorem freedTo_succ {h : PsHeap} {i : Nat} (hi : i < h.slots.length) :
    freedTo h (i + 1) = freedTo h i ++ (slotOf h i).block 1 := by
  unfold freedTo slotOf
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hi, getD_of_lt _ hi]
  simp

theorem freedTo_all (h : PsHeap) : freedTo h h.slots.length = h.slots.flatMap (·.block 1) := by
  unfold freedTo
  rw [List.take_length]

theorem mem_freedTo {h : PsHeap} {i : Nat} {r : Region} (hr : r ∈ freedTo h i) :
    r ∈ h.slots.flatMap (·.block 1) := by
  unfold freedTo at hr
  obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨v, List.mem_of_mem_take hv, hr⟩

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {h : PsHeap} {m0 : MachineData}
  {freed : List Region} {d : DataMem} {a : BitVec 64} {bytes : List UInt8} {σ' : RtState}
  {hp : VecHdr}

/-- **The `Vec` moved**: its header copied to `b`, the runtime's memory, the block and the GOT slots
kept. -/
theorem HeapAt.move (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp) {d' : DataMem} {b : BitVec 64}
    (hk : Kept d d') (he : ∀ p, σ'.own p ∨ InRegions (hp.block 1) p → d'.get? p = d.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8,
      d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i))
    (hv : VecHdrAt d' b hp bytes.length) : HeapAt rt σ0 h m0 freed d' b bytes σ' hp :=
  { hH with
    inv := rt.inv_frame σ' d d' hH.inv fun p hp' => he p (.inl hp')
    apart := LibcWitness.LiveApart.kept hH.apart hk
    got := LibcWitness.GotSlots.frame hH.got hg
    keep := fun p hn hm => hk p (hH.keep p hn hm)
    vec := ⟨hv, fun c hc => ⟨(hH.vec.2.1 c hc).1, (hH.vec.2.1 c hc).2.1.of_kept hk,
      (hH.vec.2.1 c hc).2.2⟩, fun i hi => by
        rw [he _ (.inr (inBlock_of_lt (by have := hH.vec.1.2.2.2; omega)))]
        exact hH.vec.2.2 i hi⟩ }

end

/-! ## The postcondition -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- What `IntoProofPost` lets the function change: the runtime's memory, its stack, `out`, `ps`,
the state's blocks and what was not data memory. -/
abbrev PostR (S : Nat) (σ0 : RtState) (h : PsHeap) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ0.own p ∨ scratch m0 (intoProofStack S) p ∨
    (InRange (reg m0 .rdi) vecSize p ∨ InRange (reg m0 .rsi) psSize p ∨ InRegions h.blocks p) ∨
    (m0.dmem.get? p).isNone

/-- The outer memory and what was not data memory are among what the function may change. -/
theorem Ctx.postR_of_hp {p : BitVec 64} (hp : Out S σ0 h m0 p ∨ Unm m0 p) : PostR S σ0 h m0 p := by
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  rcases hp with (h1 | h1 | h1) | h1
  · exact .inl h1
  · refine .inr (.inl ?_)
    unfold scratch
    have hsn := hc.stackNw
    unfold NoWrap at hsn
    rw [inRange_iff (by omega)] at h1 ⊢
    rw [s1] at h1 ⊢
    omega
  · exact .inr (.inr (.inl (.inr (.inr h1))))
  · exact .inr (.inr (.inr h1))

/-- A limit in the frame below its saved registers' end, `ps` and `out`: among what the function
may change. -/
theorem Ctx.inLim_post {A : Cut2} (hrs : A.rs.take 3 = [(17, 88), (4, 288), (5, 24)]) {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 80)
    (h4 : g 4 = reg m0 .rsi) (h5 : g 5 = reg m0 .rdi) {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 80) ∨ (q.1 = 1 ∧ q.2.2 ≤ 288) ∨ (q.1 = 2 ∧ q.2.2 ≤ 24))
    {p : BitVec 64} (hin : InLim (A.envAt k g d) l p) : PostR S σ0 h m0 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hr : ∀ j, j < 3 → (A.envAt k g d).regions[j]? = (A.rs[j]?).map fun p => (g p.1, p.2) :=
    fun j _ => Cut.regions_get _ _ _
  have r0 : A.rs[0]? = some (17, 88) := by have := congrArg (·[0]?) hrs; simpa using this
  have r1 : A.rs[1]? = some (4, 288) := by have := congrArg (·[1]?) hrs; simpa using this
  have r2 : A.rs[2]? = some (5, 24) := by have := congrArg (·[2]?) hrs; simpa using this
  rcases hl q hq with ⟨e, hhi⟩ | ⟨e, hhi⟩ | ⟨e, hhi⟩
  · rw [e, hr 0 (by omega), r0] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    obtain ⟨f1, f2, -⟩ := hc.frame_toNat
    obtain ⟨s1, s2⟩ := hc.stack_toNat
    have hsn := hc.stackNw
    unfold NoWrap at hsn
    rw [h17, f1] at h1 h2
    refine .inr (.inl ?_)
    unfold scratch
    rw [inRange_iff (by omega), s1]
    omega
  · rw [e, hr 1 (by omega), r1] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hpn := hc.psNw
    unfold NoWrap at hpn
    rw [h4] at h1 h2
    exact .inr (.inr (.inl (.inr (.inl (by rw [inRange_iff hpn]; simp only [psSize]; omega)))))
  · rw [e, hr 2 (by omega), r2] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hon := hc.outNw
    unfold NoWrap at hon
    rw [h5] at h1 h2
    exact .inr (.inr (.inl (.inl (by rw [inRange_iff hon]; simp only [vecSize]; omega))))

omit [Host] hc in
/-- Two ranges that do not wrap, the first nonempty and none of its bytes in the second, are
apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h : ∀ i < n, ¬InRange b m (a + BitVec.ofNat 64 i)) : Apart a n b m := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  unfold NoWrap at ha hb
  by_cases hab : a.toNat ≤ b.toNat
  · have h0 := h (b.toNat - a.toNat) (by omega)
    rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)] at h0
    omega
  · have h0 := h 0 hn
    rw [inRange_iff hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    omega

omit [Host] hc in
theorem pushed_zero (O : List (List UInt8)) : pushed O 0 = O.reverse.flatten := by
  simp [pushed]

/-- **The postcondition**, from the heap at the end: the result at `out` holding the proof and the
openings, every block of the state but the proof's among the blocks taken back. -/
theorem Ctx.post_of {m' : MachineData} {freed : List Region} {σ' : RtState} {hp : VecHdr}
    (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m0.regs.get64 r) (hso : SameOutside m0.dmem m'.dmem (PostR S σ0 h m0))
    (hH : HeapAt rt σ0 h m0 freed m'.dmem (reg m0 .rdi) (proof ++ pushed O 0) σ' hp)
    (hf : ∀ r ∈ freed, r ∈ h.blocks) (hall : ∀ b ∈ h.blocks, b ∈ h.proof.block 1 ∨ b ∈ freed)
    (hdf : m'.df = false) : IntoProofPost rt S σ0 proof O h m0 m' := by
  -- The result's block: none of its bytes the function's own memory.
  have hblk : ∀ b ∈ hp.block 1, ∀ {q : BitVec 64} {n : Nat}, 0 < n → NoWrap q n →
      (∀ p, InRange q n p → Ours S m0 p) → Apart b.1 b.2 q n := fun b hb q n hn hq hO =>
    apart_of_bytes (block_pos hb) hn (hH.blockNw b hb) hq fun i hi hin =>
      hc.ours_not_src (freed := []) (by simp) (hO _ hin) (hH.origin b hb i hi)
  have hsO := hc.disj
  refine ⟨σ', hp, ⟨⟨hsv, hH.keep_rt hf⟩, hH.inv, hH.apart, hso, fun p ho => ?_, hH.got, hH.threads⟩, ?_, fun b => ?_,
    .inr fun b hb => ?_, ?no, ?disj, hdf⟩
  case no =>
    rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    exact hc.ours_not_src hf (.inr (.inl hin)) (hH.own p ho)
  case disj =>
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact hc.outNw
      · exact hc.stackNw
      · exact hH.blockNw r hr
    · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) ?_)
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · have := (List.pairwise_cons.mp hsO.2).1 (reg m0 .rdi, vecSize) (by simp)
          unfold Apart at this ⊢
          omega
        · have := hblk r hr (show 0 < vecSize by decide) hc.outNw fun p hp' => .inr (.inl hp')
          unfold Apart at this ⊢
          dsimp only at this ⊢
          omega
      · have := hblk r hr (by unfold intoProofStack; omega) hc.stackNw fun p hp' => .inl hp'
        unfold Apart at this ⊢
        simp only [stackRegion] at this ⊢
        omega
      · unfold VecHdr.block
        split <;> simp
  · rcases hH.own p ho with h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inr (.inr ⟨r, by simp [PsHeap.blocks, hr], h1⟩)))
    · exact .inr (.inr (.inr (.inr ⟨r, hf r hr, h1⟩)))
  · rw [← pushed_zero]
    exact hH.vec
  · rw [hH.swap b]
    have : b ∈ h.proof.block 1 ++ freed ↔ b ∈ h.blocks := by
      rw [List.mem_append]
      exact ⟨fun h1 => h1.elim (fun h2 => by simp [PsHeap.blocks, h2]) (hf b),
        hall b⟩
    rw [this]
  · refine ⟨(hH.vec.2.1 b hb).2.1, (hH.vec.2.1 b hb).2.2, fun i hi => ⟨?_, hH.block_not_own
      ⟨b, hb, inRange_self_add _ hi (by have := (hH.vec.2.1 b hb).2.2; unfold NoWrap at this; omega)⟩,
      fun hs => hc.ours_not_src (freed := []) (by simp) (.inl hs) (hH.origin b hb i hi)⟩⟩
    rcases hH.origin b hb i hi with h1 | h1 | h1 | ⟨r, hr, -⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
    · cases hr

/-- The state's blocks after the proof's are pairwise apart, the openings' first. -/
theorem Ctx.rest_pairwise :
    (h.openings.block vecSize ++ h.slots.flatMap (·.block 1)).Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  have hpw := hc.aparts.2.2.2.2.2.2
  unfold PsHeap.blocks at hpw
  rw [List.append_assoc] at hpw
  exact (List.pairwise_append.mp hpw).2.1

omit [Host] hc in
theorem freed_blocks {i : Nat} : ∀ r ∈ freedTo h i, r ∈ h.blocks := fun r hr => by
  simp only [PsHeap.blocks, List.mem_append]
  exact .inr (mem_freedTo hr)

/-- **Opening `i`'s block** is none of the other blocks of the state, nor among those freed before
it. -/
theorem Ctx.slot_fresh {i : Nat} (hi : i < O.length) {x : Region} (hx : x ∈ (slotOf h i).block 1) :
    x ∉ h.proof.block 1 ∧ x ∉ freedTo h i ∧ x ∉ h.openings.block vecSize := by
  have hs := hc.slots_len
  have hpos := block_pos hx
  have hpw := hc.aparts.2.2.2.2.2.2
  unfold PsHeap.blocks at hpw
  rw [List.append_assoc] at hpw
  have hdrop : x ∈ (h.slots.drop i).flatMap (·.block 1) := by
    rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons]
    unfold slotOf at hx
    rw [getD_of_lt _ (by omega)] at hx
    exact List.mem_append_left _ hx
  have hsl : x ∈ h.slots.flatMap (·.block 1) := by
    rw [← List.take_append_drop i h.slots, List.flatMap_append]
    exact List.mem_append_right _ hdrop
  have hrest := (List.pairwise_append.mp hpw).2.1
  refine ⟨not_mem_left hpw (List.mem_append_right _ hsl) hpos, fun hf => ?_,
    not_mem_left hrest hsl hpos⟩
  have hsp := (List.pairwise_append.mp hrest).2.1
  rw [← List.take_append_drop i h.slots, List.flatMap_append] at hsp
  exact not_mem_left hsp hdrop hpos hf

/-- The openings' block is not the proof's. -/
theorem Ctx.open_fresh {x : Region} (hx : x ∈ h.openings.block vecSize) :
    x ∉ h.proof.block 1 ∧ x ∉ h.slots.flatMap (·.block 1) := by
  have hpos : 0 < x.2 := by
    unfold VecHdr.block at hx
    split at hx
    · cases hx
    · rename_i hne
      rw [List.mem_singleton] at hx
      subst hx
      have : h.openings.cap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp only [vecSize]
      omega
  have hpw := hc.aparts.2.2.2.2.2.2
  unfold PsHeap.blocks at hpw
  rw [List.append_assoc] at hpw
  refine ⟨not_mem_left hpw (List.mem_append_left _ hx) hpos, fun hs => ?_⟩
  have := apart_self ((List.pairwise_append.mp hc.rest_pairwise).2.2 x hx x hs)
  omega

/-- **A byte of the openings' block**: no source, not the function's own memory, in no opening's
block. -/
theorem Ctx.open_bytes {p : BitVec 64} (hp : InRegions (h.openings.block vecSize) p) {i : Nat} :
    ¬OwnSrc σ0 h m0 (freedTo h i) p ∧ ¬Ours S m0 p ∧ ¬InRegions (h.slots.flatMap (·.block 1)) p := by
  obtain ⟨r, hr, hin⟩ := hp
  obtain ⟨hns, hno, -⟩ := hc.rd_not_src ⟨r, by simp [restBlocks, hr], hin⟩
  have hns' : ¬InRegions (h.slots.flatMap (·.block 1)) p := fun ⟨r2, hr2, hin2⟩ =>
    apart_not_both (hc.blockNw (by simp [PsHeap.blocks, hr])) (hc.blockNw (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inr hr2))
      ((List.pairwise_append.mp hc.rest_pairwise).2.2 r hr r2 hr2) hin hin2
  refine ⟨?_, hno, hns'⟩
  rintro (h1 | h1 | h1 | ⟨r2, hr2, hin2⟩)
  · exact hns (.inl h1)
  · exact hns (.inr (.inl h1))
  · exact hns (.inr (.inr (.inl h1)))
  · exact hns' ⟨r2, mem_freedTo hr2, hin2⟩

/-- **The runtime's precondition** for a call with RSP `o ≤ 80` below the entry's, and the callee's
scratch stack among what the function may change. -/
theorem Ctx.rtPre_of {d : MachineData} {o : Nat} (ho : o ≤ 80)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o) {freed : List Region}
    (hf : ∀ r ∈ freed, r ∈ h.blocks) {a : BitVec 64} {bytes : List UInt8} {σ' : RtState}
    {hp : VecHdr} (hH : HeapAt rt σ0 h m0 freed d.dmem a bytes σ' hp) :
    RtPre rt S σ' d ∧ ∀ p, scratch d S p → scratch m0 (intoProofStack S) p := by
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  obtain ⟨hst1, hst2, hmap⟩ := hc.stack
  have hsn := hc.stackNw
  unfold NoWrap at hsn
  have r0 := (rspOf m0).isLt
  have e1 : (rspOf d).toNat = (rspOf m0).toNat - o := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : (rspOf d - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - o - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e1]
    omega
  have hin : ∀ p, InRange (rspOf d - BitVec.ofNat 64 S) (S + 8) p →
      InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) (intoProofStack S + 8) p ∧
      (p.toNat < (rspOf d).toNat → scratch m0 (intoProofStack S) p) := by
    intro p hp'
    rw [inRange_iff (by omega), e2] at hp'
    unfold scratch
    rw [inRange_iff (by omega), inRange_iff (by omega), s1]
    omega
  refine ⟨⟨⟨by omega, by omega, fun i hi => ?_⟩, hH.inv, hH.apart, fun p hp' ho' => ?_, hH.got,
    fun l hl i hi hin' => hc.got_not_ours hl hi (.inl (hin _ hin').1)⟩,
    fun p hp' => (hin p (inRange_widen hp' (by omega))).2 ?_⟩
  · have e : rspOf d - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 (intoProofStack S) + BitVec.ofNat 64 (80 - o + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), e2, s1]
      omega
    rw [e]
    have hO : Ours S m0 (rspOf m0 - BitVec.ofNat 64 (intoProofStack S) + BitVec.ofNat 64 (80 - o + i)) :=
      .inl (inRange_self_add _ (by unfold intoProofStack; omega) (by omega))
    exact hH.keep _ (hc.ours_not_src hf hO) (hmap _ (by omega))
  · exact hc.ours_not_src hf (.inl (hin p hp').1) (hH.own p ho')
  · unfold scratch at hp'
    rw [inRange_iff (by omega), e2] at hp'
    omega

/-- The stack and the return slot of a call of the runtime from within the function are the function's own memory. -/
theorem Ctx.scratchRet_ours {d : MachineData} {o : Nat} (ho : o ≤ 80)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 o) {p : BitVec 64} (hp : scratchRet d S p) : Ours S m0 p := by
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  obtain ⟨hst1, hst2, -⟩ := hc.stack
  have hsn := hc.stackNw
  unfold NoWrap at hsn
  have r0 := (rspOf m0).isLt
  have e1 : (rspOf d).toNat = (rspOf m0).toNat - o := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : (rspOf d - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - o - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e1]
    omega
  unfold scratchRet at hp
  rw [inRange_iff (by omega), e2] at hp
  refine .inl ?_
  rw [inRange_iff (by omega), s1]
  omega

omit [Host] hc in
/-- A source of the heap is among what the function may change. -/
theorem src_post {freed : List Region} (hf : ∀ r ∈ freed, r ∈ h.blocks) {p : BitVec 64}
    (hs : OwnSrc σ0 h m0 freed p) : PostR S σ0 h m0 p := by
  rcases hs with h1 | h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩
  · exact .inl h1
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl (.inr (.inr ⟨r, by simp [PsHeap.blocks, hr], h1⟩))))
  · exact .inr (.inr (.inl (.inr (.inr ⟨r, hf r hr, h1⟩))))

/-- Every block of the state is the proof's, an opening's or the openings'. -/
theorem Ctx.blocks_cases {b : Region} (hb : b ∈ h.blocks) :
    b ∈ h.proof.block 1 ∨ b ∈ freedTo h O.length ∨ b ∈ h.openings.block vecSize := by
  rw [← hc.slots_len, freedTo_all]
  simp only [PsHeap.blocks, List.mem_append] at hb
  tauto

/-- **The end by `ret`**, the openings' block empty. -/
theorem Ctx.end_ret {d : MachineData} {σ' : RtState} {hp : VecHdr}
    (hsv : ∀ r, calleeSaved r = true → d.regs.get64 r = m0.regs.get64 r)
    (hso : SameOutside m0.dmem d.dmem (PostR S σ0 h m0))
    (hH : HeapAt rt σ0 h m0 (freedTo h O.length) d.dmem (reg m0 .rdi) (proof ++ pushed O 0) σ' hp)
    (hcap : h.openings.cap = 0) (hdf : d.df = false) : IntoProofPost rt S σ0 proof O h m0 d :=
  hc.post_of hsv hso hH freed_blocks (fun b hb => by
    rcases hc.blocks_cases hb with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · rw [block_nil hcap] at h1
      cases h1) hdf

/-- **The end by the tail jump to `free`** of the openings' block: `free` returns to the caller,
as `IntoProofPost` says. -/
theorem Ctx.end_free (hF : FreeSpec rt S) {st' : MachineState}
    (hpc : st'.pc = Kraken.label! "free") (hrsp : rspOf st'.data = rspOf m0)
    (hret : retOf st'.data = retOf m0) (hsv : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = m0.regs.get64 r)
    (hso : SameOutside m0.dmem st'.data.dmem (PostR S σ0 h m0)) {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 (freedTo h O.length) st'.data.dmem (reg m0 .rdi) (proof ++ pushed O 0)
      σ' hp)
    (hrdi : reg st'.data .rdi = h.openings.ptr) (hcap : h.openings.cap ≠ 0)
    (hdf : st'.data.df = false) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      IntoProofPost rt S σ0 proof O h m0 st.data) ∨ AtStop st) st' := by
  let blk : Region := (h.openings.ptr, vecSize * h.openings.cap.toNat)
  have hblk : blk ∈ h.openings.block vecSize := by
    rw [block_eq hcap]
    exact List.mem_singleton_self _
  have hbB : blk ∈ h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hblk)
  have hpos : 0 < blk.2 := by
    have : h.openings.cap.toNat ≠ 0 := fun h0 => hcap (BitVec.eq_of_toNat_eq (by simpa using h0))
    show 0 < vecSize * h.openings.cap.toNat
    simp only [vecSize]
    omega
  have hnw := hc.blockNw hbB
  obtain ⟨hof, hos⟩ := hc.open_fresh hblk
  have hlive : blk ∈ σ'.live := (hH.swap blk).mpr (.inl ⟨(hc.psAt.2.2.2.1 blk hblk).1, fun hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hof hm
    · exact hos (mem_freedTo hm)⟩)
  obtain ⟨hpre, hscr⟩ := hc.rtPre_of (o := 0) (by omega) (by rw [hrsp]; simp) freed_blocks hH
  have hfp : FreePre rt S σ' blk.2 st'.data ∧ st'.data.df = false :=
    ⟨⟨hpre, .inr ⟨by rw [hrdi]; exact hlive, by rw [hrdi]; exact (hH.apart.2.2 blk hlive).1,
      by
        rw [hrdi]
        exact ⟨hnw, fun j hj hs => (hc.open_bytes ⟨blk, hblk, inRange_self_add _ hj (by
          have := hnw; unfold NoWrap at this; omega)⟩ (i := 0)).2.1
            (hc.scratchRet_ours (o := 0) (by omega) (by rw [hrsp]; simp) hs)⟩⟩⟩, hdf⟩
  -- bytes of the result's header and block: not `free`'s to change
  have hbin : ∀ p, InRange blk.1 blk.2 p → ¬Ours S m0 p ∧ ¬OwnSrc σ0 h m0 [] p := fun p hin =>
    ⟨(hc.open_bytes ⟨blk, hblk, hin⟩ (i := 0)).2.1, (hc.open_bytes ⟨blk, hblk, hin⟩ (i := 0)).1⟩
  have hnb : blk ∉ hp.block 1 := fun hb =>
    (hbin _ (inRange_self_add _ hpos (by unfold NoWrap at hnw; omega))).2
      (hH.origin blk hb 0 hpos)
  have hstk : ∀ p, scratch st'.data S p → Ours S m0 p := fun p hs => by
    have := hscr p hs
    unfold scratch at this
    exact .inl (inRange_widen this (by omega))
  have hsafe : ∀ p, InRange (reg m0 .rdi) 24 p ∨ InRegions (hp.block 1) p →
      ¬scratch st'.data S p ∧ ¬InRange blk.1 blk.2 p ∧ ¬σ'.own p ∧ (st'.data.dmem.get? p).isSome := by
    intro p hp'
    rcases hp' with h1 | h1
    · have hon := hc.outNw
      obtain ⟨c, hcm, j, hj, rfl⟩ := inRegions_cases (bs := [(reg m0 .rdi, vecSize)]) ⟨_, List.mem_singleton_self _, h1⟩
        (fun c hc' => by rw [List.mem_singleton] at hc'; subst hc'; exact hon)
      rw [List.mem_singleton] at hcm
      subst hcm
      have ho : Ours S m0 (reg m0 .rdi + BitVec.ofNat 64 j) := ours_out hj
      refine ⟨fun hs => ?_, fun hb => (hbin _ hb).1 ho,
        fun h2 => hc.ours_not_src freed_blocks ho (hH.own _ h2), hH.keep _ (hc.ours_not_src freed_blocks ho) (hc.outMapped j hj)⟩
      have := hscr _ hs
      unfold scratch at this
      exact apart_not_both hc.stackNw hon hc.aparts.1 (inRange_widen this (by omega))
        (inRange_self_add _ hj (by simp only [vecSize] at hj; omega))
    · obtain ⟨c, hcm, j, hj, rfl⟩ := inRegions_cases h1 hH.blockNw
      have hsrc := hH.origin c hcm j hj
      have hno : ¬Ours S m0 (c.1 + BitVec.ofNat 64 j) := fun ho =>
        hc.ours_not_src (freed := []) (by simp) ho hsrc
      exact ⟨fun hs => hno (hstk _ hs), fun hb => (hbin _ hb).2 hsrc, hH.block_not_own h1,
        (hH.vec.2.1 c hcm).2.1 j hj⟩
  have hst : st' = ⟨st'.data, Kraken.label! "free"⟩ := by rw [← hpc]
  rw [hst]
  refine (hF σ' blk.2 st'.data hfp).mono fun st2 ⟨hpc2, hsp2, hpost, hdf2⟩ =>
    .inl ⟨hpc2.trans hret, by rw [hsp2, hrsp], ?_⟩
  obtain ⟨σ'', ⟨h0, -⟩ | ⟨-, hR, hl⟩⟩ := hpost
  · exact absurd (hrdi.symm.trans h0) (hc.nonNull blk hbB)
  rw [hrdi] at hR hl
  have hH2 := hH.free hpos hR hl hnb hsafe
  refine hc.post_of (fun r hr => (hR.1.1 r hr).trans (hsv r hr))
    ((hso.trans hR.2.2.2.1).mono fun p hp' => ?_) hH2 (fun r hr => ?_) (fun b hb => ?_) hdf2
  · rcases hp' with h1 | h1 | h1 | h1 | h1
    · exact h1
    · exact src_post freed_blocks (hH.own p h1)
    · exact .inr (.inl (hscr p h1))
    · exact .inr (.inr (.inl (.inr (.inr ⟨blk, hbB, h1⟩))))
    · exact src_post freed_blocks (hH.src h1)
  · rcases List.mem_append.mp hr with hr | hr
    · exact freed_blocks r hr
    · rw [List.mem_singleton] at hr
      rw [hr]
      exact hbB
  · rcases hc.blocks_cases hb with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (List.mem_append_left _ h1)
    · rw [block_eq hcap, List.mem_singleton] at h1
      exact .inr (List.mem_append_right _ (by rw [h1]; exact List.mem_singleton_self _))

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
