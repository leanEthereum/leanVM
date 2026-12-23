module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.Keep.Builder
public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Contract.Commit.MerkleSinkSim

/-!
# `commit_keeping`'s windows: the builder's state `J`

The fragment's loop takes the Merkle builder's state after `i` windows as a relation `J os i σ lines d`
(`JRel`), indexed by the other blocks `os` (the window's buffer, the table's). `JInst … pin` is the instance at
the blocks `pin` (`JPins`): the builder's buffers, the table's and the window's, which `malloc` hands out before
the windows. `J` pins them because the Merkle sink's job is fixed across the windows and reads them: its
invariant the builder's nodes and counters, its `Arena` the start's changeable memory but the builder's and the
table's blocks, and its model places the flags' block in the window's buffer.

The flags' placement. `TransformPre` keeps the job's bytes (`Jb`) off the window's words, which are the whole
buffer (`8 · winWords` bytes, `a.w` the buffer). So the model's flags lie inside that range, and `Jb` holds the
builder's flags' pointer word, not the flag bytes: the flags' block is a block the claims allocate (`B` of
`SinkAdmissible`'s `UpToBlocks` and `ConfinedB`), which the job's heap `H` lists, not a byte of `Jb`. `J` pins
only the buffer's address (`pin.buf`), not its bytes.

- `os` is `pin.os m0`, and the builder's buffers are `pin.np`, `pin.up`, `pin.ups`.
- `JRt`: the runtime's part. The live blocks apart from the runtime's memory and each other and mapped
  (`LiveApart`), memory mapped since the start, and the runtime owning only what it could change at the start
  (`RtMem` of the start's runtime and scratch lines).
- `BlocksOk`: the builder's regions but its slot (its buffers and, once allocated, its flags) pairwise apart,
  each live, new since the start or a start line, made of what the runtime could change at the start, off the
  scratches' lines, apart byte by byte from each block of `os`.
- the builder at `1344(%rsp)` (`BuilderAt`), its flags (`FlagsAt`), and the model's part `Model i st done d`,
  a parameter that reads only the builder's slot and regions (`ModelFrame`).

The bridge's frame obligations hold for it: `jFrame` (`JFrame`: `J` reads no protected byte but the
builder's slot) and `jFree` (`JFree`: `J` across `free` of one of `os`). The builder's slot is protected
(`hslot`), which the assembly has from `CommitPre` (`prot_frame`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-! ## The builder in a memory that agrees on its regions -/

section
variable {d d' : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat} {st : Builder}
  {fp : Option (BitVec 64 × Nat)}

/-- The nodes `st` holds, from the cut up, are in a memory that agrees on the nodes' buffer. -/
theorem nodes_agree (hB : BuilderAt d p lanes st np up ups fp)
    (ha : ∀ a, InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) a → d'.get? a = d.get? a) :
    ∀ j i v, st.cut ≤ j → j ≤ Nat.log2 st.numLeaves → i < st.width j → st.nodes j i = some v →
      BytesAt d' (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i))) (LeanVM.Protocol.KeccakHash.digestBytes v) := by
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, -, -, hnw, -, hnodes, -⟩ := hB
  intro j i v hcj hjl hiw hv t ht
  rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht
  have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
  have hsl := ProverAsm.Commit.X64.Absorb.slot_lt (k := K) (c := st.cut) hcj hjK
    (by simp only [Builder.width, hK] at hiw; exact hiw)
  rw [← hK] at hsl
  unfold NoWrap at hnw
  rw [← hnodes j i v hcj hjl hiw hv t (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact ht)]
  refine ha _ ?_
  simp only [off]
  rw [addr_add]
  exact ProverAsm.Commit.X64.Absorb.inRange_add (by omega) (by omega)

/-- **The builder in a memory that agrees on its regions** and keeps the mapped memory. -/
theorem builderAt_congr (hB : BuilderAt d p lanes st np up ups fp) (hk : Kept d d')
    (ha : ∀ a, InRegions (builderRegions p np up ups fp st) a → d'.get? a = d.get? a) :
    BuilderAt d' p lanes st np up ups fp := by
  have hreg : ∀ r ∈ builderRegions p np up ups none st, r ∈ builderRegions p np up ups fp st := by
    intro r hr
    simp only [builderRegions, Option.toList_none, List.append_nil] at hr
    simp only [builderRegions]
    exact List.mem_append_left _ hr
  have hnp : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈ builderRegions p np up ups fp st := by
    simp [builderRegions]
  have hn := nodes_agree hB fun a h => ha a ⟨_, hnp, h⟩
  cases fp with
  | none =>
    exact builderAt_agree hB hk (fun a ⟨r, hr, h⟩ => ha a ⟨r, hreg r hr, h⟩) hn
  | some f =>
    obtain ⟨f, n⟩ := f
    have hp : ∀ i < 328, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi =>
      ha _ ⟨(p, builderBytes), by simp [builderRegions], ProverAsm.Commit.X64.Absorb.inRange_add hi (by omega)⟩
    have hol : OnceLockAt d (off p 288) (some (f, n)) := by
      obtain ⟨w, u0, u8, hm⟩ := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨by rw [ProverAsm.Commit.X64.Finish.off_off]; exact w, u0,
        by rw [ProverAsm.Commit.X64.Finish.off_off]; exact u8, hm⟩
    have hol' : OnceLockAt d' (off p 288) (some (f, n)) :=
      ProverAsm.Commit.X64.Absorb.onceLockAt_of_agree hol (fun i hi => by
        simp only [off]; rw [addr_add]; exact hp _ (by omega)) hk
    exact ProverAsm.Commit.X64.Absorb.builderAt_transport hB rfl rfl rfl rfl rfl
      (fun i hi _ => hp i hi)
      (fun a ⟨r, hr, h⟩ _ => ha a ⟨r, hreg r (List.mem_of_mem_tail (List.mem_of_mem_tail hr)), h⟩) hk hn hol'

/-- **The flags in a memory that agrees on the flags' block.** -/
theorem flagsAt_congr {done : Nat → Bool} (hF : FlagsAt d st fp done)
    (ha : ∀ f, fp = some f → ∀ a, InRange f.1 f.2 a → d'.get? a = d.get? a) (hnw : ∀ f, fp = some f → NoWrap f.1 f.2) :
    FlagsAt d' st fp done := by
  obtain ⟨hc, hF⟩ := hF
  refine ⟨hc, ?_⟩
  cases fp with
  | none => exact hF
  | some f =>
    obtain ⟨f, n⟩ := f
    obtain ⟨b, h1, h2, h3, h4, h5⟩ := hF
    refine ⟨b, h1, h2, fun g hg => ?_, h4, h5⟩
    rw [← h3 g hg]
    have := hnw _ rfl
    unfold NoWrap at this
    simp only [off]
    exact ha _ rfl _ (ProverAsm.Commit.X64.Absorb.inRange_add hg (by omega))

end

/-! ## The instance -/

section
variable [Kraken.Labels]

/-- **The runtime's part of `J`**: the live blocks apart from the runtime's memory and each other and mapped,
memory mapped since the start, the runtime owning and the scratches' lines holding only what the runtime could
change at the start. -/
def JRt (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  LiveApart σ d.dmem ∧ Kept m0.dmem d.dmem ∧ (∀ a, σ.own a → RtMem σ0 T sc.lines m0.dmem a) ∧
    ∀ i < T, ∀ a, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 a → RtMem σ0 T sc.lines m0.dmem a

/-- **The builder's blocks** `rs`: pairwise apart; each of a byte or more live, new since the start or a start
line, made of what the runtime could change at the start, off the scratches' lines and apart from each block of
`os` of a byte or more. -/
def BlocksOk (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (os : List (BitVec 64 × Nat))
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  rs.Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ∧
    ∀ r ∈ rs, 0 < r.2 → r ∈ σ.live ∧ (r ∉ σ0.live ∨ r ∈ sc.blocks T) ∧
      (∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a) ∧ OffLines T lines r ∧
      ∀ o ∈ os, 0 < o.2 → Apart r.1 r.2 o.1 o.2

omit [Kraken.Labels] in
/-- A block of a byte or more apart from each block of `os` is none of them. -/
theorem not_mem_of_apart {r : BitVec 64 × Nat} {os : List (BitVec 64 × Nat)} (h0 : 0 < r.2)
    (h : ∀ o ∈ os, 0 < o.2 → Apart r.1 r.2 o.1 o.2) : r ∉ os := fun hr => by
  have := h r hr h0
  unfold Apart at this
  omega

/-- **The model's part reads only the builder**: it holds of a memory that agrees on the builder's slot and
regions and keeps the mapped memory. -/
def ModelFrame (Model : Nat → Builder → (Nat → Bool) → DataMem → Prop) : Prop :=
  ∀ i st done (p np up : BitVec 64) ups fp (d d' : DataMem), Model i st done d → Kept d d' →
    (∀ a, InRegions (builderRegions p np up ups fp st) a → d'.get? a = d.get? a) → Model i st done d'

/-- **`commit_keeping`'s `J` at the blocks `pin`**: after `i` windows, the other blocks `pin`'s, not
wrapping around, the runtime's part (`JRt`); the builder at `1344(%rsp)` over `pin`'s buffers in a state
`st` with its flags `done`, its regions but its slot the builder's blocks (`BlocksOk`), and the model's part. -/
def JInst (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (Model : Nat → Builder → (Nat → Bool) → DataMem → Prop) (pin : JPins) : JRel :=
  fun os i σ lines d => os = pin.os m0 ∧ (∀ o ∈ os, 0 < o.2 → NoWrap o.1 o.2) ∧ JRt σ0 T sc m0 σ lines d ∧
    ∃ st fp done, BuilderAt d.dmem (frameAt m0 1344) lanes st pin.np pin.up pin.ups fp ∧
      FlagsAt d.dmem st fp done ∧
      BlocksOk σ0 T sc m0 os σ lines (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st).tail ∧
      Model i st done d.dmem

omit [Kraken.Labels] in
/-- What the runtime could change at the start is no protected byte. -/
theorem rtMem_not_prot {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BitVec 64}
    (h : RtMem σ0 T sc.lines m0.dmem a) : ¬ Prot σ0 T sc m0 a := fun ⟨h1, h2, h3⟩ => by
  rcases rtMem_out h with h | h | h
  · exact h1 h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none] at h; rw [h] at h2; exact absurd h2 (by decide)
  · exact h3 h

omit [Kraken.Labels] in
/-- The builder's regions are its slot and the tail. -/
theorem inRegions_builder {p np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    {st : Builder} {a : BitVec 64} (h : InRegions (builderRegions p np up ups fp st) a) :
    InRange p builderBytes a ∨ ∃ r ∈ (builderRegions p np up ups fp st).tail, InRange r.1 r.2 a := by
  obtain ⟨r, hr, ha⟩ := h
  have e : builderRegions p np up ups fp st = (p, builderBytes) :: (builderRegions p np up ups fp st).tail := rfl
  rw [e] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl ha
  · exact .inr ⟨r, hr, ha⟩

omit [Kraken.Labels] in
/-- A byte of a region holds a byte only if the region has one. -/
theorem pos_of_inRange {b : BitVec 64} {n : Nat} {a : BitVec 64} (h : InRange b n a) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h

variable {σ0 : RtState} {T : Nat} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
  {Model : Nat → Builder → (Nat → Bool) → DataMem → Prop} {pin : JPins}

omit [Kraken.Labels] in
/-- **The builder's part of `J` in a memory that agrees on its slot and regions**, its flags' block not wrapping
around. -/
theorem builder_congr {i : Nat} {d d' : DataMem} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} (hM : ModelFrame Model)
    (hB : BuilderAt d (frameAt m0 1344) lanes st np up ups fp) (hF : FlagsAt d st fp done)
    (hMd : Model i st done d) (hk : Kept d d') (hnw : ∀ f, fp = some f → NoWrap f.1 f.2)
    (ha : ∀ a, InRegions (builderRegions (frameAt m0 1344) np up ups fp st) a → d'.get? a = d.get? a) :
    BuilderAt d' (frameAt m0 1344) lanes st np up ups fp ∧ FlagsAt d' st fp done ∧ Model i st done d' :=
  ⟨builderAt_congr hB hk ha, flagsAt_congr hF (fun f hf a hin => ha a ⟨f, by subst hf; simp [builderRegions], hin⟩) hnw,
    hM _ _ _ _ _ _ _ _ _ _ hMd hk ha⟩

omit [Kraken.Labels] in
/-- The flags' block, a builder's block (`BlocksOk`), does not wrap around. -/
theorem flags_noWrap {os : List (BitVec 64 × Nat)} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {st : Builder}
    (hla : LiveApart σ d) (hO : BlocksOk σ0 T sc m0 os σ lines (builderRegions (frameAt m0 1344) np up ups fp st).tail) :
    ∀ f, fp = some f → NoWrap f.1 f.2 := fun f hf => by
  subst hf
  by_cases h0 : 0 < f.2
  · exact (hla.2.2 f (hO.2 f (by simp [builderRegions]) h0).1).2.1
  · unfold NoWrap; have := f.1.isLt; omega

omit [Kraken.Labels] in
/-- The live blocks apart from the runtime's memory and each other and mapped, in a memory that keeps the
mapped memory. -/
theorem LiveApart.kept {σ : RtState} {d d' : DataMem} (h : LiveApart σ d) (hk : Kept d d') : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk _ ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

omit [Kraken.Labels] in
/-- **`J` reads no protected byte but the builder's slot** (`JFrame`). -/
theorem jFrame (hM : ModelFrame Model) :
    JFrame σ0 T sc m0 (JInst σ0 T sc lanes m0 Model pin) := by
  intro os i σ lines d d' ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, hB, hF, hO, hMd⟩ hk hs
  have ha : ∀ a, InRegions (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st) a →
      d'.dmem.get? a = d.dmem.get? a := fun a hin => by
    rcases inRegions_builder hin with hsl | ⟨r, hr, hra⟩
    · exact hs a fun h => h.2 hsl
    · exact hs a fun h => rtMem_not_prot ((hO.2 r hr (pos_of_inRange hra)).2.2.1 a hra) h.1
  obtain ⟨hB', hF', hM'⟩ := builder_congr hM hB hF hMd hk (flags_noWrap hla hO) ha
  exact ⟨hos, hnwo, ⟨LiveApart.kept hla hk, fun a h => hk a (hk0 a h), hown, hlines⟩, st, fp, done, hB', hF', hO, hM'⟩

omit [Kraken.Labels] in
/-- No byte is in two live blocks. -/
theorem live_apart_byte {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) {a : BitVec 64} (h1 : InRange b.1 b.2 a)
    (h2 : InRange c.1 c.2 a) : False :=
  ProverAsm.Contract.Commit.Merkle.not_inRange_both
    (ProverAsm.Runtime.pairwise_of_mem (fun x y h => by unfold Apart at h ⊢; omega) hla.2.1 hb hc hne)
    (hla.2.2 b hb).2.1 (hla.2.2 c hc).2.1 h1 h2

/-- **`J` across `free` of one of the other blocks** (`JFree`), the builder's slot protected: the runtime's
writes miss the builder's slot (protected) and its blocks (live, apart from the block freed), the builder's
blocks stay live. -/
theorem jFree {rt : Runtime} {Sr : Nat} (hM : ModelFrame Model)
    (hslot : ∀ a, InRange (frameAt m0 1344) 328 a → Prot σ0 T sc m0 a) :
    JFree rt Sr σ0 T sc m0 (JInst σ0 T sc lanes m0 Model pin) := by
  intro os i σ σ' lines d d' bb G ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, hB, hF, hO, hMd⟩ hbb hfb hG
    hsc hpost hkeep
  obtain ⟨hsv, -, hla', hs, hown', -⟩ := hpost
  have hk : Kept d.dmem d'.dmem := hsv.2
  -- a byte mapped at the start is mapped at `d`
  have hmap : ∀ a, (d.dmem.get? a).isNone → RtMem σ0 T sc.lines m0.dmem a := fun a h => by
    refine .inr (.inl ?_)
    cases hm : m0.dmem.get? a with
    | none => rfl
    | some v =>
      have := hk0 a (by rw [hm]; rfl)
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this; exact absurd this (by decide)
  have hgift : ∀ a, G a → RtMem σ0 T sc.lines m0.dmem a := fun a hg =>
    (hfb.byte (hG a hg)).elim (fun h => .inl h) fun h => .inr (.inl h)
  have ha : ∀ a, InRegions (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st) a →
      d'.dmem.get? a = d.dmem.get? a := fun a hin => by
    refine hs a fun hw => ?_
    rcases inRegions_builder hin with hsl | ⟨r, hr, hra⟩
    · have hp := hslot a hsl
      rcases hw with ho | hw | hg | hu
      · exact rtMem_not_prot (hown a ho) hp
      · exact (hsc a hw).2 hsl
      · exact rtMem_not_prot (hgift a hg) hp
      · exact rtMem_not_prot (hmap a hu) hp
    · obtain ⟨hrl, -, hrm, -, hro⟩ := hO.2 r hr (pos_of_inRange hra)
      rcases hw with ho | hw | hg | hu
      · obtain ⟨k, hk', rfl⟩ := Fragment.off_of_inRange (hla.2.2 r hrl).2.1 hra
        exact hla.1 r hrl k hk' ho
      · exact rtMem_not_prot (hrm a hra) (hsc a hw).1
      · exact live_apart_byte hla hrl hfb.1 (fun e => not_mem_of_apart (pos_of_inRange hra) hro (e ▸ hbb)) hra (hG a hg)
      · obtain ⟨k, hk', rfl⟩ := Fragment.off_of_inRange (hla.2.2 r hrl).2.1 hra
        have := (hla.2.2 r hrl).1 k hk'
        rw [Option.isNone_iff_eq_none] at hu
        rw [hu] at this; exact absurd this (by decide)
  obtain ⟨hB', hF', hM'⟩ := builder_congr hM hB hF hMd hk (flags_noWrap hla hO) ha
  refine ⟨hos, hnwo, ⟨hla', fun a h => hk a (hk0 a h), fun a ho => ?_, hlines⟩, st, fp, done, hB', hF',
    ⟨hO.1, fun r hr h0 => ?_⟩, hM'⟩
  · rcases hown' a ho with h | h | h
    · exact hown a h
    · exact hmap a h
    · exact hgift a h
  · obtain ⟨hrl, h1, h2, h3, h4⟩ := hO.2 r hr h0
    exact ⟨hkeep r hrl fun e => not_mem_of_apart h0 h4 (e ▸ hbb), h1, h2, h3, h4⟩

omit [Kraken.Labels] in
/-- A byte of the start lines' blocks (`Scratches.blocks`) is one of a start line's. -/
theorem line_of_blocks {sc : Scratches} {T : Nat} {a : BitVec 64} (h : InRegions ([] ++ sc.blocks T) a) :
    ∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 a := by
  obtain ⟨r, hr, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ : ∃ i < T, lineBlock (sc.lines i) = r := by simpa [Scratches.blocks] using hr
  exact ⟨i, hi, ha⟩

/-- **`J` before the first window** (`JStart`), at the blocks `pin` with the model's part `Mf pin`: `new`'s
builder (`builder0`, its flags not allocated, no block done), its buffers handed out along the fragment and
apart from the other blocks, the model's part at the new builder. -/
theorem jStart {rt : Runtime} {pool wp cell : BitVec 64}
    {Mf : JPins → Nat → Builder → (Nat → Bool) → DataMem → Prop}
    (hM0 : ∀ pin d, Mf pin 0 (builder0 lanes m0) (fun _ => false) d) :
    JStart rt σ0 T pool wp cell lanes sc m0 fun pin => JInst σ0 T sc lanes m0 (Mf pin) pin := by
  intro pin σ d hD hk ⟨hB, hfr, hpw⟩ hoff hos hnwo
  refine ⟨rfl, hnwo, ⟨hD.1.2.1, hk, fun a ho => ?_, fun i hi a ha => .inr (.inr ⟨i, hi, ha⟩)⟩,
    builder0 lanes m0, none, fun _ => false, hB, flagsAt_new _ _ _ _ _ _, ⟨hpw, fun r hr h0 => ?_⟩,
    hM0 _ _⟩
  · rcases hD.2.2.2.2.2.2 a ho with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (line_of_blocks h))
  · have hf := hfr r hr h0
    exact ⟨hf.1, .inl hf.2.1, fun a ha => (hf.byte ha).elim .inl fun h => .inr (.inl h), hoff r hr h0,
      hos r hr h0⟩

omit [Kraken.Labels] in
/-- **`J` after all `2^b` windows gives the builder `finish` takes** (`JFinish`), the model's part after them,
`pin`'s window of `2^b` windows' words, giving a tree `finish` returns with the committed word's nodes (`hfin`). -/
theorem jFinish {msg : List K}
    (hfin : ∀ b st done d, b ≤ 1 → winWords m0 b = winWords m0 pin.b → Model (2 ^ b) st done d →
      ∃ t, st.finish = some t ∧
      t.numLeaves = 2 ^ codeLogOf m0 ∧ t.cut = cutOf (codeLogOf m0) ∧
      ∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
        t.node j i = treeNode (codeLogOf m0)
          (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i) :
    JFinish σ0 T sc lanes m0 msg (JInst σ0 T sc lanes m0 Model pin) := by
  rintro bb ev tb b σ lines d hb hbb ⟨hos, -, -, st, fp, done, hB, hF, hO, hMd⟩
  have hw : bb.2 = 8 * winWords m0 pin.b := congrArg Prod.snd (List.cons.inj hos).1
  obtain ⟨t, hft, hn, hc, hnode⟩ := hfin b st done d.dmem hb (by omega) hMd
  exact ⟨st, pin.np, pin.up, pin.ups, fp, done, t, hB, hF, hft, hn, hc, hnode, hO.1, fun r hr h0 =>
    let ⟨h1, h2, h3, h4, h5⟩ := hO.2 r hr h0; ⟨h1, h2, h3, h4, not_mem_of_apart h0 h5⟩⟩

#guard_axioms jFrame
#guard_axioms jFinish
#guard_axioms jStart
#guard_axioms jFree

end

end

end ProverAsm.Commit.X64.Keep
