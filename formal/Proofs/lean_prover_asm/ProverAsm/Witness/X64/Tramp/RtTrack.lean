module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverX64V3Clmul.Runtime.Common

/-!
# A trampoline's runtime, tracked through its run

A trampoline that allocates (`calloc`) and frees its own blocks keeps the runtime in a state its
contract can state at the return (`RtStep`): `RtNow` is that state at a point of the run, from the
runtime `σ0` with the workers' scratches holding `lines` at the entry `m0`, with the trampoline's
live blocks `bs` on top of the entry's.

- `RtNow.frame`, `RtNow.frameBs`: a write off the runtime, or in the trampoline's blocks, keeps it;
- `RtNow.of_rtPost`: a call into the runtime keeps it, with the live blocks the call leaves;
- `RtNow.calloc`, `RtNow.free`: an allocation adds its block (if it does not fail), a `free` of the
  trampoline's newest block takes it off;
- `HoleNow`: the hole `[2^62, 2^63)` kept since the entry (`HoleKept`), through walks
  (`HoleNow.frame`) and calls that leave it alone (`HoleNow.call`, `calloc_holeKept`,
  `free_holeKept`).
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime now**: at some `σ` in memory, the workers' scratches in place, the live blocks the
entry's and `bs` (the trampoline's allocations), the runtime owning only what it owned at the
entry or what was not data memory then, and so were the bytes of the trampoline's blocks. -/
def RtNow (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (σ0 : RtState) (m0 : MachineData)
    (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ σ : RtState, RtAt rt σ d ∧ TlsScratch σ T tbs off lines d ∧ σ.live = bs ++ σ0.live ∧
    (∀ p, σ.own p → σ0.own p ∨ Unm m0 p) ∧
    ∀ b ∈ bs, ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

variable {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {lines : Nat → BitVec 64 × Nat} {σ0 : RtState} {m0 : MachineData}

omit [Kraken.Labels] in
theorem inRange_one {a p : BitVec 64} : InRange a 1 p ↔ p = a := by
  unfold InRange
  constructor
  · intro h
    have h0 : (p - a).toNat = 0 := by omega
    rw [BitVec.toNat_sub] at h0
    have := p.isLt; have := a.isLt
    apply BitVec.eq_of_toNat_eq
    omega
  · rintro rfl
    simp

omit [Kraken.Labels] in
/-- A byte in a range is the range's base plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

omit [Kraken.Labels] in
/-- A byte of a worker's `SCRATCH` cell is neither the runtime's at the entry nor unmapped then. -/
theorem cell_off (htls0 : TlsScratch σ0 T tbs off lines m0.dmem) {i : Nat} (hi : i < T)
    {p : BitVec 64} (hp : InRange (scratchCell (tbs i) off) scratchCellBytes p) :
    ¬ σ0.own p ∧ ¬ Unm m0 p := by
  refine ⟨((htls0 i hi).2.2.2 p hp).1, fun hu ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  have := (htls0 i hi).1.2.2.2.2.2.2.2.2.1 j hj
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **The runtime survives a write off it**: a change of memory, keeping mapped memory mapped, in
bytes that are not the runtime's at the entry, were data memory then, are no GOT slot's and in no
worker's scratch. -/
theorem RtNow.frame {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : RtNow rt T tbs off lines σ0 m0 bs d) (hk : Kept d d') {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ σ0.own p ∧ ¬ Unm m0 p ∧ OffRt σ0 T tbs off lines p) :
    RtNow rt T tbs off lines σ0 m0 bs d' := by
  obtain ⟨σ, hrt, htls, hlive, hown, hborn⟩ := h
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp ho ↦ by
    rcases hown p ho with h | h
    · exact (hW p hp).1 h
    · exact (hW p hp).2.1 h
  refine ⟨σ, ⟨rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun h ↦ notOwn p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi h ↦ (hW _ h).2.2.2.1 l hl i hi (inRange_one.mpr rfl)⟩,
    fun i hi ↦ ⟨(htls i hi).1.of_sameOutside hk hs fun j hj _ h ↦ (hW _ h).2.2.2.2 i hi
      (Or.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2⟩, hlive, hown, hborn⟩

/-- **The runtime survives a write to the trampoline's blocks** and off the runtime: a change of
memory, keeping mapped memory mapped, in bytes each off the runtime (as `RtNow.frame`) or in one of
the trampoline's live blocks. -/
theorem RtNow.frameBs {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : RtNow rt T tbs off lines σ0 m0 bs d) (htls0 : TlsScratch σ0 T tbs off lines m0.dmem)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → (¬ σ0.own p ∧ ¬ Unm m0 p ∧ OffRt σ0 T tbs off lines p) ∨
      ∃ b ∈ bs, InRange b.1 b.2 p) :
    RtNow rt T tbs off lines σ0 m0 bs d' := by
  obtain ⟨σ, hrt, htls, hlive, hown, hborn⟩ := h
  have inBs : ∀ p, (∃ b ∈ bs, InRange b.1 b.2 p) → ¬ σ.own p ∧ GotApart p 1 ∧
      (σ0.own p ∨ Unm m0 p) := fun p ⟨b, hb, hp⟩ ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    have hbl : b ∈ σ.live := by rw [hlive]; exact List.mem_append_left _ hb
    refine ⟨hrt.2.1.1 b hbl j hj, fun l hl i hi hin ↦ hrt.2.2.2.1 b hbl l hl i hi ?_,
      hborn b hb j hj⟩
    rw [inRange_one.mp hin, InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp ho ↦ by
    rcases hW p hp with h | h
    · rcases hown p ho with h' | h'
      · exact h.1 h'
      · exact h.2.1 h'
    · exact (inBs p h).1 ho
  refine ⟨σ, ⟨rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun h ↦ notOwn p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi h ↦ ?_⟩,
    fun i hi ↦ ⟨(htls i hi).1.of_sameOutside hk hs fun j hj _ h ↦ ?_,
      (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2⟩, hlive, hown, hborn⟩
  · rcases hW _ h with h | h
    · exact h.2.2.2.1 l hl i hi (inRange_one.mpr rfl)
    · exact (inBs _ h).2.1 l hl i hi (inRange_one.mpr rfl)
  · have hin : InRange (scratchCell (tbs i) off) scratchCellBytes
        (scratchCell (tbs i) off + BitVec.ofNat 64 j) := by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      simp only [scratchCellBytes] at hj ⊢
      omega
    rcases hW _ h with h | h
    · exact h.2.2.2.2 i hi (Or.inl hin)
    · rcases (inBs _ h).2.2 with h' | h'
      · exact (cell_off htls0 hi hin).1 h'
      · exact (cell_off htls0 hi hin).2 h'

/-- **A call into the runtime keeps it**: from `σ` (the runtime now, with the trampoline's blocks)
to `σ'` under `RtPost`, the caller giving `G` (bytes of the runtime's or unmapped at the entry),
off the workers' `SCRATCH` cells the callee's stack, the runtime is at `σ'` with the live blocks
`bs'` on top of the entry's. -/
theorem RtNow.of_rtPost {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m1 m2 : MachineData}
    {bs' : List (BitVec 64 × Nat)}
    (htls0 : TlsScratch σ0 T tbs off lines m0.dmem) (htls : TlsScratch σ T tbs off lines m1.dmem)
    (hown : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) (hk0 : Kept m0.dmem m1.dmem)
    (hpost : RtPost rt S σ σ' G m1 m2) (hG : ∀ p, G p → σ0.own p ∨ Unm m0 p)
    (hcell : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ scratch m1 S p)
    (hlive : σ'.live = bs' ++ σ0.live)
    (hborn : ∀ b ∈ bs', ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)) :
    RtNow rt T tbs off lines σ0 m0 bs' m2.dmem := by
  obtain ⟨hsv, hinv, hla, hso, hown', hgot⟩ := hpost
  have notG : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ G p :=
    fun i hi p hp hg ↦ by
      rcases hG p hg with h | h
      · exact (cell_off htls0 hi hp).1 h
      · exact (cell_off htls0 hi hp).2 h
  have mapped1 : ∀ p, ¬ Unm m0 p → (m1.dmem.get? p).isSome := fun p hu ↦ hk0 p (by
    unfold Unm at hu
    cases h : m0.dmem.get? p
    · rw [h] at hu; exact absurd rfl hu
    · rfl)
  refine ⟨σ', ⟨hinv, hla, hgot⟩, fun i hi ↦ ⟨?_, fun hpos ↦ ?_, (htls i hi).2.2.1,
    fun p hp ↦ ⟨fun ho ↦ ?_, ((htls i hi).2.2.2 p hp).2⟩⟩, hlive, fun p hp ↦ ?_, hborn⟩
  · refine (htls i hi).1.of_sameOutside hsv.2 hso fun j hj hm hR ↦ ?_
    have hin : InRange (scratchCell (tbs i) off) scratchCellBytes
        (scratchCell (tbs i) off + BitVec.ofNat 64 j) := by
      rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      simp only [scratchCellBytes] at hj ⊢
      omega
    rcases hR with h | h | h | h
    · exact ((htls i hi).2.2.2 _ hin).1 h
    · exact hcell i hi _ hin h
    · exact notG i hi _ hin h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · rw [hlive]
    exact List.mem_append_right _ ((htls0 i hi).2.1 hpos)
  · rcases hown' p ho with h | h | h
    · exact ((htls i hi).2.2.2 p hp).1 h
    · have := mapped1 p (cell_off htls0 hi hp).2
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact notG i hi p hp h
  · rcases hown' p hp with h | h | h
    · exact hown p h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? p
      · rfl
      · have := hk0 p (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact hG p h

/-- **`calloc` keeps the runtime**: from the runtime now at `σ` with the trampoline's blocks `bs`,
`calloc`'s postcondition gives `RtPost` to some `σ'` and either a failure (RAX `0`, the blocks
unchanged) or a block of `n` zeros handed out, now the trampoline's newest. -/
theorem RtNow.calloc {S : Nat} {σ : RtState} {m1 m2 : MachineData} {bs : List (BitVec 64 × Nat)}
    (htls0 : TlsScratch σ0 T tbs off lines m0.dmem) (htls : TlsScratch σ T tbs off lines m1.dmem)
    (hlive : σ.live = bs ++ σ0.live) (hown : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p)
    (hborn : ∀ b ∈ bs, ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i))
    (hk0 : Kept m0.dmem m1.dmem)
    (hcell : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ scratch m1 S p)
    (h : CallocPost rt S σ m1 m2) :
    let n := (reg m1 .rdi).toNat * (reg m1 .rsi).toNat; let p := reg m2 .rax
    ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m1 m2 ∧
      ((p = 0 ∧ RtNow rt T tbs off lines σ0 m0 bs m2.dmem) ∨
        (p ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m1 m2 p n ∧ n < 2 ^ 64 ∧
          BytesAt m2.dmem p (List.replicate n 0) ∧
          RtNow rt T tbs off lines σ0 m0 ((p, n) :: bs) m2.dmem)) := by
  intro n p
  obtain ⟨σ', ⟨hpost, hres, -⟩, hz⟩ := h
  have hG : ∀ q, (fun _ ↦ False : BitVec 64 → Prop) q → σ0.own q ∨ Unm m0 q := fun _ h ↦ h.elim
  refine ⟨σ', hpost, ?_⟩
  rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, -, hl⟩
  · exact .inl ⟨h0, RtNow.of_rtPost htls0 htls hown hk0 hpost hG hcell (by rw [hl, hlive]) hborn⟩
  · refine .inr ⟨hne, hh, (hz hne).1, (hz hne).2, RtNow.of_rtPost htls0 htls hown hk0 hpost hG hcell
      (by rw [hl, hlive]; rfl) fun b hb i hi ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases (hh.2.2 i hi).1 with h | h | h
      · exact hown _ h
      · refine .inr ?_
        unfold Unm
        cases h0 : m0.dmem.get? (p + BitVec.ofNat 64 i)
        · rfl
        · have := hk0 _ (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact h.elim
    · exact hborn b hb i hi

/-- **`free` of the trampoline's newest block keeps the runtime**: from the runtime now at `σ` with
the blocks `(p, n) :: bs`, `free(p)`'s postcondition gives `RtPost` to some `σ'`, the runtime
taking the block back, and the runtime now with the blocks `bs`. -/
theorem RtNow.free {S : Nat} {σ : RtState} {m1 m2 : MachineData} {bs : List (BitVec 64 × Nat)}
    {p : BitVec 64} {n : Nat}
    (htls0 : TlsScratch σ0 T tbs off lines m0.dmem) (htls : TlsScratch σ T tbs off lines m1.dmem)
    (hlive : σ.live = ((p, n) :: bs) ++ σ0.live) (hown : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q)
    (hborn : ∀ b ∈ (p, n) :: bs, ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i))
    (hk0 : Kept m0.dmem m1.dmem)
    (hcell : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ scratch m1 S q)
    (hrdi : reg m1 .rdi = p) (hp : p ≠ 0) (h : FreePost rt S σ n m1 m2) :
    ∃ σ', RtPost rt S σ σ' (InRange p n) m1 m2 ∧ RtNow rt T tbs off lines σ0 m0 bs m2.dmem := by
  obtain ⟨σ', ⟨h0, -⟩ | ⟨-, hpost, hl⟩, -⟩ := h
  · exact absurd (hrdi ▸ h0) hp
  rw [hrdi] at hpost hl
  refine ⟨σ', hpost, RtNow.of_rtPost htls0 htls hown hk0 hpost (fun q hq ↦ ?_) hcell
    (by rw [hl, hlive, List.cons_append, List.erase_cons_head]) fun b hb ↦ hborn b (.tail _ hb)⟩
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact hborn _ List.mem_cons_self j hj

/-! ## The hole -/

omit [Kraken.Labels] in
/-- **The hole kept since `m0`**: no byte of the hole `[2^62, 2^63)` that was not data memory at
`m0` is data memory in `d` (at a machine `m`, `HoleKept m0 m`). A walk keeps it (`HoleNow.frame`),
and so does a call into the runtime whose contract leaves the hole alone (`HoleNow.call`). -/
def HoleNow (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone

omit [Kraken.Labels] in
theorem holeNow_refl (m0 : MachineData) : HoleNow m0 m0.dmem := fun _ _ h ↦ h

omit [Kraken.Labels] in
/-- **A call that leaves the hole alone keeps it.** -/
theorem HoleNow.call {m1 m2 : MachineData} (h : HoleNow m0 m1.dmem) (hk : HoleKept m1 m2) :
    HoleNow m0 m2.dmem :=
  fun p hp h0 ↦ hk p hp (h p hp h0)

omit [Kraken.Labels] in
/-- **A write to bytes that were data memory at `m0` or are now keeps it.** -/
theorem HoleNow.frame {d d' : DataMem} (h : HoleNow m0 d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → ¬ Unm m0 p ∨ (d.get? p).isSome) :
    HoleNow m0 d' := fun p hp h0 ↦ by
  have hd := h p hp h0
  by_cases hw : W p
  · rcases hW p hw with hu | hm
    · exact absurd h0 hu
    · rw [Option.isNone_iff_eq_none.mp hd] at hm; cases hm
  · rw [hs p hw]; exact hd

omit [Kraken.Labels] in
/-- At a machine, `HoleNow` is `HoleKept` from `m0`. -/
theorem HoleNow.holeKept {m : MachineData} (h : HoleNow m0 m.dmem) : HoleKept m0 m := h

/-- **The runtime now, and the hole kept since the entry**: `RtNow` and `HoleNow`, the state a
trampoline that allocates carries so that its post states `HoleKept` (`ClaimPost`). -/
abbrev RtNowH (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (σ0 : RtState) (m0 : MachineData)
    (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  RtNow rt T tbs off lines σ0 m0 bs d ∧ HoleNow m0 d

/-- **Both survive a write off the runtime** (`RtNow.frame`): the written bytes were data memory
at the entry. -/
theorem RtNowH.frame {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : RtNowH rt T tbs off lines σ0 m0 bs d) (hk : Kept d d') {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ σ0.own p ∧ ¬ Unm m0 p ∧ OffRt σ0 T tbs off lines p) :
    RtNowH rt T tbs off lines σ0 m0 bs d' :=
  ⟨h.1.frame hk hs hW, h.2.frame hs fun p hp ↦ .inl (hW p hp).2.1⟩

/-- **Both survive a write to the trampoline's blocks** and off the runtime (`RtNow.frameBs`): a
written byte was data memory at the entry, or is in a live block, data memory now. -/
theorem RtNowH.frameBs {bs : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : RtNowH rt T tbs off lines σ0 m0 bs d) (htls0 : TlsScratch σ0 T tbs off lines m0.dmem)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → (¬ σ0.own p ∧ ¬ Unm m0 p ∧ OffRt σ0 T tbs off lines p) ∨
      ∃ b ∈ bs, InRange b.1 b.2 p) :
    RtNowH rt T tbs off lines σ0 m0 bs d' := by
  refine ⟨h.1.frameBs htls0 hk hs hW, h.2.frame hs fun p hp ↦ ?_⟩
  rcases hW p hp with hw | ⟨b, hb, hin⟩
  · exact .inl hw.2.1
  · obtain ⟨σ, hrt, -, hlive, -, -⟩ := h.1
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    exact .inr ((hrt.2.1.2.2 b (by rw [hlive]; exact List.mem_append_left _ hb)).1 j hj)

/-- `calloc` leaves the hole alone. -/
theorem calloc_holeKept {S : Nat} {σ : RtState} {m1 m2 : MachineData}
    (h : CallocPost rt S σ m1 m2) : HoleKept m1 m2 := by
  obtain ⟨-, ⟨-, -, hk⟩, -⟩ := h
  exact hk

/-- `free` leaves the hole alone. -/
theorem free_holeKept {S : Nat} {σ : RtState} {n : Nat}
    {m1 m2 : MachineData} (h : FreePost rt S σ n m1 m2) : HoleKept m1 m2 := by
  obtain ⟨-, -, hk⟩ := h
  exact hk

end

end

end ProverAsm.Witness.X64.Tramp
