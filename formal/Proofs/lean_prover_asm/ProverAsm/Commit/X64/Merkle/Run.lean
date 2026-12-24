module

public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Contract.Commit.Merkle
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Hole

/-!
# The runtime across `MerkleBuilder::new`

What `new` keeps of the runtime from its entry (`m0`, the runtime at `σ0`) to a state `d` with the runtime at
`σ` (`RtF`): the invariant, the live blocks apart from the runtime's memory, each other and data memory
(`LiveApart`), the runtime's GOT slots (`GotSlots`), every block live at the entry still live, and the runtime
owning only what it owned at the entry or what was not data memory then. A block the run allocated (`Blk`) is live, was not live at the entry, does not wrap, and each of its
bytes was the runtime's or not data memory at the entry.

- `rtF_frame`: a write outside the runtime's memory and its GOT slots keeps `RtF` (a walk, `keccak_f`);
- `rtF_post`: a runtime call keeps it;
- `blk_alloc`: the block an allocation handed out is a `Blk`;
- `fresh_of_blk`: at the return, a `Blk` is `Fresh`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData)

/-- A block the run allocated, live at `σ`. -/
structure Blk (σ : RtState) (b : BitVec 64) (n : Nat) : Prop where
  live : (b, n) ∈ σ.live
  fresh : (b, n) ∉ σ0.live
  noWrap : NoWrap b n
  bytes : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)

/-- The runtime at `σ` in `d`, from its entry state `σ0` in `m0`. -/
structure RtF (σ : RtState) (d : DataMem) : Prop where
  inv : rt.Inv σ d
  apart : LiveApart σ d
  got : GotSlots σ d
  keeps : KeepsLive σ0 σ
  own : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p
  blks : ∀ b ∈ σ.live, b ∉ σ0.live → Blk σ0 m0 σ b.1 b.2
  hole : ∀ p, InHole p → Unm m0 p → (d.get? p).isNone

variable {rt σ0 m0}

/-- The live blocks are data memory (`LiveMapped`). -/
theorem RtF.mapped {σ : RtState} {d : DataMem} (h : RtF rt σ0 m0 σ d) :
    ∀ b ∈ σ.live, Mapped d b.1 b.2 :=
  fun b hb => (h.apart.2.2 b hb).1

theorem rtF_entry {S : Nat} (h : RtPre rt S σ0 m0) : RtF rt σ0 m0 σ0 m0.dmem :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, fun _ h => h, fun _ h => .inl h, fun _ hb hn => absurd hb hn, fun _ _ h => h⟩

/-- **A write outside the runtime's memory and its GOT slots** keeps `RtF`. -/
theorem rtF_frame {σ : RtState} {d d' : DataMem} (h : RtF rt σ0 m0 σ d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hm : ∀ p, W p → (d.get? p).isSome)
    (hw : ∀ p, W p → ¬σ.own p) (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtF rt σ0 m0 σ d' :=
  ⟨rt.inv_frame σ d d' h.inv fun p hp => hs p fun hW => hw p hW hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.apart hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.got hs hgot, h.keeps, h.own, h.blks,
    fun p hp hu => by
      have h0 := h.hole p hp hu
      rw [hs p fun hW => by have := hm p hW; rw [Option.isNone_iff_eq_none.mp h0] at this; cases this]
      exact h0⟩

omit [Kraken.Labels] in
theorem Blk.keep {σ σ' : RtState} {b : BitVec 64} {n : Nat} (h : Blk σ0 m0 σ b n)
    (hk : KeepsLive σ σ') : Blk σ0 m0 σ' b n :=
  ⟨hk _ h.live, h.fresh, h.noWrap, h.bytes⟩

/-- **A runtime call** keeps `RtF`, given that the call keeps the live blocks and each block it makes live is
one the run allocated. -/
theorem rtF_post {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData}
    (h : RtF rt σ0 m0 σ d1.dmem) (hk0 : Kept m0.dmem d1.dmem) (hp : RtPost rt S σ σ' G d1 d2)
    (hh : HoleKept d1 d2) (hG : ∀ p, G p → σ0.own p ∨ Unm m0 p) (hkeep : KeepsLive σ σ')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Blk σ0 m0 σ' b.1 b.2) : RtF rt σ0 m0 σ' d2.dmem := by
  refine ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2, fun b hb => hkeep b (h.keeps b hb), fun p hp' => ?_,
    fun b hb hb0 => if hbs : b ∈ σ.live then (h.blks b hbs hb0).keep hkeep else hnew b hb hbs,
    fun p hp' hu => hh p hp' (h.hole p hp' hu)⟩
  rcases hp.2.2.2.2.1 p hp' with h1 | h1 | h1
  · exact h.own p h1
  · refine .inr ?_
    unfold Unm
    cases h0 : m0.dmem.get? p with
    | none => rfl
    | some _ =>
      have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this
  · exact hG p h1

omit [Kraken.Labels] in
/-- The live blocks after an allocation that kept them and handed out `(p, n)`. -/
theorem keeps_cons {σ σ' : RtState} {b : BitVec 64 × Nat} (h : σ'.live = b :: σ.live) :
    KeepsLive σ σ' := fun x hx => by rw [h]; exact List.mem_cons_of_mem _ hx

omit [Kraken.Labels] in
theorem keeps_eq {σ σ' : RtState} (h : σ'.live = σ.live) : KeepsLive σ σ' := fun x hx => by
  rw [h]; exact hx

omit [Kraken.Labels] in
/-- A call that keeps the live blocks as they are makes no block live. -/
theorem new_eq {σ σ' : RtState} (h : σ'.live = σ.live) :
    ∀ b ∈ σ'.live, b ∉ σ.live → Blk σ0 m0 σ' b.1 b.2 := fun _ hb hn => absurd (h ▸ hb) hn

omit [Kraken.Labels] in
/-- An allocation that handed out the block `(p, n)` makes only it live. -/
theorem new_cons {σ σ' : RtState} {p : BitVec 64} {n : Nat} (h : σ'.live = (p, n) :: σ.live)
    (hb : Blk σ0 m0 σ' p n) : ∀ b ∈ σ'.live, b ∉ σ.live → Blk σ0 m0 σ' b.1 b.2 := fun b hbl hn => by
  rw [h] at hbl
  rcases List.mem_cons.mp hbl with rfl | hbl
  · exact hb
  · exact absurd hbl hn

/-- **The block an allocation handed out** is a `Blk`. -/
theorem blk_alloc {S : Nat} {σ σ' : RtState} {d1 d2 : MachineData} {p : BitVec 64} {n : Nat}
    (h : RtF rt σ0 m0 σ d1.dmem) (hk0 : Kept m0.dmem d1.dmem)
    (hH : Handed S σ σ' (fun _ ↦ False) d1 d2 p n) (hn : 0 < n) (hl : σ'.live = (p, n) :: σ.live) :
    Blk σ0 m0 σ' p n := by
  have hbyte : ∀ i < n, σ.own (p + BitVec.ofNat 64 i) ∨ Unm m0 (p + BitVec.ofNat 64 i) := by
    intro i hi
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact .inl h1
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? (p + BitVec.ofNat 64 i) with
      | none => rfl
      | some _ =>
        have := hk0 _ (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h1] at this
        cases this
    · exact h1.elim
  refine ⟨by rw [hl]; exact List.mem_cons_self, fun hin => ?_, hH.2.1, fun i hi => ?_⟩
  · have hlive := h.keeps _ hin
    have hm := h.mapped _ hlive 0 hn
    rcases (hH.2.2 0 hn).1 with h1 | h1 | h1
    · exact h.apart.1 _ hlive 0 hn h1
    · rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm
    · exact h1
  · rcases hbyte i hi with h1 | h1
    · exact h.own _ h1
    · exact .inr h1

omit [Kraken.Labels] in
/-- An address the runtime does not own at the entry and that is data memory then is no byte of a
block the run allocated. -/
theorem Blk.not_mem {σ : RtState} {b : BitVec 64} {n : Nat} (h : Blk σ0 m0 σ b n) {a : BitVec 64}
    (ho : ¬σ0.own a) (hm : (m0.dmem.get? a).isSome) {i : Nat} (hi : i < n)
    (he : b + BitVec.ofNat 64 i = a) : False := by
  subst he
  rcases h.bytes i hi with h1 | h1
  · exact ho h1
  · unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at hm
    cases hm

/-- **At the return, a block the run allocated is fresh.** -/
theorem fresh_of_blk {S : Nat} {σ : RtState} {m : MachineData} {b : BitVec 64} {n : Nat}
    (hpre : RtPre rt S σ0 m0) (hb : Blk σ0 m0 σ b n) (h : RtF rt σ0 m0 σ m.dmem) :
    Fresh S σ0 σ m0 m b n := by
  refine ⟨⟨h.mapped _ hb.live, hb.noWrap, fun i hi => ⟨?_, h.apart.1 _ hb.live i hi, fun hs => ?_⟩⟩,
    hb.live, hb.fresh⟩
  · rcases hb.bytes i hi with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · obtain ⟨⟨hS, -, hmap⟩, -, -, hown, -, -⟩ := hpre
    refine hb.not_mem (hown _ hs) ?_ hi rfl
    obtain ⟨j, hj, he⟩ : ∃ j < S + 8, b + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j :=
      ⟨(b + BitVec.ofNat 64 i - (rspOf m0 - BitVec.ofNat 64 S)).toNat, hs, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    rw [he]
    exact hmap j (by omega)

end

end ProverAsm.Commit.X64.Merkle
