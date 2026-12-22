module

public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Contract.Commit.Merkle

/-!
# The runtime across `MerkleBuilder::new`

What `new` keeps of the runtime from its entry (`m0`, the runtime at `σ0`) to a state `d` with the runtime at
`σ` (`RtF`): the invariant, the live blocks apart from the runtime's memory and data memory, every block live
at the entry still live, and the runtime owning only what it owned at the entry or what was not data memory
then. A block the run allocated (`Blk`) is live, was not live at the entry, does not wrap, and each of its
bytes was the runtime's or not data memory at the entry.

- `rtF_frame`: a write outside the runtime's memory keeps `RtF` (a walk, `keccak_f`);
- `rtF_post`: a runtime call keeps it;
- `blk_alloc`: the block an allocation handed out is a `Blk`;
- `fresh_of_blk`: at the return, a `Blk` is `Fresh`.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

variable (rt : Runtime) (σ0 : RtState) (m0 : MachineData)

/-- The runtime at `σ` in `d`, from its entry state `σ0` in `m0`. -/
structure RtF (σ : RtState) (d : DataMem) : Prop where
  inv : rt.Inv σ d
  apart : LiveApart σ
  mapped : NewLiveMapped σ d
  keeps : KeepsLive σ0 σ
  own : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p

/-- A block the run allocated, live at `σ`. -/
structure Blk (σ : RtState) (b : BitVec 64) (n : Nat) : Prop where
  live : (b, n) ∈ σ.live
  fresh : (b, n) ∉ σ0.live
  noWrap : NoWrap b n
  bytes : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)

variable {rt σ0 m0}

theorem rtF_entry {S : Nat} (h : RtPre rt S σ0 m0) (hl : NewLiveMapped σ0 m0.dmem) :
    RtF rt σ0 m0 σ0 m0.dmem :=
  ⟨h.2.1, h.2.2.1, hl, fun _ h => h, fun _ h => .inl h⟩

/-- **A write outside the runtime's memory** keeps `RtF`. -/
theorem rtF_frame {σ : RtState} {d d' : DataMem} (h : RtF rt σ0 m0 σ d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hw : ∀ p, W p → ¬σ.own p) :
    RtF rt σ0 m0 σ d' :=
  ⟨rt.inv_frame σ d d' h.inv fun p hp => hs p fun hW => hw p hW hp, h.apart,
    fun b hb => (h.mapped b hb).of_kept hk, h.keeps, h.own⟩

/-- **A runtime call** keeps `RtF`, given that the call keeps the live blocks and leaves them data
memory. -/
theorem rtF_post {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData}
    (h : RtF rt σ0 m0 σ d1.dmem) (hk0 : Kept m0.dmem d1.dmem) (hp : RtPost rt S σ σ' G d1 d2)
    (hG : ∀ p, G p → σ0.own p ∨ Unm m0 p) (hkeep : KeepsLive σ σ')
    (hmap : NewLiveMapped σ' d2.dmem) : RtF rt σ0 m0 σ' d2.dmem := by
  refine ⟨hp.2.1, hp.2.2.1, hmap, fun b hb => hkeep b (h.keeps b hb), fun p hp' => ?_⟩
  rcases hp.2.2.2.2 p hp' with h1 | h1 | h1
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

/-- The live blocks after an allocation that kept them and handed out `(p, n)`. -/
theorem keeps_cons {σ σ' : RtState} {b : BitVec 64 × Nat} (h : σ'.live = b :: σ.live) :
    KeepsLive σ σ' := fun x hx => by rw [h]; exact List.mem_cons_of_mem _ hx

theorem keeps_eq {σ σ' : RtState} (h : σ'.live = σ.live) : KeepsLive σ σ' := fun x hx => by
  rw [h]; exact hx

/-- **The block an allocation handed out** is a `Blk`, and the live blocks stay data memory. -/
theorem blk_alloc {S : Nat} {σ σ' : RtState} {d1 d2 : MachineData} {p : BitVec 64} {n : Nat}
    (h : RtF rt σ0 m0 σ d1.dmem) (hk0 : Kept m0.dmem d1.dmem) (hk : Kept d1.dmem d2.dmem)
    (hH : Handed S σ σ' (fun _ ↦ False) d1 d2 p n) (hn : 0 < n) (hl : σ'.live = (p, n) :: σ.live) :
    Blk σ0 m0 σ' p n ∧ NewLiveMapped σ' d2.dmem := by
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
  refine ⟨⟨by rw [hl]; exact List.mem_cons_self, fun hin => ?_, hH.2.1, fun i hi => ?_⟩, ?_⟩
  · have hlive := h.keeps _ hin
    have hm := h.mapped _ hlive 0 hn
    rcases (hH.2.2 0 hn).1 with h1 | h1 | h1
    · exact h.apart _ hlive 0 hn h1
    · rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm
    · exact h1
  · rcases hbyte i hi with h1 | h1
    · exact h.own _ h1
    · exact .inr h1
  · intro b hb
    rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hH.1
    · exact (h.mapped b hb).of_kept hk

theorem Blk.keep {σ σ' : RtState} {b : BitVec 64} {n : Nat} (h : Blk σ0 m0 σ b n)
    (hk : KeepsLive σ σ') : Blk σ0 m0 σ' b n :=
  ⟨hk _ h.live, h.fresh, h.noWrap, h.bytes⟩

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
  refine ⟨⟨h.mapped _ hb.live, hb.noWrap, fun i hi => ⟨?_, h.apart _ hb.live i hi, fun hs => ?_⟩⟩,
    hb.live, hb.fresh⟩
  · rcases hb.bytes i hi with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · obtain ⟨⟨hS, -, hmap⟩, -, -, hown⟩ := hpre
    refine hb.not_mem (hown _ hs) ?_ hi rfl
    obtain ⟨j, hj, he⟩ : ∃ j < S, b + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j :=
      ⟨(b + BitVec.ofNat 64 i - (rspOf m0 - BitVec.ofNat 64 S)).toNat, hs, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    rw [he]
    exact hmap j (by omega)

end

end ProverAsm.Commit.X64.Merkle
