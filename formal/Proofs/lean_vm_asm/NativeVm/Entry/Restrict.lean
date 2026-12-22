module

public import Bridge.NativeVm.Entry
public import NativeVm.Transcript.Mem
public import Bridge.Elf.ReadRegions
public import NativeRustcVm.WordView
public meta import Bridge.NativeVm.Entry.Data

namespace NativeRustcVm

public section

theorem BytesAt.restrict {d : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {regions : List (BitVec 64 × Nat)} (h : BytesAt d a bs) (ha : (a, bs.length) ∈ regions) :
    BytesAt (NativeRustc.restrictMemory d regions) a bs := by
  intro i hi
  rw [NativeRustc.restrictMemory_inside d ha hi]
  exact h i hi

theorem Mapped.restrict {d : Mem 64} {a : BitVec 64} {n : Nat}
    {regions : List (BitVec 64 × Nat)} (h : Mapped d a n) (ha : (a, n) ∈ regions) :
    Mapped (NativeRustc.restrictMemory d regions) a n := by
  intro i hi
  rw [NativeRustc.restrictMemory_inside d ha hi]
  exact h i hi

end

end NativeRustcVm

namespace NativeVm.Entry

open NativeRustc NativeRustcVm NativeVm.Transcript

public section

theorem restrictWord {mem : Mem 64} {base v : UInt64} {k n : Nat}
    {regions : List (BitVec 64 × Nat)} (h : wordView mem (wd base k) = some v)
    (ha : (base.toBitVec, 8 * n) ∈ regions) (hk : k < n) :
    wordView (restrictMemory mem regions) (wd base k) = some v := by
  apply WordAt.wordView
  intro i hi
  have hi8 : i < 8 := by simpa only [length_wordBytes] using hi
  rw [toBitVec_wd, addr_add_add, restrictMemory_inside mem ha (by omega)]
  have h := wordAt_of_wordView h i hi
  simpa only [toBitVec_wd, addr_add_add] using h

theorem restrictSome {mem : Mem 64} {base : UInt64} {k n : Nat}
    {regions : List (BitVec 64 × Nat)} (h : (wordView mem (wd base k)).isSome)
    (ha : (base.toBitVec, 8 * n) ∈ regions) (hk : k < n) :
    (wordView (restrictMemory mem regions) (wd base k)).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨v, restrictWord hv ha hk⟩

theorem EntryPre.restrict {mem : Mem 64} {ctx : UInt64} {a : Areas} {bytes : List UInt8}
    {words : List UInt64} {pub : Vector UInt64 4} {regions : List (BitVec 64 × Nat)}
    (h : EntryPre mem ctx a bytes words pub)
    (hctx : (ctx.toBitVec, 8 * ctxWords) ∈ regions)
    (hproof : (a.proof.toBitVec, bytes.length) ∈ regions)
    (hprogram : (a.program.toBitVec, 8 * words.length) ∈ regions)
    (hwork : (a.work.toBitVec, 8 * a.workCount.toNat) ∈ regions) :
    EntryPre (restrictMemory mem regions) ctx a bytes words pub := by
  refine { h with
    toContextAt := { h.toContextAt with
      ctxSome := fun k hk ↦ restrictSome (h.ctxSome k hk) hctx hk
      proofPtr := restrictWord h.proofPtr hctx (by native_decide)
      proofLen := restrictWord h.proofLen hctx (by native_decide)
      programPtr := restrictWord h.programPtr hctx (by native_decide)
      programLen := restrictWord h.programLen hctx (by native_decide)
      pubWords := fun i hi ↦ restrictWord (h.pubWords i hi) hctx (by unfold ctxWords; omega)
      workPtr := restrictWord h.workPtr hctx (by native_decide)
      workCount := restrictWord h.workCount hctx (by native_decide) }
    proofBytes := h.proofBytes.restrict hproof
    programWords := fun i hi ↦ restrictWord (h.programWords i hi) hprogram hi
    workSome := fun k hk ↦ restrictSome (h.workSome k hk) hwork hk }

end

end NativeVm.Entry
