module

public import X86.Pilot.ExecScalarsSetupPut

/-!
# `cpu::execute::execute_scalars`: the entry's structures through later changes

`bkeep`: the `Mem` at 272 and the `GPow` at 640 (invariants, decodings, blocks) through a change whose bytes are the
entry's data memory outside both headers, the registry, bytes that were not data memory, or bytes of the other owned
blocks `L`, keeping every live registry entry. `own_add`: the owned blocks with a fresh one.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem byte_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  obtain ⟨hi, hq⟩ := inRange_eq h1
  rw [← hq] at h2
  exact not_inRange_of_apart h ha hb hi h2

/-- A header's bytes in the frame: the entry's data memory, not the registry. -/
theorem hdr_ok {m : MachineData} (hs : Stk (1736 + cStk) m) {o n : Nat} (hon : o + n ≤ 1736) {q : BitVec 64}
    (h : InRange (at' (Fr m) o) n q) : (m.dmem.get? q).isSome ∧ ¬InRange base size q := by
  have hF := fr_nw hs
  have eo : (at' (Fr m) o).toNat = (Fr m).toNat + o := X86.Sym.toNat_add_ofNat _ _ (by omega)
  rw [X86.Sym.inRange_iff (by rw [eo]; omega), eo] at h
  have hw : InRange (Wn m) nWn q := fr_win hs (by rw [X86.Sym.inRange_iff (by omega)]; omega)
  exact ⟨win_some hs hw, win_notBase hs hw⟩

omit [AllocModel] in
theorem first_some {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) (h0 : 0 < n) : (d.get? a).isSome := by
  have := h 0 h0
  simpa using this

section
variable {S : Sem} {GR : GRep S} {m : MachineData} (hs : Stk (1736 + cStk) m) {d d' : DataMem}
  {L : List (BitVec 64 × Nat)} (hkm : Kept m.dmem d) (own : Own m d (mgBlk GR d m ++ L))
  {X : BitVec 64 → Prop}
  (hX : ∀ q, X q → ((m.dmem.get? q).isSome ∧ ¬InRange (mM m) 144 q ∧ ¬InRange (gG m) 96 q) ∨
    InRange base size q ∨ d.get? q = none ∨ ∃ b ∈ L, InRange b.1 b.2 q)
include hs hkm own hX

omit hs hkm in
/-- A changed byte is in no `Mem` or `GPow` block. -/
theorem x_blk {q : BitVec 64} (hx : X q) {b : BitVec 64 × Nat} (hb : b ∈ mgBlk GR d m) (hq : InRange b.1 b.2 q) :
    False := by
  have hb' : b ∈ mgBlk GR d m ++ L := List.mem_append_left _ hb
  have p0 := inRange_pos hq
  obtain ⟨bM, bN⟩ := own.own b hb' (by omega)
  rcases hX q hx with ⟨h1, -, -⟩ | h2 | h3 | ⟨b', hb'', hq'⟩
  · rw [inF (own.fresh b hb') hq] at h1
    exact absurd h1 (by decide)
  · exact byte_apart (own.gh b hb' (by omega)) bN base_nw hq h2
  · have := mapped_in bM hq
    rw [h3] at this
    exact absurd this (by decide)
  · have hap := own.apart
    unfold apartL at hap
    have p1 := inRange_pos hq'
    have hr := (List.pairwise_append.mp hap).2.2 b hb b' hb'' (by omega) (by omega)
    exact byte_apart hr bN (own.own b' (List.mem_append_right _ hb'') (by omega)).2 hq hq'

/-- A changed byte is in neither header. -/
theorem x_hdr {q : BitVec 64} (hx : X q) {o n : Nat} (hH : o = 272 ∧ n = 144 ∨ o = 640 ∧ n = 96)
    (hq : InRange (at' (Fr m) o) n q) : False := by
  have hon : o + n ≤ 1736 := by omega
  obtain ⟨hm, hg⟩ := hdr_ok hs hon hq
  rcases hX q hx with ⟨-, h2, h3⟩ | h2 | h3 | ⟨b', hb', hq'⟩
  · rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 hq
    · exact h3 hq
  · exact hg h2
  · have := hkm q hm
    rw [h3] at this
    exact absurd this (by decide)
  · rw [inF (own.fresh b' (List.mem_append_right _ hb')) hq'] at hm
    exact absurd hm (by decide)

/-- **The `Mem` and the `GPow` through the change.** -/
theorem bkeep (gi : GInv GR d (gG m)) (mi : MemInv d (mM m)) (hf : SameOutside d d' X)
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    MemInv d' (mM m) ∧ memOf d' (mM m) = memOf d (mM m) ∧ memBlocks d' (mM m) = memBlocks d (mM m) ∧
      GInv GR d' (gG m) ∧ GR.dec d' (gG m) = GR.dec d (gG m) ∧ GR.blk d' (gG m) = GR.blk d (gG m) := by
  have hF := fr_nw hs
  have hMn : NoWrap (mM m) 144 := by
    unfold NoWrap; unfold mM at'; rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have hGn : NoWrap (gG m) 96 := by
    unfold NoWrap; unfold gG at'; rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨mi', md, mb⟩ := MemInv.keepL mi hMn hf (fun q hx => ⟨fun hq => x_hdr hs hkm own hX hx (.inl ⟨rfl, rfl⟩) hq,
    fun ⟨b, hb, hq⟩ => x_blk own hX hx (List.mem_append_left _ hb) hq⟩)
    (fun b hb h0 => hlv _ (first_some (mi.own b hb h0).1 (Nat.pos_of_ne_zero h0)))
  obtain ⟨gi', gd, gb⟩ := GInv.keepL gi
    (fun i hi => hf _ fun hx => x_hdr hs hkm own hX hx (.inr ⟨rfl, rfl⟩) (X86.inRange_add hGn hi))
    (fun b hb i hi => hf _ fun hx => x_blk own hX hx (List.mem_append_right _ hb)
      (X86.inRange_add (GR.own _ _ gi.ok b hb).2 hi))
    (fun b hb h0 hl => by rw [hlv _ (first_some (GR.own _ _ gi.ok b hb).1 (Nat.pos_of_ne_zero h0))]; exact hl)
  exact ⟨mi', md, mb, gi', gd, gb⟩

end

/-- **The owned blocks with a new one**, fresh when nonempty. -/
theorem own_add {m : MachineData} {d d' : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat}
    (h : Own m d L) (hk : Kept d d') (hkm : Kept m.dmem d)
    (hn : n ≠ 0 → (∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) ∧ Mapped d' p n ∧ NoWrap p n ∧
      Apart p n base size) : Own m d' (L ++ [(p, n)]) := by
  refine ⟨List.pairwise_append.mpr ⟨h.apart, List.pairwise_singleton _ _, fun a ha b hb h0a h0b => ?_⟩,
    fun b hb => ?_, fun b hb h0 => ?_, fun b hb h0 => ?_⟩
  · rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨f1, -, f3, -⟩ := hn h0b
    exact apart_symm (apF f3 (Nat.pos_of_ne_zero h0b) (Nat.pos_of_ne_zero h0a) f1 (h.own a ha h0a).1)
  · rcases List.mem_append.mp hb with hb | hb
    · exact h.fresh b hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact fun i hi => nk hkm ((hn (by omega)).1 i hi)
  · rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(h.own b hb h0).1.of_kept hk, (h.own b hb h0).2⟩
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨(hn h0).2.1, (hn h0).2.2.1⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact h.gh b hb h0
    · rw [List.mem_singleton] at hb
      subst hb
      exact (hn h0).2.2.2

/-- **A range of the window below the return slot**: the entry's data memory, not wrapping, apart from the registry. -/
theorem win_part {m : MachineData} (hs : Stk (1736 + cStk) m) {a : BitVec 64} {n : Nat} (h1 : (Wn m).toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ (F8 m).toNat + 8) : Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n base size := by
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have ea : a = Wn m + BitVec.ofNat 64 (a.toNat - (Wn m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, by unfold NoWrap; omega_only [h2, e1, hsp], by unfold Apart; omega_only [hWg, h1, h2, e1, e3, hsp, hc]⟩
  rw [ea]
  exact hs.wMap.shift (by omega_only [h1, h2, e1, e3, hsp, hc])

end

end X86.Pilot.ExecScalarsSetup
