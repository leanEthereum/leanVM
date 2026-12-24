module

public import ProverX64V3Clmul.Ntt.Scratch.Borrow
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# A task closure's `with_scratch`: the lines grown

`RtIn.of_reserve`: `do_reserve_and_handle` on the cell's `RawVecInner` (`ReserveSpecFor`'s
`GrownPost`) moves worker `w`'s lines to a new block `l'`, and the runtime is again as `RtIn` has it.
A byte of the new block was the runtime's, unmapped or one of the old lines (`Moved`), so it is in
no other worker's scratch and in no cell; the old block is the only live block the call erases, and
no block live at the entry other than the entry's lines is the old block (`old_not_entry`).
`needOf len`: the lines a task of `len` words needs.
-/

namespace ProverX64V3Clmul.Ntt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive InRegions NotOwned Moved)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise not_inRange_of_apart')

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The lines a task of `len` words needs: `⌈len / 8⌉`. -/
def needOf (len : Nat) : Nat := (len + 7) / 8

/-- The `RawVecInner` of lines `l`: capacity `l.2`, buffer `l.1`. -/
def hdrOf (l : BitVec 64 × Nat) : VecHdr := ⟨BitVec.ofNat 64 l.2, l.1⟩

end

public section

/-- The `RawVecInner` of lines `l`'s block: none without lines, else the lines'. -/
theorem block_hdrOf {l : BitVec 64 × Nat} (hl : l.2 < 2 ^ 64) :
    (hdrOf l).block 64 = if l.2 = 0 then [] else [lineBlock l] := by
  have e : (BitVec.ofNat 64 l.2).toNat = l.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  by_cases h : l.2 = 0
  · simp [VecHdr.block, hdrOf, h]
  · have h' : ¬ BitVec.ofNat 64 l.2 = 0#64 := fun he ↦ h (by rw [← e, he]; rfl)
    simp [VecHdr.block, hdrOf, h, e, lineBlock, lineBytes, h']

/-- A byte of the block of lines `l`'s `RawVecInner` is one of the lines'. -/
theorem inRegions_hdrOf {l : BitVec 64 × Nat} {p : BitVec 64} (h : InRegions ((hdrOf l).block 64) p) :
    InRange (lineBlock l).1 (lineBlock l).2 p := by
  obtain ⟨b, hb, hp⟩ := h
  unfold VecHdr.block at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · rw [List.mem_singleton] at hb
    subst hb
    have hp' : InRange l.1 (64 * (BitVec.ofNat 64 l.2).toNat) p := hp
    unfold InRange at hp' ⊢
    have := Nat.mod_le l.2 (2 ^ 64)
    rw [BitVec.toNat_ofNat] at hp'
    show (p - l.1).toNat < 64 * l.2
    omega

/-- A nonempty `RawVecInner`'s block. -/
theorem block_of_pos {h : VecHdr} (h0 : 0 < h.cap.toNat) :
    h.block 64 = [lineBlock (h.ptr, h.cap.toNat)] := by
  unfold VecHdr.block
  split
  · next he => rw [he] at h0; exact absurd h0 (by decide)
  · rfl

/-- **A scratch whose `RawVecInner` changed**: the flag, the length and the state byte kept, the
capacity and buffer words those of `l'`, its block aligned, mapped, not wrapping. -/
theorem ScratchF.regrow {d d' : DataMem} {c : BitVec 64} {l l' : BitVec 64 × Nat} {f len : Nat}
    (h : ScratchF d c l f len) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes, (i < 8 ∨ 24 ≤ i) → ¬ R (c + BitVec.ofNat 64 i))
    (hcap : WordAt d' (c + 8#64) 8 l'.2) (hptr : WordAt d' (c + 16#64) 8 l'.1.toNat) (hlen : len ≤ l'.2)
    (hal : l'.1.toNat % lineBytes = 0) (hnw : NoWrap l'.1 (lineBytes * l'.2))
    (hmap : Mapped d' l'.1 (lineBytes * l'.2)) : ScratchF d' c l' f len := by
  obtain ⟨h0, -, -, ⟨h24, -⟩, ⟨s, h32, hs32⟩, -, -, -, hcm, hcnw⟩ := h
  have off : ∀ o n, o + n ≤ scratchCellBytes → (o + n ≤ 8 ∨ 24 ≤ o) → ∀ i < n,
      (d.get? (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
        ¬ R (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n hon ho i hi _ ↦ by
    rw [add_ofNat_add]; exact hr _ (by omega) (by omega)
  exact ⟨h0.of_sameOutside hs fun i hi _ ↦ hr i (by unfold scratchCellBytes; omega) (by omega), hcap, hptr,
    ⟨h24.of_sameOutside hs (off 24 8 (by decide) (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide) (by decide)), hs32⟩, hal, hnw, hmap,
    fun i hi ↦ hk _ (hcm i hi), hcnw⟩

section
variable [Kraken.Labels] {x : ScrCtx}

/-- **No block live at the entry but its lines is a scratch's lines now**: the lines' bytes were
the runtime's, unmapped or the entry's lines. -/
theorem old_not_entry (hx : x.Ok) {σ : RtState} {l : BitVec 64 × Nat} (hF : RtFacts x σ l)
    (h0 : 0 < l.2) {b : BitVec 64 × Nat} (hb : b ∈ x.σ0.live) (hne : ∀ i < x.T, b ≠ lineBlock (x.lines i)) :
    b ≠ lineBlock l := by
  rintro rfl
  have hpos : 0 < (lineBlock l).2 := by unfold lineBlock lineBytes; dsimp only; omega
  have hp : InRange (lineBlock l).1 (lineBlock l).2 ((lineBlock l).1 + BitVec.ofNat 64 0) := inRange_self hpos
  have hla := hx.rtPre.2.2.1
  rcases hF.2.1 x.w hx.wT _ (by rw [ScrCtx.linesW_self]; exact hp) with h | h | ⟨i, hi, h⟩
  · exact hla.1 _ hb 0 hpos h
  · have := (hla.2.2 _ hb).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · have hpi : 0 < (x.lines i).2 := by
      rcases Nat.eq_zero_or_pos (x.lines i).2 with h' | h'
      · unfold InRange lineBlock at h; simp only [h', Nat.mul_zero] at h; omega
      · exact h'
    have hli := (hx.tls i hi).2.1 hpi
    exact not_inRange_of_apart' (hla.2.2 _ hb).2.1 (hla.2.2 _ hli).2.1
      (apart_of_pairwise hla.2.1 hb hli (hne i hi)) hp h

omit [Kraken.Labels] in
/-- The `RawVecInner`'s bytes are the cell's. -/
theorem cell8_sub {c p : BitVec 64} (hnw : NoWrap c scratchCellBytes) (h : InRange (c + 8#64) 16 p) :
    InRange c scratchCellBytes p := by
  unfold NoWrap scratchCellBytes at hnw
  unfold InRange at h ⊢
  unfold scratchCellBytes
  have e : (c + 8#64).toNat = c.toNat + 8 := toNat_add_ofNat c 8 (by omega)
  rw [BitVec.toNat_sub, e] at h
  rw [BitVec.toNat_sub]
  have := p.isLt
  rcases Nat.lt_or_ge p.toNat (c.toNat + 8) with h1 | h1
  · rw [show 2 ^ 64 - (c.toNat + 8) + p.toNat = (p.toNat + 2 ^ 64 - (c.toNat + 8)) by omega,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [show 2 ^ 64 - (c.toNat + 8) + p.toNat = (p.toNat - (c.toNat + 8)) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    rw [show 2 ^ 64 - c.toNat + p.toNat = (p.toNat - c.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

omit [Kraken.Labels] in
/-- The cell's flag, length and state byte are not the `RawVecInner`'s. -/
theorem not_cell8 {c : BitVec 64} (hnw : NoWrap c scratchCellBytes) {i : Nat} (hi : i < scratchCellBytes)
    (h : i < 8 ∨ 24 ≤ i) : ¬ InRange (c + 8#64) 16 (c + BitVec.ofNat 64 i) := fun h' ↦ by
  unfold NoWrap scratchCellBytes at hnw
  unfold scratchCellBytes at hi
  unfold InRange at h'
  rw [BitVec.toNat_sub, toNat_add_ofNat c 8 (by omega), toNat_add_ofNat c i (by omega)] at h'
  rcases h with h | h
  · rw [show 2 ^ 64 - (c.toNat + 8) + (c.toNat + i) = (2 ^ 64 - 8 + i) by omega,
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rw [show 2 ^ 64 - (c.toNat + 8) + (c.toNat + i) = (i - 8) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h'
    omega

/-- **The scratch after `do_reserve_and_handle`** on the cell's `RawVecInner` (`GrownPost`, its block
nonempty and holding the length): worker `w`'s lines are the new block's. -/
theorem RtIn.of_reserve (hx : x.Ok) {d d' : MachineData} {l : BitVec 64 × Nat} {len f S : Nat}
    {σ σ' : RtState} (hrt : RtAt x.rt σ d.dmem) (hF : ScratchF d.dmem x.cell l f len)
    (hot : ∀ i < x.T, i ≠ x.w → ScratchAt d.dmem (scratchCell (x.tbs i) x.off) (x.lines i))
    (hR : RtFacts x σ l) (hk0 : Kept x.m0.dmem d.dmem) (hh : x.HoleIn d.dmem)
    (hscr : ∀ p, scratch d S p → scratchRet x.m0 x.n p) {h' : VecHdr}
    (hpost : RtPost x.rt S σ σ'
      (fun p ↦ InRange (x.cell + 8#64) 16 p ∨ InRegions ((hdrOf l).block 64) p) d d')
    (hraw : RawVecAt d'.dmem (x.cell + 8#64) h') (hlen : len ≤ h'.cap.toNat) (hc0 : 0 < h'.cap.toNat)
    (hal : h'.ptr.toNat % 64 = 0) (hbl : BlocksLive σ' d'.dmem (h'.block 64))
    (hlive : σ'.live = h'.block 64 ++ ((hdrOf l).block 64).foldl List.erase σ.live)
    (hmv : Moved S σ σ' d d' ((hdrOf l).block 64) (h'.block 64))
    (hno : NotOwned σ' [(x.cell + 8#64, 16)]) (hhk : HoleKept d d') :
    RtIn x d' (h'.ptr, h'.cap.toNat) len f := by
  have h0 := hx.wT
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  have hblk : h'.block 64 = [lineBlock (h'.ptr, h'.cap.toNat)] := block_of_pos hc0
  have hmem' : lineBlock (h'.ptr, h'.cap.toNat) ∈ h'.block 64 := by
    rw [hblk]; exact List.mem_singleton_self _
  obtain ⟨hlv', hmap', hnw'⟩ := hbl _ hmem'
  have hcnw : NoWrap x.cell scratchCellBytes := hF.2.2.2.2.2.2.2.2.2
  have hcm : Mapped d.dmem x.cell scratchCellBytes := hF.2.2.2.2.2.2.2.2.1
  have hR0 := hR.1 x.w h0
  rw [ScrCtx.linesW_self] at hR0
  -- The new block's bytes: the runtime's, unmapped or the old lines', and not the runtime's now.
  have hnew : ∀ p, InRange (lineBlock (h'.ptr, h'.cap.toNat)).1 (lineBlock (h'.ptr, h'.cap.toNat)).2 p →
      σ.own p ∨ (d.dmem.get? p).isNone ∨ InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦ by
    rcases hmv with he | hH
    · exact .inr (.inr (inRegions_hdrOf ⟨_, by rw [← he]; exact hmem', hp⟩))
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      rcases ((hH _ hmem').2.2 j hj).1 with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (inRegions_hdrOf h))
  have hnewOwn : ∀ p, InRange (lineBlock (h'.ptr, h'.cap.toNat)).1 (lineBlock (h'.ptr, h'.cap.toNat)).2 p →
      ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact hpost.2.2.1.1 _ hlv' j hj
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (d.dmem.get? p).isNone ∨
      InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦ by
    rcases hpost.2.2.2.2.1 p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h⟩)
    · exact .inr (.inr (inRegions_hdrOf h))
  -- Another worker's scratch: mapped, not the runtime's, apart from worker `w`'s.
  have other : ∀ j < x.T, j ≠ x.w → ∀ p, InScratch (scratchCell (x.tbs j) x.off) (x.lines j) p →
      (d.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InScratch x.cell l p := fun j hj hj0 p hp ↦ by
    have hsj := hot j hj hj0
    have hRj := hR.1 j hj
    rw [ScrCtx.linesW_ne hj0] at hRj
    refine ⟨?_, ?_, fun h ↦ ?_⟩
    · rcases hp with hp | hp
      · exact mapped_of_inRange hsj.2.2.2.2.2.2.2.2.1 hp
      · exact mapped_of_inRange hsj.2.2.2.2.2.2.2.1 hp
    · rcases hp with hp | hp
      · exact (hRj.2.2 p hp).1
      · have hpos : 0 < (x.lines j).2 := by
          rcases Nat.eq_zero_or_pos (x.lines j).2 with h' | h'
          · unfold InRange lineBlock at hp; simp only [h', Nat.mul_zero] at hp; omega
          · exact h'
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact hrt.2.1.1 _ (hRj.1 hpos) i hi
    · have := hR0.2.1 j hj (Ne.symm hj0) p
      rw [ScrCtx.linesW_ne hj0] at this
      exact this h hp
  have hnewOther : ∀ p, InRange (lineBlock (h'.ptr, h'.cap.toNat)).1 (lineBlock (h'.ptr, h'.cap.toNat)).2 p →
      ¬ InRange x.cell scratchCellBytes p ∧ ∀ j < x.T, j ≠ x.w →
        ¬ InScratch (scratchCell (x.tbs j) x.off) (x.lines j) p := fun p hp ↦ by
    refine ⟨fun hc ↦ ?_, fun j hj hj0 hs ↦ ?_⟩
    · rcases hnew p hp with h | h | h
      · exact (hR0.2.2 p hc).1 h
      · have := mapped_of_inRange hcm hc
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact (hR0.2.2 p hc).2.2 h
    · obtain ⟨hm, ho, hs0⟩ := other j hj hj0 p hs
      rcases hnew p hp with h | h | h
      · exact ho h
      · rw [Option.isNone_iff_eq_none.mp h] at hm
        cases hm
      · exact hs0 (.inr h)
  have hnone : ∀ p, (d.dmem.get? p).isNone → (x.m0.dmem.get? p).isNone := fun p h ↦ by
    cases h0 : x.m0.dmem.get? p
    · rfl
    · have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have toRtMem : ∀ p, σ.own p ∨ (d.dmem.get? p).isNone ∨ InRange (lineBlock l).1 (lineBlock l).2 p →
      RtMem x.σ0 x.T x.lines x.m0.dmem p := fun p h ↦ by
    rcases h with h | h | h
    · exact hR.2.2.2.1 p h
    · exact .inr (.inl (hnone p h))
    · exact hR.2.1 x.w h0 p (by rw [ScrCtx.linesW_self]; exact h)
  have hl64 : l.2 < 2 ^ 64 := by have := hF.2.2.2.2.2.2.1; unfold NoWrap lineBytes at this; omega
  have hlb : ∀ q ∈ (hdrOf l).block 64, q = lineBlock l ∧ 0 < l.2 := fun q hq ↦ by
    unfold VecHdr.block at hq
    split at hq
    · exact absurd hq List.not_mem_nil
    · next hne =>
      rw [List.mem_singleton] at hq
      subst hq
      have e : (BitVec.ofNat 64 l.2).toNat = l.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      refine ⟨by show (l.1, 64 * (BitVec.ofNat 64 l.2).toNat) = (l.1, lineBytes * l.2); rw [e]; rfl, ?_⟩
      rcases Nat.eq_zero_or_pos l.2 with h | h
      · exact absurd (by show BitVec.ofNat 64 l.2 = 0; rw [h]; rfl) hne
      · exact h
  have hkeep : ∀ b ∈ σ.live, (0 < l.2 → b ≠ lineBlock l) → b ∈ σ'.live := fun b hb hne ↦ by
    rw [hlive]
    refine List.mem_append_right _ ?_
    unfold VecHdr.block at hlb ⊢
    split
    · exact hb
    · next hc =>
      have := hlb _ (by simp only [hc, ↓reduceIte]; exact List.mem_singleton_self _)
      simp only [List.foldl_cons, List.foldl_nil]
      rw [this.1]
      exact (List.mem_erase_of_ne (hne this.2)).mpr hb
  have hback : ∀ b ∈ σ'.live, b ∉ h'.block 64 → b ∈ σ.live := fun b hb hn ↦ by
    rw [hlive, List.mem_append] at hb
    rcases hb with hb | hb
    · exact absurd hb hn
    · unfold VecHdr.block at hb
      split at hb
      · exact hb
      · simp only [List.foldl_cons, List.foldl_nil] at hb
        exact List.mem_of_mem_erase hb
  -- The old lines are no longer live: the call erased them, and `σ`'s blocks are pairwise apart.
  have hold : ∀ b ∈ σ'.live, b ∉ h'.block 64 → b ≠ lineBlock l := fun b hb hn he ↦ by
    subst he
    have hpos : 0 < (lineBlock l).2 := (hpost.2.2.1.2.2 _ hb).2.2.2.2.1
    have hl0 : 0 < l.2 := by unfold lineBlock lineBytes at hpos; dsimp only at hpos; omega
    have hnd : σ.live.Nodup := List.Pairwise.imp_of_mem (fun ha _ hap he ↦ by
      subst he
      have := (hrt.2.1.2.2 _ ha).2.2.2.2.1
      rcases hap with h | h <;> omega) hrt.2.1.2.1
    have e : (hdrOf l).block 64 = [lineBlock l] := by
      have ec : (BitVec.ofNat 64 l.2).toNat = l.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      rw [block_of_pos (h := hdrOf l) (by show 0 < (BitVec.ofNat 64 l.2).toNat; rw [ec]; exact hl0)]
      show [lineBlock (l.1, (BitVec.ofNat 64 l.2).toNat)] = _
      rw [ec]
    rw [hlive, List.mem_append, e] at hb
    rcases hb with hb | hb
    · exact hn hb
    · simp only [List.foldl_cons, List.foldl_nil] at hb
      exact ((List.Nodup.mem_erase_iff hnd).mp hb).1 rfl
  refine ⟨σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, ?_, fun i hi hi0 ↦ ?_, ?_, hh.of_kept hhk⟩
  · refine ScratchF.regrow hF hk hpost.2.2.2.1 (fun i hi hi' hRp ↦ ?_) hraw.1
      (by rw [show x.cell + 16#64 = x.cell + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hraw.2)
      hlen hal hnw' hmap'
    have hc : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
    rcases hRp with h | h | (h | h) | h
    · exact (hR0.2.2 _ hc).1 h
    · exact (hx.linesOff _ (.inl hc)).1 (hscr _ h)
    · exact not_cell8 hcnw hi hi' h
    · exact (hR0.2.2 _ hc).2.2 (inRegions_hdrOf h)
    · have := mapped_of_inRange hcm hc
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · refine (hot i hi hi0).of_sameOutside hk hpost.2.2.2.1 fun j hj _ hRp ↦ ?_
    have hs : InScratch (scratchCell (x.tbs i) x.off) (x.lines i) _ := .inl (inRange_self hj)
    obtain ⟨hm, ho, hs0⟩ := other i hi (by omega) _ hs
    rcases hRp with h | h | (h | h) | h
    · exact ho h
    · exact hx.scratchOff i hi _ hs (hscr _ h)
    · exact hs0 (.inl (cell8_sub hcnw h))
    · exact hs0 (.inr (inRegions_hdrOf h))
    · rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  refine ⟨fun i hi ↦ ⟨?_, fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨fun ho ↦ ?_, ((hR.1 i hi).2.2 p hp).2.1, fun hq ↦ ?_⟩⟩,
    fun i hi p hp ↦ ?_, fun b hb hne ↦ ?_, fun p hp ↦ toRtMem p (hown' p hp), fun b hb hn p hp ↦ ?_,
    fun p hp ↦ ?_, fun b hb hn ↦ ?_⟩
  · by_cases hi0 : i = x.w
    · subst hi0; rw [ScrCtx.linesW_self]; exact fun _ ↦ hlv'
    · rw [ScrCtx.linesW_ne hi0]
      intro hpos
      have hb := (hR.1 i hi).1
      rw [ScrCtx.linesW_ne hi0] at hb
      refine hkeep _ (hb hpos) fun _ he ↦ ?_
      have hp0 : InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2
          ((lineBlock (x.lines i)).1 + BitVec.ofNat 64 0) :=
        inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
      exact (other i hi hi0 _ (.inr hp0)).2.2 (.inr (by rw [← he]; exact hp0))
  · by_cases hi0 : i = x.w
    · subst hi0
      have hj0 : j ≠ x.w := Ne.symm hij
      rw [ScrCtx.linesW_self] at hp
      rw [ScrCtx.linesW_ne hj0] at hq
      rcases hp with hp | hp
      · have := hR0.2.1 j hj hij p (.inl hp)
        rw [ScrCtx.linesW_ne hj0] at this
        exact this hq
      · exact (hnewOther p hp).2 j hj hj0 hq
    · rw [ScrCtx.linesW_ne hi0] at hp
      by_cases hj0 : j = x.w
      · subst hj0
        rw [ScrCtx.linesW_self] at hq
        rcases hq with hq | hq
        · exact (other i hi hi0 p hp).2.2 (.inl hq)
        · exact (hnewOther p hq).2 i hi hi0 hp
      · rw [ScrCtx.linesW_ne hj0] at hq
        have := (hR.1 i hi).2.1 j hj hij p
        rw [ScrCtx.linesW_ne hi0, ScrCtx.linesW_ne hj0] at this
        exact this hp hq
  · rcases hown' p ho with h | h | h
    · exact ((hR.1 i hi).2.2 p hp).1 h
    · by_cases hi0 : i = x.w
      · subst hi0
        have := mapped_of_inRange hcm hp
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · have := (other i hi hi0 p (.inl hp)).1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · by_cases hi0 : i = x.w
      · subst hi0; exact (hR0.2.2 p hp).2.2 h
      · exact (other i hi hi0 p (.inl hp)).2.2 (.inr h)
  · by_cases hi0 : i = x.w
    · subst hi0
      rw [ScrCtx.linesW_self] at hq
      exact (hnewOther p hq).1 hp
    · rw [ScrCtx.linesW_ne hi0] at hq
      have := ((hR.1 i hi).2.2 p hp).2.2
      rw [ScrCtx.linesW_ne hi0] at this
      exact this hq
  · by_cases hi0 : i = x.w
    · subst hi0
      rw [ScrCtx.linesW_self] at hp
      exact toRtMem p (hnew p hp)
    · rw [ScrCtx.linesW_ne hi0] at hp
      have := hR.2.1 i hi p
      rw [ScrCtx.linesW_ne hi0] at this
      exact this hp
  · exact hkeep b (hR.2.2.1 b hb hne) fun hl0 he ↦ old_not_entry hx hR hl0 hb hne he
  · by_cases hbn : b ∈ h'.block 64
    · rw [hblk, List.mem_singleton] at hbn
      subst hbn
      exact toRtMem p (hnew p hp)
    · exact hR.2.2.2.2.1 b (hback b hb hbn) hn p hp
  · rcases hown' p hp with h | h | h
    · exact hR.2.2.2.2.2.1 p h
    · exact .inr (hnone p h)
    · exact hR.linesOut hx h
  · -- A block newly live, or an old line still live: the new block, or another worker's line.
    refine .inr ?_
    by_cases hbn : b ∈ h'.block 64
    · rw [hblk, List.mem_singleton] at hbn
      exact ⟨x.w, h0, by rw [ScrCtx.linesW_self]; exact hbn⟩
    · obtain hl | ⟨i, hi, he⟩ := hR.2.2.2.2.2.2 b (hback b hb hbn) hn
      · exact absurd hl List.not_mem_nil
      · have hi0 : i ≠ x.w := by
          rintro rfl
          rw [ScrCtx.linesW_self] at he
          exact hold b hb hbn he
        rw [ScrCtx.linesW_ne hi0] at he
        exact ⟨i, hi, by rw [ScrCtx.linesW_ne hi0]; exact he⟩

end

end

end ProverX64V3Clmul.Ntt
