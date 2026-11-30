module

public import X86.Pilot.ExecScalarsRestVec
public import X86.Pilot.DropGPowSpec
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the first walk, the drop, the return

`first`: from the copy (1111) the result's three words and the hints table's `free` (to 1118, the base `RB`).
`dstep`: the `GPow`'s drop glue on frame 640 (1259 to 1263), its blocks the representation's (`GDropLaw`). `fin_post`:
the postcondition's memory facts from the base and the frees' effect; `estep`: the pops and the return.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsLiveKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel]

/-- **The `GPow`'s drop** (an instantiation law, as `NoteLaw`): at a `GPow` the representation accepts, its blocks
live at their sizes, the drop glue's blocks are among its blocks, nonnull and nonempty, and a nonnull box has at least
16 bytes. -/
def GDropLaw {S : Sem} (GR : GRep S) : Prop :=
  ∀ md : MachineData, GR.ok md.dmem (DropGPow.selfOf md) →
    (∀ b ∈ GR.blk md.dmem (DropGPow.selfOf md), b.2 ≠ 0 → live md.dmem b.1 = some b.2) →
    List.Sublist (DropGPow.blocks md) (GR.blk md.dmem (DropGPow.selfOf md)) ∧
      (∀ b ∈ DropGPow.blocks md, b.1 ≠ 0 ∧ b.2 ≠ 0) ∧
      (DropGPow.boxOf md ≠ 0 → 16 ≤ DropGPow.sz md (DropGPow.boxOf md))

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

theorem eff_refl (d : MachineData) : Eff d d [] (Wn m) (stack + cStk) :=
  Eff.none (winM_nw hs) (by have := (win_facts hs).2; unfold Apart nWn at *; omega) (fun _ _ => rfl) (Kept.refl _) rfl

/-- A block the frees did not release: its bytes and registry entry kept. -/
theorem keepB {d0 d : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    (he : Eff d0 d L (Wn m) (stack + cStk)) {c : BitVec 64 × Nat}
    (hc : c.2 ≠ 0 → NoWrap c.1 c.2 ∧ Apart c.1 c.2 (Wn m) nWn ∧ Apart c.1 c.2 base size)
    (hcL : ∀ b ∈ L, RR b c) : Agree d0.dmem d.dmem c.1 c.2 ∧ (c.2 ≠ 0 → live d.dmem c.1 = live d0.dmem c.1) := by
  refine ⟨fun i hi => he.2.2.1 _ fun h => ?_, fun h0 => he.2.1 _ fun b hb e => (hcL b hb (hL b hb).2.1 h0).1 e.symm⟩
  have h0 : c.2 ≠ 0 := by omega
  obtain ⟨c1, c2, c3⟩ := hc h0
  rcases h with ⟨b, hb, h⟩ | h | h
  · obtain ⟨-, b2, -, -, b5, -, -⟩ := hL b hb
    exact notIn_of_apart (hcL b hb b2 h0).2.symm c1 b5 hi h
  · exact notIn_of_apart c3 c1 base_nw hi h
  · refine notIn_of_apart c2 c1 (win_facts hs).1 hi ?_
    have hW := (win_facts hs).1
    unfold NoWrap nWn at hW
    rw [X86.Sym.inRange_iff (by omega)] at h
    rw [X86.Sym.inRange_iff (by unfold nWn; omega)]
    unfold nWn
    omega

/-- Frame bytes at a point: the base's. -/
theorem pt_ag {d0 d : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    (he : Eff d0 d L (Wn m) (stack + cStk)) {o n : Nat} (hon : o + n ≤ 1744) : Agree d0.dmem d.dmem (at' (Fr m) o) n :=
  fun i hi => he.2.2.1 _ fun h => by
    have hw := fr_win hs hon hi
    obtain ⟨hk, he'⟩ := inRange_eq hw
    have hWn := (win_facts hs).1
    rcases h with ⟨b, hb, h⟩ | h | h
    · exact win_notIn hs hL hk ⟨b, hb, by rw [he']; exact h⟩
    · exact not_inRange_of_apart (win_facts hs).2.symm hWn base_nw hk (by rw [he']; exact h)
    · exact winM_fr hs hon hi h

end

omit [AllocModel] in
/-- The `Execution`'s blocks through a change keeping the result's bytes and the page array. -/
theorem outBlocks_keep {d d' : DataMem} {o : BitVec 64} (ho : Agree d d' o 248)
    (harr : Agree d d' (ptrAt d o) (24 * lenAt d o)) : outBlocks d' o = outBlocks d o := by
  have vb : ∀ x e, x + 24 ≤ 248 → vblk d' (at' o x) e = vblk d (at' o x) e := fun x e hx => by
    obtain ⟨a, b, -⟩ := vec_hdr (Agree.sub ho hx)
    unfold vblk blkAt capAt
    rw [a, b]
  obtain ⟨a, b, c⟩ := vec_hdr (agree_mono ho (by decide : 24 ≤ 248))
  have v0 : vblk d' o 24 = vblk d o 24 := by unfold vblk blkAt capAt; rw [a, b]
  unfold outBlocks
  rw [v0, c, vb 32 4 (by decide), vb 200 4 (by decide)]
  congr 2
  · congr 1
    exact List.map_congr_left fun j hj => by
      have hj := List.mem_range.mp hj
      unfold pptr
      rw [b, Agree.atR harr (o := 24 * j + 8) (by omega)]
  · congr 1
    exact List.map_congr_left fun t ht => vb _ 4 (by have := List.mem_range.mp ht; omega)

/-- **The postcondition's memory** from the base and the frees' effect: data memory kept, the caller's bytes, the
`Execution`, its blocks fresh. -/
theorem fin_post {S : Sem} {GR : GRep S} {m : MachineData} {sF : StW S.G} {d0 dF : MachineData}
    (hB : RB GR m sF d0) {L : List (BitVec 64 × Nat)}
    (hLf : ∀ b ∈ L, b ∈ fgL GR d0.dmem (Fr m) (reg d0 .rdi) (ctx m).nops ∧ b.2 ≠ 0)
    (he : Eff d0 dF L (Wn m) (stack + cStk)) :
    Kept m.dmem dF.dmem ∧ SameOutside m.dmem dF.dmem (PostX m) ∧ ExecAt (ctx m) sF dF.dmem (outP m) ∧
      ∀ b ∈ outBlocks dF.dmem (outP m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none := by
  have hs := hB.hs
  have ho := hB.out
  have hL : ∀ b ∈ L, OwnR m d0.dmem b := fun b hb => hB.own b (hLf b hb).1 (hLf b hb).2
  have hfr : ∀ q, (∃ b ∈ L, InRange b.1 b.2 q) → m.dmem.get? q = none := fun q ⟨b, hb, h⟩ => by
    obtain ⟨hj, he'⟩ := inRange_eq h
    rw [← he']
    exact hB.ffresh b (hLf b hb).1 _ hj
  have hW := (win_facts hs).1
  have winS : ∀ q, WinM m q → InRange (Wn m) nWn q := fun q h => by
    unfold NoWrap nWn at hW
    unfold WinM at h
    rw [X86.Sym.inRange_iff (by omega)] at h
    rw [X86.Sym.inRange_iff (by unfold nWn; omega)]
    unfold nWn
    omega
  have hO : Agree d0.dmem dF.dmem (outP m) 248 := fun i hi => he.2.2.1 _ fun h => by
    rcases h with ⟨b, hb, h⟩ | h | h
    · obtain ⟨-, b2, -, -, b5, -, -⟩ := hL b hb
      exact notIn_of_apart (hB.ofl b (hLf b hb).1 b2).symm ho.nw b5 hi h
    · exact notIn_of_apart ho.g ho.nw base_nw hi h
    · exact notIn_of_apart ho.w ho.nw hW hi (winS _ h)
  have hb' : ∀ c ∈ outBlocks d0.dmem (outP m), Agree d0.dmem dF.dmem c.1 c.2 ∧
      (c.2 ≠ 0 → live dF.dmem c.1 = live d0.dmem c.1) := fun c hc => by
    rw [hB.oeq] at hc
    exact keepB hs hL he (hB.oown c hc) fun b hb => hB.ob b (hLf b hb).1 c hc
  have hex := execAt_keep hB.exec hO hb'
  have eOB : outBlocks dF.dmem (outP m) = outBlocks d0.dmem (outP m) :=
    outBlocks_keep hO (agree_elems hB.exec.pages.vec (hb' _ out_arr).1)
  refine ⟨fun q h => he.2.2.2.1 q (fun hx => by rw [hfr q hx] at h; exact absurd h (by decide)) (hB.kept q h),
    fun q hq => (he.2.2.1 q fun h => ?_).trans (hB.same q hq), hex, ?_⟩
  · rcases h with h | h | h
    · exact hq (.inr (.inr (.inr (hfr q h))))
    · exact hq (.inr (.inr (.inl h)))
    · exact hq (.inl (winS q h))
  · rw [eOB, hB.oeq]
    exact hB.ofresh

end

end X86.Pilot.ExecScalarsRest
