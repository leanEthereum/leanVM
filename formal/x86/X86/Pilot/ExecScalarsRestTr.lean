module

public import X86.Pilot.ExecScalarsRestBlk
public import X86.Pilot.ExecScalarsRestKit
public import X86.Pilot.ExecScalarsFinCopy

/-!
# `cpu::execute::execute_scalars`: from the copy to the first `free`

From the copy's start (`d`, where `Rep` holds) to the first `free`'s call (`d'`), the writes are in the callees'
window, the counts word (frame 904) and the result (`X0`). So the blocks' bytes, the registry, every other frame word,
the blocks freed (`fgL`) and the blocks the `Execution` takes (`ob0`) are as they were.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.ExecScalarsModel
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsFinCopy

@[expose] public section

variable [AllocModel]

/-- What the copy and the walk to the first `free` write: the callees' window, the counts word, the result. -/
def X0 (m : MachineData) (q : BitVec 64) : Prop :=
  WinM m q ∨ InRange (at' (Fr m) 904) 8 q ∨ InRange (outP m) 248 q

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m) (ho : OutOk m) {d d' : DataMem}
  (hf : SameOutside d d' (X0 m))
include hs ho

/-- A frame byte off the counts word is not written. -/
theorem x0_fr {o n i : Nat} (hon : o + n ≤ 1744) (h9 : o + n ≤ 904 ∨ 912 ≤ o) (hi : i < n) :
    ¬X0 m (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have e1 := fr_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have eq : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + (o + i) := by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  rintro (h | h | h)
  · exact winM_fr hs hon hi h
  · have e9 : (at' (Fr m) 904).toNat = (Fr m).toNat + 904 := X86.Sym.toNat_add_ofNat _ _ (by omega)
    rw [X86.Sym.inRange_iff (by rw [e9]; omega), e9, eq] at h
    omega
  · have hw := fr_win hs hon hi
    have hA := ho.w
    have hWn := (win_facts hs).1
    unfold NoWrap at hWn
    have hOn := ho.nw
    unfold NoWrap at hOn
    rw [X86.Sym.inRange_iff hOn] at h
    rw [X86.Sym.inRange_iff hWn] at hw
    unfold Apart at hA
    omega

include hf in
/-- **Frame bytes off the counts word** kept. -/
theorem fr_ag {o n : Nat} (hon : o + n ≤ 1744) (h9 : o + n ≤ 904 ∨ 912 ≤ o) : Agree d d' (at' (Fr m) o) n :=
  fun _ hi => hf _ (x0_fr hs ho hon h9 hi)

include hf in
theorem fw0 {o : Nat} (hon : o + 8 ≤ 1744) (h9 : o + 8 ≤ 904 ∨ 912 ≤ o) :
    word d' (at' (Fr m) o) = word d (at' (Fr m) o) := (fr_ag hs ho hf hon h9).wd (Nat.le_refl 8)

include hf in
/-- **The registry** kept. -/
theorem live0 : ∀ q, live d' q = live d q := live_eq hf fun i hi h => by
  have hg := (win_facts hs).2
  have hWn := (win_facts hs).1
  rcases h with h | h | h
  · refine not_inRange_of_apart hg base_nw hWn hi ?_
    unfold WinM at h
    rw [X86.Sym.inRange_iff (by unfold NoWrap nWn at hWn; omega)] at h
    rw [X86.Sym.inRange_iff hWn]
    unfold nWn
    omega
  · obtain ⟨hk, he⟩ := inRange_eq h
    refine not_inRange_of_apart hg base_nw hWn hi ?_
    rw [← he]
    exact fr_win hs (o := 904) (n := 8) (by decide) hk
  · exact not_inRange_of_apart ho.g.symm base_nw ho.nw hi h

/-- A block of the representation: not written. -/
theorem x0_blk {S : Sem} {GR : GRep S} {n ns : Nat} (hr : Rep GR m (Wn m) nWn d (Fr m) n ns)
    {b : BitVec 64 × Nat} (hb : b ∈ blocks GR d (Fr m) n) {i : Nat} (hi : i < b.2) : ¬X0 m (b.1 + BitVec.ofNat 64
      i) := by
  have hb0 : b.2 ≠ 0 := by omega
  have hA := hr.win b hb hb0
  have hnw := (hr.own b hb hb0).2
  have hWn := (win_facts hs).1
  have hn := not_inRange_of_apart hA hnw hWn hi
  rintro (h | h | h)
  · refine hn ?_
    unfold WinM at h
    rw [X86.Sym.inRange_iff (by unfold NoWrap nWn at hWn; omega)] at h
    rw [X86.Sym.inRange_iff hWn]
    unfold nWn
    omega
  · obtain ⟨hk, he⟩ := inRange_eq h
    refine hn ?_
    rw [← he]
    exact fr_win hs (o := 904) (n := 8) (by decide) hk
  · obtain ⟨hk, he⟩ := inRange_eq h
    have hm := ho.map _ hk
    rw [he, hr.fresh b hb i hi] at hm
    exact absurd hm (by decide)

include hf in
theorem blk_ag {S : Sem} {GR : GRep S} {n ns : Nat} (hr : Rep GR m (Wn m) nWn d (Fr m) n ns)
    {b : BitVec 64 × Nat} (hb : b ∈ blocks GR d (Fr m) n) : Agree d d' b.1 b.2 :=
  fun _ hi => hf _ (x0_blk hs ho hr hb hi)

include hf in
theorem vblk_eq0 {o e : Nat} (hon : o + 24 ≤ 1744) (h9 : o + 24 ≤ 904 ∨ 912 ≤ o) :
    vblk d' (at' (Fr m) o) e = vblk d (at' (Fr m) o) e := by
  obtain ⟨a, b, -⟩ := vec_hdr (fr_ag hs ho hf hon h9)
  unfold vblk blkAt capAt
  rw [a, b]

include hf in
/-- **The blocks freed** as they were. -/
theorem fgL_eq {S : Sem} {GR : GRep S} {n ns : Nat} (hr : Rep GR m (Wn m) nWn d (Fr m) n ns) :
    fgL GR d' (Fr m) n = fgL GR d (Fr m) n := by
  have hl := fr_ag hs ho hf (o := 296) (n := 24) (by decide) (by decide)
  have eP : GPowX.mP d' (at' (Fr m) 296) = GPowX.mP d (at' (Fr m) 296) := hl.atR (o := 8) (by decide)
  have eN : GPowX.mN d' (at' (Fr m) 296) = GPowX.mN d (at' (Fr m) 296) := by
    unfold GPowX.mN; rw [hl.atR (o := 16) (by decide)]
  have eG := GR.congr d d' (at' (Fr m) 640) (fr_ag hs ho hf (o := 640) (n := 96) (by decide) (by decide))
    fun b hb => blk_ag hs ho hf hr (mem_g GR d (Fr m) n hb)
  have e0 : word d' (Fr m) = word d (Fr m) := by
    have := fw0 hs ho hf (o := 0) (by decide) (by decide)
    rwa [at0] at this
  unfold fgL lB cB eB nB tB
  rw [e296, eP, eN, eG.2.2, e0, at_add, at_add, vblk_eq0 hs ho hf (o := 328) (by decide) (by decide),
    vblk_eq0 hs ho hf (o := 352) (by decide) (by decide), vblk_eq0 hs ho hf (o := 912) (by decide) (by decide)]

include hf in
/-- **The blocks the `Execution` takes** as they were. -/
theorem ob0_eq {S : Sem} {GR : GRep S} {n ns : Nat} (hr : Rep GR m (Wn m) nWn d (Fr m) n ns) :
    ob0 d' (Fr m) = ob0 d (Fr m) := by
  have ha := fr_ag hs ho hf (o := 272) (n := 24) (by decide) (by decide)
  obtain ⟨-, hp, hl⟩ := vec_hdr ha
  have harr := blk_ag hs ho hf hr (mem_M GR d (Fr m) n (b := vblk d (at' (Fr m) 272) 24) (by simp))
  have hle := hr.pages.vec.le
  have hpp : ∀ j < lenAt d (at' (Fr m) 272), pptr d' (at' (Fr m) 272) j = pptr d (at' (Fr m) 272) j := fun j hj => by
    unfold pptr
    rw [hp]
    refine Agree.atR (agree_mono harr (vec_part hr.pages.vec)) (o := 24 * j + 8) (by omega)
  have hP : pgL d' (Fr m) = pgL d (Fr m) := by
    unfold pgL
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hR : rwL d' (Fr m) = rwL d (Fr m) := by
    unfold rwL
    exact List.map_congr_left fun t ht => by
      have ht := List.mem_range.mp ht
      rw [vblk_eq0 hs ho hf (o := 736 + 24 * t) (by omega) (by omega)]
  unfold ob0
  rw [hP, hR, at_add, vblk_eq0 hs ho hf (o := 272) (by decide) (by decide),
    vblk_eq0 hs ho hf (o := 376) (by decide) (by decide), vblk_eq0 hs ho hf (o := 880) (by decide) (by decide)]

end

end

end X86.Pilot.ExecScalarsRest
