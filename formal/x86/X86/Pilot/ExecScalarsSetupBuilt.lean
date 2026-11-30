module

public import X86.Pilot.ExecScalarsSetupBKeep

/-!
# `cpu::execute::execute_scalars`: the structures built by 142 through later changes

`built_keep`: `Built` (the `GPow`, the `Mem`, `next` and its zero words) through a change whose bytes are the entry's
data memory outside the three headers, the registry, bytes that were not data memory, or bytes of the owned blocks
`L` past `next`'s, keeping every live registry entry; the blocks' list unchanged.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

/-- **`Built` through a change.** -/
theorem built_keep {S : Sem} {GR : GRep S} {m : MachineData} {s0 : StW S.G} (hs : Stk (1736 + cStk) m)
    {d d' : DataMem} {L : List (BitVec 64 × Nat)} (hkm : Kept m.dmem d) (bt : Built GR m s0 d)
    (own : Own m d (aBlk GR d m ++ L)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → ((m.dmem.get? q).isSome ∧ ¬InRange (mM m) 144 q ∧ ¬InRange (gG m) 96 q ∧
      ¬InRange (aA m) 24 q) ∨ InRange base size q ∨ d.get? q = none ∨ ∃ b ∈ L, InRange b.1 b.2 q)
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    Built GR m s0 d' ∧ aBlk GR d' m = aBlk GR d m := by
  have own' : Own m d (mgBlk GR d m ++ ([vblk d (aA m) 8] ++ L)) := by
    rw [← List.append_assoc]; exact own
  have hX' : ∀ q, X q → ((m.dmem.get? q).isSome ∧ ¬InRange (mM m) 144 q ∧ ¬InRange (gG m) 96 q) ∨
      InRange base size q ∨ d.get? q = none ∨ ∃ b ∈ [vblk d (aA m) 8] ++ L, InRange b.1 b.2 q := fun q hx => by
    rcases hX q hx with ⟨h1, h2, h3, -⟩ | h | h | ⟨b, hb, h⟩
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨b, List.mem_append_right _ hb, h⟩))
  obtain ⟨mi', md, mb, gi', gd, gb⟩ := bkeep hs hkm own' hX' bt.inv bt.mi hf hlv
  have hF := fr_nw hs
  have eA : (aA m).toNat = (Fr m).toNat + 912 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hAn : NoWrap (aA m) 24 := by unfold NoWrap; rw [eA]; omega
  have vM : vblk d (aA m) 8 ∈ aBlk GR d m ++ L :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  -- `next`'s header and block are not changed
  have hA : Agree d d' (aA m) 24 := fun i hi => hf _ fun hx => by
    have hq := X86.inRange_add hAn hi
    obtain ⟨hm, hg⟩ := hdr_ok hs (o := 912) (n := 24) (by decide) hq
    rcases hX _ hx with ⟨-, -, -, h4⟩ | h | h | ⟨b, hb, h⟩
    · exact h4 hq
    · exact hg h
    · have := hkm _ hm
      rw [h] at this
      exact absurd this (by decide)
    · rw [inF (own.fresh b (List.mem_append_right _ hb)) h] at hm
      exact absurd hm (by decide)
  have hap := own.apart
  unfold apartL at hap
  have hbA : ∀ hc : capAt d (aA m) ≠ 0, Agree d d' (ptrAt d (aA m)) (capAt d (aA m) * 8) := fun hc i hi => by
    have h0 : (vblk d (aA m) 8).2 = capAt d (aA m) * 8 := by
      show blkAt d (aA m) 8 = _; unfold blkAt; simp only [hc, ↓reduceIte]
    have hb0 : (vblk d (aA m) 8).2 ≠ 0 := by rw [h0]; omega
    obtain ⟨bM, bN⟩ := own.own _ vM hb0
    have hq : InRange (vblk d (aA m) 8).1 (vblk d (aA m) 8).2 (ptrAt d (aA m) + BitVec.ofNat 64 i) :=
      X86.inRange_add bN (by rw [h0]; exact hi)
    refine hf _ fun hx => ?_
    rcases hX _ hx with ⟨h1, -⟩ | h | h | ⟨b, hb, h⟩
    · rw [inF (own.fresh _ vM) hq] at h1
      exact absurd h1 (by decide)
    · exact byte_apart (own.gh _ vM hb0) bN base_nw hq h
    · have := mapped_in bM hq
      rw [h] at this
      exact absurd this (by decide)
    · have p1 := inRange_pos h
      have hr := (List.pairwise_append.mp hap).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) b hb
        hb0 (by omega)
      exact byte_apart hr bN (own.own b (List.mem_append_right _ hb) (by omega)).2 hq h
  obtain ⟨-, hpe, hle⟩ := vec_hdr hA
  have hnext : VecAt d' (aA m) 8 := vecAt_keepL bt.next hA hbA fun hc => hlv _
    (first_some (bt.next.own hc).2.2.1 (by have := bt.next.capOk; omega))
  have hab : aBlk GR d' m = aBlk GR d m := by
    unfold aBlk mgBlk
    rw [mb, gb, vblk_eq hA]
  refine ⟨⟨gi', gd.trans bt.dec, mi', md.trans bt.mem, hnext, by rw [hle]; exact bt.nextLen, fun i hi => ?_,
    gi'.live⟩, hab⟩
  have hl := bt.next.le
  rw [bt.nextLen] at hl
  have hc : capAt d (aA m) ≠ 0 := by omega
  rw [hpe, ← bt.zero i hi]
  exact word_congr fun j hj => by
    unfold at'
    rw [add2]
    exact hbA hc _ (by omega)

end

end X86.Pilot.ExecScalarsSetup
