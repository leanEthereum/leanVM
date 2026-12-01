module

public import X86.Auto.FindFirstInv
public import X86.Auto.EvArith

/-!
# `find_first`: `first_nonce`'s arguments, precondition and result at the call

`fnPre`: the precondition from the views (`FirstNonce.preV` over `Sep.sub`). `fnTag`: the postcondition's RAX as the
predicate.
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (predV firstIn Enc stV enV bbV)
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- `first_nonce` writes its window only. -/
theorem fnS (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post) :
    StackSpec X86.Code.F.Lanes_first_nonce_b25aaf49.sym FirstNonce.Pre FirstNonce.Post 2832 :=
  ⟨hfn, fun _ _ h => ⟨h.2.1, h.2.2⟩⟩

/-- **`first_nonce`'s precondition** at the call (its window at `W m`), from the views. -/
theorem fnPre (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (ht : FirstNonce.tplOf d = tplP m) (ha : FirstNonce.atOf d = lane m)
    (hsp : rspOf d = W m + BitVec.ofNat 64 2832) (hdf : d.df = false) : FirstNonce.Pre d := by
  have hn := nwW hpre
  unfold NoWrap at hn
  have hT : FirstNonce.TOf d = W m := by unfold FirstNonce.TOf; rw [hsp, BitVec.add_sub_cancel]
  refine FirstNonce.preV ((hpre.sep.kept hk).sub (I := [0]) (J := [5, 6, 7, 8]) (by decide)
    (.cons ⟨_, rfl, by rw [hT]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil)
    (by rw [FirstNonce.roV, ht]
        exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
          (.cons ⟨_, rfl, wi_refl _⟩ .nil)))) (by decide))
    (hpre.tabs.keep (keep hpre hw (j := 6) rfl (by decide)) (keep hpre hw (j := 7) rfl (by decide))
      (keep hpre hw (j := 8) rfl (by decide))) (ha ▸ hpre.lane25) ?_ hdf
  rw [hsp, toNat_add_ofNat _ _ (by omega)]
  omega

open Classical in
/-- **`first_nonce`'s result**: RAX whether batch `w + i` finds a nonce. -/
theorem fnTag (hpre : PreV m) {d d' : MachineData} (hw : Wr m d.dmem) (ht : FirstNonce.tplOf d = tplP m)
    (ha : FirstNonce.atOf d = lane m) {i : Nat} (hs : FirstNonce.sOf d = (stV (wOf m) (frm m) i).toNat)
    (he : FirstNonce.eOf d = (enV (wOf m) i).toNat) (hmk : FirstNonce.maskOf d = (1 <<< bits m) - 1)
    (hq : FirstNonce.Post d d') : d'.regs.get64 .rax = if predB m i then 1 else 0 := by
  have hst : FirstNonce.tplState d = lanesAt m.dmem (tplP m) := by
    unfold FirstNonce.tplState; rw [ht]; exact (words hpre hw).2.2.2
  obtain ⟨hres, -, -⟩ := hq
  rw [hst, ha, hs, he, hmk] at hres
  unfold predB pred predV
  rcases hres with ⟨h1, g, -, hg1, hg2, hg3, -⟩ | ⟨h0, hn⟩
  · rw [h1, decide_eq_true ⟨g, hg1, hg2, hg3⟩]; rfl
  · rw [h0, decide_eq_false fun ⟨g, hg1, hg2, hg3⟩ => hn g hg1 hg2 hg3]; rfl

omit [XHostV] [AllocModel] in
/-- The callee's window inside the frame. -/
theorem Wr.call {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' (InRange (W m) 2832)) : Wr m d' :=
  fun a ha => (h a fun h' => ha ⟨_, List.mem_singleton_self _, by unfold In InRange at *; dsimp only at *; omega⟩).trans
    (hw a ha)

end

end

end X86.Auto.FindFirst
