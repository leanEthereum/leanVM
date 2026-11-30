module

public import X86.Pilot.AHxAlT

/-!
# `cpu::execute::alloc`: `ensure(nf - 1)`

`l53_none`: without `grow` (`base ≥ nf`, or `nf - 1` below `used`), `L53` at `note`'s memory (`ensure` keeps the
model). `growPre`: `grow`'s precondition at its call (`MemAt.sub`). `growEff`: at its return, `Bump.at_eff` gives the
model's `ensure(nf - 1)` and an effect in the window; the `MemAt` there, the bytes outside the `Mem` and the window
kept, the frame above the return slot as at the call.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN memEff_trans effOf)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

theorem ensure_id {x : MemW} {c : Nat} (h : c < x.used) : x.ensure c = x := by
  unfold MemW.ensure
  rw [Nat.max_eq_left (by omega)]

variable [AllocModel]

/-- The slot of `g^base` from `GS` with the powers past `base`. -/
theorem slot_ok {m : MachineData} {e : DataMem} (gs : GS m e) (hb : bA m < lenW e (gOf m)) :
    Mapped e (slA m e) 8 ∧ NoWrap (slA m e) 8 ∧ ∀ i < 8, ¬WinN N m (slA m e + BitVec.ofNat 64 i) := by
  have hle := gs.gp.lenle
  have pn := gs.gp.pNw
  unfold NoWrap at pn
  have e1 : (slA m e).toNat = (ptrW e (gOf m)).toNat + 8 * bA m := by
    unfold slA; rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨gs.gp.pMap.shift (by omega), by unfold NoWrap; rw [e1]; omega, fun i hi => ?_⟩
  have h := not_inRange_of_apart gs.aw.hp gs.gp.pNw gs.mem.stk.wNw (i := 8 * bA m + i) (by omega)
  unfold slA
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Without `grow`**: `L53` at `note`'s memory. -/
theorem l53_none {m : MachineData} {e : DataMem} (hL : L41 m e)
    (hn : ¬(bA m < nfA m ∧ usedAt e (MOf m) ≤ nfA m - 1)) : L53 m e := by
  obtain ⟨sM, sN, sW⟩ := slot_ok hL.gs hL.len
  have hu : usedAt e (MOf m) = (memOf m.dmem (MOf m)).used := congrArg MemW.used hL.gs.mo
  obtain ⟨d1, e1, d2, e2, hX, hNC, he⟩ := hL.hist
  refine ⟨hL.gs.mem, ?_, hL.gs.gp.sMap, sM, sN, sW, hL.pw, hL.nf,
    ⟨d1, e1, d2, e2, e2, e2, hX, hNC,
      ⟨fun h1 h2 => absurd ⟨h1, by rw [← he]; exact h2⟩ hn, fun _ => rfl⟩, he⟩,
    hL.nfle, hL.clt⟩
  rw [hL.gs.mo]
  unfold mA
  split
  · next h1 =>
    rw [ensure_id]
    have : ¬usedAt e (MOf m) ≤ nfA m - 1 := fun h2 => hn ⟨h1, h2⟩
    omega
  · rfl

/-- **`grow`'s precondition** at its call from `alloc`'s frame. -/
theorem growPre {m : MachineData} (hpre : Pre m) {e : DataMem} (hL : L41 m e) {d : MachineData} (hd : CallAt m e d)
    (hdi : reg d .rdi = MOf m) (hsi : reg d .rsi = BitVec.ofNat 64 (nfA m - 1)) : ExecGrow.Pre d := by
  have hA := hL.gs.mem
  have he : MemEff e d.dmem (MOf m) (WinN N m) (memOf e (MOf m)) := hA.walk hA.refl hd.so (fun _ h => h) hd.kp
  have hG : MemAt 296 d (MOf m) := hA.sub (d1 := d) he (hd.df.trans hpre.mem.stk.df.symm) hd.rsp (k := 112)
    (by unfold N cStk; omega) (by decide)
  have hM : ExecGrow.MOf d = MOf m := hdi
  have hnf := hL.nfle
  refine ⟨hG.stk, hG.al, ?_, by rw [hM]; exact hG.hMap, by rw [hM]; exact hG.hNw, by rw [hM]; exact hG.hG,
    by rw [hM]; exact hG.hW.mono (Nat.le_refl _) (by omega), by rw [hM]; exact hG.inv.pages, fun hc => ?_,
    fun j hj => ?_⟩
  · show (reg d .rsi).toNat < 2 ^ 32
    rw [hsi, BitVec.toNat_ofNat]; omega
  · rw [hM] at hc ⊢
    have h := hG.win _ Put.mem_arr (by show blkAt _ _ 24 ≠ 0; rw [blk_eq hc]; omega)
    have e : (vblk d.dmem (MOf m) 24).2 = capAt d.dmem (MOf m) * 24 := by
      show blkAt _ _ 24 = _; rw [blk_eq hc]
    rw [e] at h
    exact h.mono (Nat.le_refl _) (by omega)
  · rw [hM] at hj ⊢
    exact (hG.win _ (Put.mem_page hj) (show (1572864 : Nat) ≠ 0 by decide)).mono (Nat.le_refl _) (by omega)

end

end X86.Pilot.AHxAl
