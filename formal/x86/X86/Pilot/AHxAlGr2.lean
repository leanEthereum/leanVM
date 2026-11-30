module

public import X86.Pilot.AHxAlGr
public import X86.Pilot.BumpAtEff

/-!
# `cpu::execute::alloc`: `grow`'s return

`growEff`: from `note`'s memory `e` and `grow`'s call and return, the `Mem` at the return (`MemAt N`, the model
`mA`), the bytes outside the `Mem`, the window and the registry as at `e`, the frame above the return slot as at the
call.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN memEff_trans effOf)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

variable [AllocModel]

theorem growEff {m : MachineData} (hpre : Pre m) {e : DataMem} (hL : L41 m e) {d e3 : MachineData}
    (hd : CallAt m e d) (hdi : reg d .rdi = MOf m) (hsi : reg d .rsi = BitVec.ofNat 64 (nfA m - 1))
    (hbn : bA m < nfA m) (hu : usedAt e (MOf m) ≤ nfA m - 1) (hq : ExecGrow.Post d e3) :
    MemAt N (withMem m e3.dmem) (MOf m) ∧ memOf e3.dmem (MOf m) = mA m ∧
      (∀ q, (e.get? q).isSome → ¬InRange (MOf m) 144 q → ¬InMem e (MOf m) q → ¬WinN N m q →
        ¬InRange base size q → e3.dmem.get? q = e.get? q) ∧
      ∀ t, 8 ≤ t → t < 120 →
        e3.dmem.get? (R 112 m + BitVec.ofNat 64 t) = d.dmem.get? (R 112 m + BitVec.ofNat 64 t) := by
  have hA := hL.gs.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre.mem
  have hNc : N = 4296 := rfl
  have he : MemEff e d.dmem (MOf m) (WinN N m) (memOf e (MOf m)) := hA.walk hA.refl hd.so (fun _ h => h) hd.kp
  have hG : MemAt 296 d (MOf m) := hA.sub (d1 := d) he (hd.df.trans hpre.mem.stk.df.symm) hd.rsp (k := 112)
    (by unfold N cStk; omega) (by decide)
  have hM : ExecGrow.MOf d = MOf m := hdi
  have hnf := hL.nfle
  have hidx : ExecGrow.idxOf d = nfA m - 1 := by
    show (reg d .rsi).toNat = _
    rw [hsi, BitVec.toNat_ofNat]; omega
  obtain ⟨hGr, hu3, hlen3, hext, -⟩ := hq
  rw [hM] at hGr hu3 hlen3
  rw [hidx] at hu3
  have hud : usedAt d.dmem (MOf m) = usedAt e (MOf m) := congrArg MemW.used he.dec
  have hY : ∀ q, InRange (W 296 d) (stack + 296) q → ¬Put.Near d.dmem (MOf m) q := fun q h =>
    hG.winNear (effOf (hG.refl (X := fun _ => False))) (q := q) (h.mono (by omega))
  have hYX : ∀ q, InRange (W 296 d) (stack + 296) q → WinN N m q := fun q h =>
    hA.winSub (d1 := d) (k := 112) (n' := 296) hd.rsp (by unfold N cStk; omega) (h.mono (by omega))
  have huo : UsedOk e3.dmem (MOf m) := by
    unfold UsedOk
    rw [hu3, hlen3]
    unfold ExecGrow.tgt
    rw [hM, hidx]
    have : (nfA m - 1) / 65536 + 1 ≤ max (lenAt d.dmem (MOf m)) ((nfA m - 1) / 65536 + 1) := Nat.le_max_right _ _
    omega
  obtain ⟨hi3, -, hmo3, heff⟩ := Bump.at_eff hG.inv hG.hdr hG.hMap hG.hNw hG.hG hGr (c := nfA m - 1)
    (by rw [hu3, hud]; omega) huo (Y := InRange (W 296 d) (stack + 296)) (X := WinN N m)
    (fun q hq hs => hext q (fun hf => hq (by unfold ExecGrow.Fr at hf; rw [hM] at hf; exact hf)) hs) hY hYX
  have he3 : MemEff e e3.dmem (MOf m) (WinN N m) (memOf e3.dmem (MOf m)) :=
    memEff_trans he (heff.mem hi3 fun q h => .inr (.inr (.inl h))) fun q h => h
  have hM3 : MemAt N (withMem m e3.dmem) (MOf m) :=
    hA.sub (d1 := withMem m e3.dmem) he3 rfl (BitVec.sub_zero _).symm (k := 0) (by omega) (by decide)
  refine ⟨hM3, ?_, fun q hs h1 h2 h3 h4 => he3.same q fun h => ?_, fun t h1 h2 => hext _ (fun hf => ?_) ?_⟩
  · rw [hmo3, he.dec, hL.gs.mo]
    unfold mA
    simp only [hbn, ↓reduceIte]
  · rcases h with h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at hs; exact absurd hs (by decide)
    · exact h4 h
  · have hw := fr_win hpre.mem h2
    have e1 : (R 112 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 112 + t := by
      rw [toNat_add_ofNat _ _ (by omega_only [g2, g3, g4, g1, h2, hNc]), g2]
    have hdrM : ¬InRange (MOf m) 144 (R 112 m + BitVec.ofNat 64 t) := fun hx => by
      obtain ⟨i1, i2⟩ := inRange_eq hx
      rw [← i2] at hw
      exact not_inRange_of_apart hA.hW hA.hNw hA.stk.wNw i1 hw
    unfold ExecGrow.Fr at hf
    rw [hM] at hf
    rcases hf with hf | hf | hf | hf | hf
    · exact hdrM (by unfold InRange at hf ⊢; omega)
    · exact hdrM (hf.widen (by decide) hA.hNw (by decide))
    · rcases (effOf he).inMem ⟨_, Put.mem_arr, hf⟩ with hx | hx
      · exact hA.notMemQ hw hx
      · have : (e.get? (R 112 m + BitVec.ofNat 64 t)).isSome := hA.winSome hw
        rw [hx] at this
        exact absurd this (by decide)
    · obtain ⟨i1, i2⟩ := inRange_eq hf
      rw [← i2] at hw
      exact AHxBd.base_notWinN (a := withMem m e) hA rfl _ i1 hw
    · have eW : (W 296 d).toNat = (rspOf m).toNat - 112 - (stack + 296) := by
        unfold W; rw [hd.rsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
      rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [g3, g4, g1, hNc]), eW, e1] at hf
      omega
  · exact hd.kp _ (hA.winSome (fr_win hpre.mem h2))

end

end X86.Pilot.AHxAl
