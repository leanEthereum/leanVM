module

public import X86.Auto.RoundInv

/-!
# `Sumcheck::round`: the callees' preconditions from the views (`F128::inv`)
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

/-- `lanes::x86::mul`'s table through the state's changes: mapped, holding `G_SPILL`. -/
theorem fmKeepV (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d) :
    Mapped d FieldMul.tableAddr 16 ∧ word128 d FieldMul.tableAddr = EqTableSerial.gSpill := by
  have hk := roKeep hv h (c := (FieldMul.tableAddr, 16)) (by simp [ro])
  have hn : NoWrap FieldMul.tableAddr 16 := hv.toClassic.fmN
  refine ⟨mapped_same (hv.ps.sepO.map (FieldMul.tableAddr, 16) (by simp [ro])) hk, ?_⟩
  have e : word128 d FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
    unfold word128
    have h8 := hk.word hn (o := 8) (by show 8 + 8 ≤ 16; omega)
    have h0 := hk.word hn (o := 0) (by show 0 + 8 ≤ 16; omega)
    rw [BitVec.add_zero] at h0
    rw [h8, h0]
  rw [e]
  exact hv.fmV

/-- **`F128::inv`'s precondition** at the call (RSP at `R 112`): the state's tables and its window. -/
theorem invPre (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : MachineData} (h : Ps m t ds d.dmem)
    (hsp : rspOf d = R 112 m) (hK : 184 ≤ (rspOf d).toNat)
    (hWm : Mapped d.dmem (rspOf d - BitVec.ofNat 64 184) 192) (hWn : NoWrap (rspOf d - BitVec.ofNat 64 184) 192) :
    X86.Auto.FInv.Pre d := by
  have hc := hv.toClassic
  have g := geo hv
  have hal := hv.al
  have h0 := g.h0
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  obtain ⟨hmap, hw⟩ := fmKeepV hv h
  refine ⟨⟨hK, ?_, hWm, hWn, bytes_same hv.ivG (roKeep hv h (c := (F128Inv.G, 16)) (by simp [ro]))
      (by show F128Inv.gBytes.length ≤ 16; decide +kernel),
    hc.ivGN, hv.ivGA, Round.inv_apart hc hsp hc.ivGW,
    bytes_same hv.ivT (roKeep hv h (c := (X86.Pilot.F64Inv.T, 128)) (by simp [ro]))
        (by show X86.Pilot.F64Inv.stepBytes.length ≤ 128; decide +kernel), hc.ivTN,
    Round.inv_apart hc hsp hc.ivTW⟩, hmap, hw, hc.fmN, hv.fmA, Round.inv_apart hc hsp hc.fmW⟩
  rw [hsp, e1]
  omega_only [hal, h0]

/-- **`F128::inv`'s effect** on the views: the window only. -/
theorem invPost (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d1 d2 : MachineData} (h : Ps m t ds d1.dmem)
    (hsp : rspOf d1 = R 112 m) (hq : X86.Pilot.F128Inv.Post d1 d2) :
    Ps m t ds d2.dmem ∧ SameOn d1.dmem d2.dmem (selfOf m, 40) := by
  have hs : SameOutside d1.dmem d2.dmem fun a => InRange (R 112 m - BitVec.ofNat 64 184) 184 a := by
    have := hq.2.2.1
    unfold X86.Pilot.F128Inv.W at this
    rw [hsp] at this
    exact this
  exact psWin hv h (K := 184) (by omega) hs hq.2.2.2.2.1

end

end

end X86.Auto.Rnd
