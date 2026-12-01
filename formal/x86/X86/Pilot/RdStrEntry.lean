module

public import X86.Pilot.RdStrDefs

/-!
# `bytes::Reader::string`: the entry

The walk `wE`: `None` when the slice is shorter than `n` (`retNone`), the empty string for `n = 0` (`retEmpty`), else
the loop's head (`toHead`, the empty string on the frame, `self` advanced).
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

theorem trunc32 (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  show ((x.setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem zero32 (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.toNat % 2 ^ 32 = 0) := by
  show ((((x.setWidth 32 &&& x.setWidth 32).setWidth 64).setWidth 32) == (BitVec.ofNat 64 0).setWidth 32) = _
  rw [BitVec.and_self]
  rcases h : decide (x.toNat % 2 ^ 32 = 0) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem nOf_lt (m : MachineData) : nOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)

variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, `self`, `out`. -/
abbrev E0 (m : MachineData) : Env := Env.ofMachine m [(B m, 88), (selfOf m, 16), (outOf m, 24)] (fun _ => 0) 0

theorem E0_ok {m : MachineData} (hpre : Pre m) : (E0 m).WF ∧ Match (E0 m) SE m := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBS : Apart (B m) 88 (selfOf m) 16 := by have := hpre.sW; unfold Apart at this ⊢; omega
  have hBO : Apart (B m) 88 (outOf m) 24 := by have := hpre.oW; unfold Apart at this ⊢; omega
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hpre.sM, hpre.sN⟩, ⟨hpre.oM, hpre.oN⟩, trivial⟩ (by simp [hBS, hBO, hpre.so]),
    ?_⟩
  refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial
    trivial ⟨?_, ?_, trivial⟩
  · show reg m .rdi = (E0 m).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  · show reg m .rsi = (E0 m).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl

/-- The entry's values: `self`'s words, `n`. -/
theorem e0_vals {m : MachineData} (hpre : Pre m) :
    (E0 m).load 1 0 8 = p0Of m ∧ (E0 m).load 1 8 8 = word m.dmem (selfOf m + BitVec.ofNat 64 8) ∧
      nS.eval (E0 m) = BitVec.ofNat 64 (nOf m) := by
  refine ⟨(load_eq (r := 1) rfl hpre.sM (by decide)).trans (by rw [add_ofNat_zero]; rfl),
    load_eq (r := 1) rfl hpre.sM (by decide), trunc32 _⟩

/-- `self`'s words after the entry's writes. -/
theorem e0_self {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData} (hm : Match (E0 m) S d)
    (hwf : (E0 m).WF) (hrg : S.regions[1]? = some 16) (hs : selfOk S = true) (hle : nOf m ≤ lnOf m) :
    word d.dmem (selfOf m) = p0Of m + BitVec.ofNat 64 (nOf m) ∧
      word d.dmem (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lnOf m - nOf m) := by
  obtain ⟨l0, l8, hn⟩ := e0_vals hpre
  simp only [selfOk, Bool.and_eq_true, beq_iff_eq] at hs
  have hw := fun o (ho : o + 8 ≤ 16) => hm.word hwf (r := 1) (sz := 16) hrg rfl ho
  refine ⟨?_, ?_⟩
  · have e := hw 0 (by decide)
    rw [add_ofNat_zero, hs.1] at e
    rw [e]
    show BinOp.apply .add .W64 (nS.eval (E0 m)) ((E0 m).load 1 0 8) = _
    rw [hn, l0]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · rw [hw 8 (by decide), hs.2]
    show BinOp.apply .sub .W64 ((E0 m).load 1 8 8) (nS.eval (E0 m)) = _
    rw [hn, l8]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold lnOf at hle
    have := nOf_lt m
    have := (word m.dmem (selfOf m + BitVec.ofNat 64 8)).isLt
    rw [Nat.mod_eq_of_lt (a := nOf m) (by omega)]
    unfold lnOf
    omega

end

end X86.Pilot.RdStr
