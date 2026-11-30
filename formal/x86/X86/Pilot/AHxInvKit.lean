module

public import X86.Pilot.AHxInvCall
public import X86.Pilot.AHxTail

/-!
# `apply_hint`, arm 14: the leaves' conditions and boxes

`wordN1_of_word`: a small word's low byte. `byte_eval`, `c2_eval`, `ge2_eval`, `zero_eval`: `w33`'s branch
conditions as the contract's facts. `BoxW.keep`: a box through a walk writing nothing. `oomW`: the shared
`Fault::OutOfMemory` tail's box against the arm's window.
-/

namespace X86.Pilot.AHxInv

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages

@[expose] public section

theorem wordN1_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 256)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, u]
  omega

theorem byte_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 72 1).eval E = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 72 1) (.lit 0))).eval E = decide (v ≠ 0) := by
  show (!(CmpOp.apply .eq .W8 ((Sym.load 0 72 1).eval E) (BitVec.ofNat 64 0))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem c2_eval [Labels] {E : Env} {m : MachineData} (hbx : E.regs .rbx = dstOf m)
    (h15 : E.regs .r15 = BitVec.ofNat 64 (fpOf m)) (hd : (dstOf m).toNat < 2 ^ 32) (hf : fpOf m < 2 ^ 32) :
    c2S.eval E = BitVec.ofNat 64 (c2 m) := by
  show BinOp.apply .add .W64 (E.regs .rbx) (UnOp.apply .trunc .W32 (E.regs .r15)) = _
  rw [hbx, h15, Store.trunc32]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold c2
  omega

theorem ge2_eval [Labels] {E : Env} {c : Nat} (hc : c < 2 ^ 34) (h : c2S.eval E = BitVec.ofNat 64 c) :
    (SBool.not (SBool.cmp .ult .W64 c2S (.lit 268435456))).eval E = decide (2 ^ 28 ≤ c) := by
  show (!(CmpOp.apply .ult .W64 (c2S.eval E) (BitVec.ofNat 64 268435456))) = _
  rw [h]
  have hc' : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, hc']
  simp only [Nat.reducePow, Nat.reduceMod]
  by_cases h28 : 2 ^ 28 ≤ c
  · rw [decide_eq_true h28, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h28, decide_eq_true (by omega)]; rfl

theorem zero_eval [Labels] {E : Env} {lo hi : BitVec 64} (h8 : (Sym.load 0 80 8).eval E = lo)
    (h9 : (Sym.load 0 88 8).eval E = hi) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.load 0 88 8) (.load 0 80 8)) (.lit 0)).eval E =
      decide (lo = 0#64 ∧ hi = 0#64) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 0 88 8).eval E) ((Sym.load 0 80 8).eval E))
    (BitVec.ofNat 64 0) = _
  rw [h8, h9]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  by_cases h : lo = 0#64 ∧ hi = 0#64
  · rw [decide_eq_true h, h.1, h.2]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    exact h ⟨by rw [BitVec.or_eq_zero_iff] at he; exact he.2, by rw [BitVec.or_eq_zero_iff] at he; exact he.1⟩

variable [AllocModel]

theorem BoxW.keep {m d d' : MachineData} {b : BitVec 64} {t : Nat} (h : BoxW m d b t)
    (hf : SameOutside d.dmem d'.dmem (fun _ => False)) (hk : Kept d.dmem d'.dmem) : BoxW m d' b t := by
  obtain ⟨h0, h16, hF, hA, h4, hfr⟩ := h
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun _ _ h => h
  refine ⟨h0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨by rw [hl]; exact hA.1, fun q hq => (hl q).trans (hA.2 q hq), hA.3⟩, by rw [hf.wordN fun _ _ h => h]; exact h4,
    (hfr.trans hf).mono fun q h => h.elim id False.elim⟩

/-- The registry misses the arm's window. -/
theorem base_notWin {m : MachineData} (hb : MemAt (cStk - 8) m (MOf m)) : ∀ i < size,
    ¬Win m (base + BitVec.ofNat 64 i) := fun _ hi h => by
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hb.stk.wNw; rwa [cstk8] at h
  have wg : Apart (W (cStk - 8) m) (stack + cStk) base size := by have h := hb.stk.wG; rwa [cstk8] at h
  exact not_inRange_of_apart (apart_symm wg) base_nw wn hi h

/-- **The `Fault::OutOfMemory` tail's box** against the arm's window. -/
theorem oomW {m d d' : MachineData} (hb : MemAt (cStk - 8) m (MOf m)) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Win m)) (h : Oom m d d') : BoxW m d' (reg d' .rax) 6 := by
  obtain ⟨h0, h16, hF, hA, h6, hfr, -⟩ := h
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf (base_notWin hb)
  exact ⟨h0, h16, KWordAt.fresh_of hk hF, ⟨hA.1, fun q hq => (hA.2 q hq).trans (hl q), (hl _).symm.trans hA.3⟩, h6,
    (hf.trans hfr).mono fun q h => by
      rcases h with h | h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (w224_win hb h))⟩

end

end X86.Pilot.AHxInv
