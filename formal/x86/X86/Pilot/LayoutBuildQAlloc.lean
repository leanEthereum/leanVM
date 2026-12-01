module

public import X86.Pilot.LayoutBuildMallocStep
public import X86.Pilot.LayoutBuildQWalks
public import X86.Pilot.RustAllocKit

/-!
# `cpu::layout::build`: `QAllocOk`, the arithmetic and the frame

`committed_len` as the binary computes it (`qS_eval`: `n_lanes << ((mu + 58) mod 64)`, exact under `Checks.qSz`), its
check never trapping (`capC_false`), the zero test (`zC_eval`); the environment of block 7's walk (`E7`); the layout's
bytes as at the entry (`layByte`); the frame's words through a walk whose region 0 is the stack at `B0 m` (`cfW`); the
stack's facts `__rust_alloc` needs (`rstk`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildQWalks

@[expose] public section

/-! ## Arithmetic -/

/-- The shift's count: `mu + 58` in AL, masked to six bits. -/
theorem cnt_sc (a M : BitVec 64) :
    shiftCount .W64 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 a (UnOp.apply .trunc .W8 M))
      (BinOp.apply .add .W8 (BitVec.ofNat 64 58) (BinOp.apply .merge .W8 a (UnOp.apply .trunc .W8 M)))) =
      (M.toNat % 256 + 58) % 64 := by
  simp only [shiftCount, shiftMask, BinOp.apply, UnOp.apply, Gf2.low8_replaceLow]
  simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`committed_len`** as the binary computes it, when it fits. -/
theorem qS_eval [Labels] {E : Env} {L M : BitVec 64} (hL : E.load 1 104 8 = L) (hM : E.load 1 96 1 = M)
    (hb : L.toNat * 2 ^ ((M.toNat % 256 + 58) % 64) < 2 ^ 64) :
    qS.eval E = BitVec.ofNat 64 (L.toNat * 2 ^ ((M.toNat % 256 + 58) % 64)) := by
  apply BitVec.eq_of_toNat_eq
  have e := cnt_sc (E.regs .rax) M
  simp only [qS, cntS, alS, Sym.eval, hL, hM] at e ⊢
  simp only [BinOp.apply, low_W64, ext_W64] at e ⊢
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]

theorem gtF {x c : Nat} (hx : x ≤ c) (hc : c < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 c) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 c)) = false := by
  rcases Nat.lt_or_eq_of_le hx with h1 | rfl
  · simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (Nat.lt_trans h1 hc), h1, decide_true, Bool.not_true, Bool.false_and]
  · simp only [CmpOp.apply, beq_self_eq_true, Bool.not_true, Bool.and_false]

/-- The byte size. -/
theorem dS_eval [Labels] {E : Env} {q : Nat} (hq : qS.eval E = BitVec.ofNat 64 q) (hb : 8 * q < 2 ^ 64) :
    dS.eval E = BitVec.ofNat 64 (8 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [dS, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm,
    Nat.mod_eq_of_lt hb]

/-- **The capacity check passes** when the byte size is at most `isize::MAX - 7`. -/
theorem capC_false [Labels] {E : Env} {q : Nat} (hq : qS.eval E = BitVec.ofNat 64 q) (hb : 8 * q ≤ 9223372036854775800)
    (hbp : E.regs .rbp = 9223372036854775800#64) : capC.eval E = false := by
  have hd := dS_eval hq (by omega)
  have hh : hiS.eval E = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hiS, Sym.eval, BinOp.apply, low_W64, ext_W64, hq,
      show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl]
    show ((BitVec.ofNat 64 q) >>> 61).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]
    show q / 2 ^ 61 = 0
    exact Nat.div_eq_of_lt (by omega)
  have hg : gtS.eval E = 0#64 := by
    simp only [gtS, Sym.eval, SBool.eval, hd, hbp]
    rw [gtF (by omega) (by decide)]
    rfl
  simp only [capC, orS, SBool.eval, Sym.eval, hh, hg]
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  decide

/-- The zero test. -/
theorem zC_eval [Labels] {E : Env} {q : Nat} (hq : qS.eval E = BitVec.ofNat 64 q) (hb : 8 * q < 2 ^ 64) :
    zC.eval E = decide (q = 0) := by
  simp only [zC, SBool.eval, Sym.eval, dS_eval hq hb, andz, ofNat_eq0 hb]
  by_cases h : q = 0
  · subst h; rfl
  · have h8 : 8 * q ≠ 0 := by omega
    simp [h, h8]

section
variable [AllocModel]

/-! ## The environment and the layout -/

/-- Block 7's environment: the stack, the layout's first 112 bytes. -/
def E7 (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (layP m, 112)] (fun _ => 0) ret

theorem e7_wf {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hk : Kept m.dmem d.dmem)
    (ret : BitVec 64) : (E7 m d ret).WF := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have ln : NoWrap (layP m) 208 := h.hNw (layP m, 208) (by simp [hdrs])
  have lw : Apart (layP m) 208 (W D m) (wN D + 8) := h.hW (layP m, 208) (by simp [hdrs])
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb := hN.b0
  unfold Apart at lw
  rw [hw] at lw
  have a0l : Apart (B0 m) 760 (layP m) 112 := by
    unfold Apart
    rw [hb]
    omega_only [lw, r0, big]
  refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩,
    ⟨(lm.mono (by decide : 112 ≤ 208)).of_kept hk, ln.mono (by decide : 112 ≤ 208)⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact a0l

/-- A byte of the layout, as at the entry. -/
theorem layByte {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : DataMem}
    (hkp : Keep D m d) {j : Nat} (hj : j < 208) :
    d.get? (layP m + BitVec.ofNat 64 j) = m.dmem.get? (layP m + BitVec.ofNat 64 j) := by
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have ln : NoWrap (layP m) 208 := h.hNw (layP m, 208) (by simp [hdrs])
  have lw : Apart (layP m) 208 (W D m) (wN D + 8) := h.hW (layP m, 208) (by simp [hdrs])
  have lg : Apart (layP m) 208 base size := h.hG (layP m, 208) (by simp [hdrs])
  refine hkp.fr _ fun hx => ?_
  rcases hx with hx | hx | hx
  · exact not_inRange_of_apart (lw.mono (Nat.le_refl _) (Nat.le_add_right _ _)) ln (h.wNw.mono (by omega)) hj hx
  · exact not_inRange_of_apart lg ln base_nw hj hx
  · have := lm j hj
    rw [hx] at this
    exact absurd this (by decide)

theorem lay_word {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : DataMem}
    (hkp : Keep D m d) {o n : Nat} (ho : o + n ≤ 208) :
    wordN d (layP m + BitVec.ofNat 64 o) n = wordN m.dmem (layP m + BitVec.ofNat 64 o) n :=
  wordN_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact layByte h hkp (by omega)

/-- `n_lanes` and `mu` in block 7's environment. -/
theorem e7_loads {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hkp : Keep D m d.dmem)
    (ret : BitVec 64) :
    (E7 m d ret).load 1 104 8 = lw m 104 ∧ (E7 m d ret).load 1 96 1 = BitVec.ofNat 64 (mu m) := by
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have hk := hkp
  have lmd : Mapped d.dmem (layP m) 112 := fun i hi => by
    rw [layByte h hkp (by omega)]
    exact lm i (by omega)
  unfold E7
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 1) rfl lmd (by decide)]
    unfold lw
    exact word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact layByte h hk (by omega)
  · rw [load_eqN (r := 1) rfl lmd (by decide), lay_word h hk (o := 96) (n := 1) (by decide)]
    unfold mu
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The frame through a walk -/

omit [AllocModel] in
theorem f_b0 (m : MachineData) (o : Nat) : F m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 8) := by
  have e : F m = B0 m + BitVec.ofNat 64 8 := by
    unfold F B0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 8 o]

/-- Frame words at offsets from `B0 m`. -/
def sh (ws : List (Nat × BitVec 64)) : List (Nat × BitVec 64) := ws.map fun p => (p.1 + 8, p.2)

omit [AllocModel] in
theorem wa_sh {d : DataMem} {m : MachineData} {ws : List (Nat × BitVec 64)} :
    WordsAt d (F m) ws ↔ WordsAt d (B0 m) (sh ws) := by
  constructor
  · intro hw p hp
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hp
    subst e
    have h1 := hw q hq
    rw [f_b0] at h1
    exact h1
  · intro hw p hp
    have h1 := hw (p.1 + 8, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [f_b0]
    exact h1

omit [AllocModel] in
/-- **The frame's words through a walk** whose region 0 is the stack at `B0 m` and whose writes, all in region 0,
miss them. -/
theorem cfW [XHostV] {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st : MachineState} {ws : List (Nat × BitVec 64)} (hcf : CallFrame m (F m) ws d)
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 760))
    (hav : wordsAvoid (sh ws) 0 760 lim = true) (h0 : lim.all (fun q => q.1 == 0) = true) :
    CallFrame m (F m) ws st.data := by
  have c := CallFrame.walk (B := B0 m) (ws := sh ws) ⟨wa_sh.mp hcf.words, hcf.df, hcf.kept⟩ hm hwf hw (r := 0)
    (sz := 760) hr hav fun q hq hne => absurd (beq_iff_eq.mp (List.all_eq_true.mp h0 q hq)) hne
  exact ⟨wa_sh.mpr c.words, c.df, c.kept⟩

/-- Region 0's frame inside the window. -/
theorem b0W {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {a : BitVec 64}
    (ha : InRange (B0 m) 752 a) : InRange (W D m) (wN D) a := by
  have hN := nums h
  have b0n := (reg0 h).2.1
  have r0 := hN.r0
  have big := hN.big
  have hq' := (inRange_iff (b0n.mono (by decide))).mp ha
  rw [hN.b0] at hq'
  refine (inRange_iff (h.wNw.mono (by omega))).mpr ?_
  rw [hN.w]
  have h1 := hq'.1
  have h2 := hq'.2
  omega_only [h1, h2, r0, big]

/-- `__rust_alloc`'s stack, from block 7's frame. -/
theorem rstk {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) : RStk 752 m := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big : stack + 784 + 8 ≤ wN D := by unfold wN; omega
  have hw := hN.w
  have wt : (WR 752 m).toNat = (rspOf m).toNat - (stack + 32 + 752) := by
    unfold WR
    exact toNat_below (by omega_only [r0, big])
  have e : WR 752 m = W D m + BitVec.ofNat 64 (wN D - (stack + 32 + 752)) := by
    apply BitVec.eq_of_toNat_eq
    rw [wt, toNat_add_ofNat _ _ (by rw [hw]; omega_only [r0, top, big]), hw]
    omega_only [r0, big]
  have g := h.wG
  unfold Apart at g
  rw [hw] at g
  refine ⟨by omega_only [r0, big], e ▸ h.wMap.shift (by omega_only [big]), ?_, ?_, h.df⟩
  · unfold NoWrap
    rw [wt]
    omega_only [top, r0, big]
  · unfold Apart
    rw [wt]
    omega_only [g, r0, big]

/-- `__rust_alloc`'s window inside ours. -/
theorem wrW {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {a : BitVec 64}
    (ha : InRange (WR 752 m) (stack + 32) a) : InRange (W D m) (wN D) a := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big : stack + 784 + 8 ≤ wN D := by unfold wN; omega
  have wt : (WR 752 m).toNat = (rspOf m).toNat - (stack + 32 + 752) := by
    unfold WR
    exact toNat_below (by omega_only [r0, big])
  have hq' := (inRange_iff (by rw [wt]; omega_only [r0, top, big])).mp ha
  rw [wt] at hq'
  refine (inRange_iff (h.wNw.mono (by omega))).mpr ?_
  rw [hN.w]
  have h1 := hq'.1
  have h2 := hq'.2
  omega_only [h1, h2, r0, big]

end

end

end X86.Pilot.LayoutBuild
