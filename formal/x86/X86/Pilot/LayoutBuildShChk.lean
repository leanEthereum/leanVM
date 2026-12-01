module

public import X86.Pilot.LayoutBuildShIface
public import X86.Pilot.LayoutBuildFreeKit
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Sym
public import X86.Pilot.LayoutBuildColDefs
public import X86.Pilot.LayoutBuildHWalks

/-!
# `cpu::layout::build`: the memory columns' checks and chunk views (`ShChkOk`)

From `At562`, `wH0` (the checks; the column indices below `ncol = 158`, `Wp` nonnull and the windows' lengths `cells`
refute its five panics), the three `DIV`s by 4096 between `wH0`, `wH1`, `wH2`, `wH3`, to the `callq` at 707 (`At707`).
Every write is the frame's: `BodyF.keep`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildHWalks X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-! ## Values -/

theorem eval_leaves [Labels] (E : Env) (v : BitVec 64) :
    ∀ n s, (∀ x ∈ iteLeaves n s, x.eval E = v) → s.eval E = v
  | 0, s, h => h s (by simp [iteLeaves])
  | n + 1, s, h => by
    cases s with
    | ite c a b =>
      simp only [iteLeaves, List.mem_append] at h
      simp only [Sym.eval]
      split
      · exact eval_leaves E v n a fun x hx => h x (.inl hx)
      · exact eval_leaves E v n b fun x hx => h x (.inr hx)
    | _ => exact h _ (by simp [iteLeaves])

theorem ceil_eval [Labels] {E : Env} {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (ceilS a).eval E = BitVec.ofNat 64 (nChunks x) := by
  have hr : x % 4096 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have u1 : BitVec.ofNat 64 x / BitVec.ofNat 64 4096 = BitVec.ofNat 64 (x / 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
  have u2 : BitVec.ofNat 64 x % BitVec.ofNat 64 4096 = BitVec.ofNat 64 (x % 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hr]
  have hc : (BitVec.ofNat 64 (x % 4096)).ult (BitVec.ofNat 64 1) = decide (x % 4096 = 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
    by_cases h0 : x % 4096 = 0 <;> simp [h0] <;> omega
  simp only [ceilS, Sym.eval, SBool.eval, ha, BinOp.apply, low_W64, ext_W64, CmpOp.apply, u1, u2, hc]
  apply BitVec.eq_of_toNat_eq
  unfold nChunks chunk
  by_cases h0 : x % 4096 = 0
  · simp only [h0, decide_true, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits,
      Nat.reducePow]
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Width.bits, Nat.reducePow]
    omega

theorem nChunks_lt (x : Nat) (hx : x < 2 ^ 64) : nChunks x < 2 ^ 64 := by
  unfold nChunks chunk
  omega

section
variable [AllocModel] [XHostV]

/-- **`BodyF` through a step** whose writes `X` it survives, the frame's caller words, the registry at its buffers
and `Keep` given. -/
theorem BodyF.keep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d d' : MachineData} (hb : BodyF D V m B d) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : BodyX m d.dmem X)
    (hl : ∀ b ∈ B.listF m, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1) (kp : Keep D m d'.dmem) :
    BodyF D V m B d' := by
  have nc := h.ck.nc
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b hb') hkd, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => iO.word hf hX hi, kp, hb.pc⟩
  · rw [gO.word hf hX (i := i) (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wO.word hf hX (i := 2 * c) (by omega)
    have e8 := wO.word hf hX (i := 2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

/-- The checks' environment: the stack, the windows' first three entries. -/
abbrev EH (m : MachineData) (B : Bufs) (d : MachineData) : Env :=
  Env.ofMachine d [(B0 m, 760), (B.Wp, 48)] (fun _ => 0) 0

/-- **What the checks' environment gives**: well formed, the frame's words, the windows' pointers and lengths. -/
theorem eh_facts {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {st : MachineState}
    (h : Pre D TP m) (hA : At562 D V k m B st) :
    (EH m B st.data).WF ∧ (∀ o w, (o, w) ∈ fws m B → o ≤ 744 → (EH m B st.data).load 0 (o + 8) 8 = w) ∧
      (∀ c < 3, (EH m B st.data).load 1 (16 * c) 8 = word st.data.dmem (B.Wp + BitVec.ofNat 64 (16 * c))) ∧
      (∀ c < 3, (EH m B st.data).load 1 (16 * c + 8) 8 = BitVec.ofNat 64 (cells m)) ∧ B.Wp ≠ 0 := by
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  have nc := h.ck.nc
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have n16 : 16 * ncol m ≠ 0 := by rw [nc]; decide
  obtain ⟨wnz, -, wm, wnw, -, wf⟩ := wO.2 n16
  have wAp : Apart B.Wp (16 * ncol m) (B0 m) 760 := fApart wf wnw b0m (by omega) (by decide)
  have w48 : 48 ≤ 16 * ncol m := by rw [nc]; decide
  refine ⟨Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, ⟨wm.mono w48, wnw.mono w48⟩, trivial⟩
    (show List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) [(B0 m, 760), (B.Wp, 48)] by
      simp [(wAp.mono w48 (Nat.le_refl _)).symm]), fun o w hw ho => ?_, fun c hc => ?_, fun c hc => ?_, wnz⟩
  · rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.fw (o, w) hw
  · exact load_eq (r := 1) rfl (wm.mono w48) (by omega)
  · rw [load_eq (r := 1) rfl (wm.mono w48) (by omega),
      (hb.wins c (by rw [nc]; exact Nat.lt_trans hc (by decide))).1, h.ck.mem c hc]

omit [AllocModel] [XHostV] in
theorem cells_lt (m : MachineData) : cells m < 2 ^ 64 := by unfold cells; exact BitVec.isLt _

end

end

end X86.Pilot.LayoutBuild
