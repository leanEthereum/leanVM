module

public import X86.Pilot.WhirCommitDefs
public import X86.Cfg.Tac2
public import X86.Pilot.MallocKit

/-!
# `stable_pcs::whir::commit_words`: the precondition as numbers, the frame

`Geo`: the precondition's places as numbers. `B0 m`: the walks' region 0, 1168 bytes from 16 below `G` to the stack
arguments' end, inside the window. `fx_walk`: `Fx` through a walk writing only region 0 below the caller's words.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The walks' region 0. -/
def B0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1144

theorem G_B0 (m : MachineData) : G m = B0 m + BitVec.ofNat 64 16 := by
  unfold G B0
  bv_omega

theorem G_off (m : MachineData) (o : Nat) : G m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 16) := by
  rw [G_B0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

section
variable [XHostV] [AllocModel]

/-- What the precondition gives as numbers. -/
structure Geo (SX : Nat) (m : MachineData) : Prop where
  sp : SX + 1128 ≤ (rspOf m).toNat
  hG : (G m).toNat = (rspOf m).toNat - 1128
  hB : (B0 m).toNat = (rspOf m).toNat - 1144
  hW : (W SX m).toNat = (rspOf m).toNat - (1128 + SX)
  w0 : (W SX m).toNat + (SX + 1152) ≤ 2 ^ 64
  wG : (W SX m).toNat + (SX + 1152) ≤ base.toNat ∨ base.toNat + size ≤ (W SX m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  o0 : (outOf m).toNat + 64 ≤ 2 ^ 64
  oW : (outOf m).toNat + 64 ≤ (W SX m).toNat ∨ (W SX m).toNat + (SX + 1152) ≤ (outOf m).toNat
  oG : (outOf m).toNat + 64 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat
  m0 : (msgP m).toNat + 8 * mlOf m ≤ 2 ^ 64
  mW : (msgP m).toNat + 8 * mlOf m ≤ (W SX m).toNat ∨ (W SX m).toNat + (SX + 1152) ≤ (msgP m).toNat
  mG : (msgP m).toNat + 8 * mlOf m ≤ base.toNat ∨ base.toNat + size ≤ (msgP m).toNat
  mO : (msgP m).toNat + 8 * mlOf m ≤ (outOf m).toNat ∨ (outOf m).toNat + 64 ≤ (msgP m).toNat

theorem geo {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) : Geo SX m := by
  have sp := hpre.sp
  have w0 := hpre.wNw
  have wG := hpre.wG
  have o0 := hpre.oNw
  have oW := hpre.oW
  have oG := hpre.oG
  have m0 := hpre.mNw
  have mW := hpre.mW
  have mG := hpre.mG
  have mO := hpre.mO
  unfold NoWrap at w0 o0 m0
  unfold Apart at wG oW oG mW mG mO
  have hG : (G m).toNat = (rspOf m).toNat - 1128 := toNat_below (by omega_only [sp])
  have hB : (B0 m).toNat = (rspOf m).toNat - 1144 := toNat_below (by omega_only [sp, h16])
  have hW : (W SX m).toNat = (rspOf m).toNat - (1128 + SX) := toNat_below (by omega_only [sp])
  exact ⟨sp, hG, hB, hW, w0, wG, base_nw, o0, oW, oG, m0, mW, mG, mO⟩

/-- Region 0 within the window. -/
theorem frame_ok {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem}
    (hk : Kept m.dmem d) : Mapped d (B0 m) 1168 ∧ NoWrap (B0 m) 1168 := by
  have g := geo hpre h16
  exact part_ok hpre.wMap hpre.wNw hk (by omega_only [g.hB, g.hW, g.sp, h16]) (by omega_only [g.hB, g.hW, g.sp, h16])

/-- A byte of the window, as numbers. -/
theorem inW {SX : Nat} {m : MachineData} (hpre : Pre SX m) {q : BitVec 64} {n : Nat} (hn : n ≤ SX + 1152) :
    InRange (W SX m) n q ↔ (W SX m).toNat ≤ q.toNat ∧ q.toNat < (W SX m).toNat + n := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact inRange_iff (by omega)

/-- A byte of region 0 below the caller's words lies in `Xf`. -/
theorem xf_of_fr {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {q : BitVec 64}
    (h1 : (B0 m).toNat ≤ q.toNat) (h2 : q.toNat < (B0 m).toNat + 1144) : Xf SX m q := by
  have g := geo hpre h16
  exact .inl ((inW hpre (by omega)).mpr (by omega_only [h1, h2, g.hB, g.hW, g.sp, h16]))

/-- **`Fx` through a walk** writing only region 0 (at `B0 m`) below the caller's words and off the entry's stored
words. -/
theorem Fx.walk [Labels] {SX : Nat} {m d : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) (hI : Fx SX m d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168))
    (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true)
    (hae : wordsAvoid ((etbl m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true)
    (hs : lim.all (fun p => decide (p.2.2 ≤ 1144)) = true) :
    Fx SX m st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hk := hm.kept hwf
  have g := geo hpre h16
  have hshift : ∀ (ws' : List (Nat × BitVec 64)), WordsAt d.dmem (G m) ws' →
      wordsAvoid (ws'.map fun p => (p.1 + 16, p.2)) 0 1168 lim = true → WordsAt st.data.dmem (G m) ws' := by
    intro ws' hw hav'
    have hw' : WordsAt d.dmem (B0 m) (ws'.map fun p => (p.1 + 16, p.2)) := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [← hw q hq, G_off]
    have := (CallFrame.walk1 (B := B0 m) (ws := ws'.map fun p => (p.1 + 16, p.2)) (m0 := d)
      ⟨hw', rfl, Kept.refl _⟩ hm hwf hww hr hav' hl).words
    intro q hq
    have h2 := this (q.1 + 16, q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [G_off]
    exact h2
  have hxf : ∀ q, (∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) → Xf SX m q :=
    fun q ⟨p, hp, h1, h2⟩ => by
      have := List.all_eq_true.mp hs p hp
      simp only [decide_eq_true_eq] at this
      exact xf_of_fr hpre h16 (by omega) (by omega)
  have hsame : ∀ q, live st.data.dmem q = live d.dmem q := MallocKit.live_eq hf fun j hj h => by
    show False
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [g.b0, hj])
    obtain ⟨p, hp, h1, h2⟩ := h
    have := List.all_eq_true.mp hs p hp
    simp only [decide_eq_true_eq] at this
    rw [e] at h1 h2
    omega_only [h1, h2, this, g.hB, g.hW, g.sp, g.w0, g.wG, hj, h16]
  exact ⟨⟨⟨hshift _ hI.cf.words hav, hm.df.trans hI.cf.df, hI.cf.kept.trans hk⟩, hshift _ hI.ew hae,
    (hI.fr.trans hf).mono fun q h => h.elim id (hxf q), fun q hq => (hsame q).trans (hI.lv q hq),
    rg_same hI.rg hsame hk⟩, hf⟩

omit [XHostV] [AllocModel] in
/-- A frame word's bytes as numbers. -/
theorem frame_word_nat {m : MachineData} (hBn : NoWrap (B0 m) 1168) {o j : Nat} (ho : o + 8 ≤ 1152) (hj : j < 8) :
    (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B0 m).toNat + 16 + o + j := by
  rw [G_off, ← add_ofNat_add, frame_nat hBn (by omega)]
  omega

/-- Where a callee writes, as numbers: in the window, below the stored arguments past `G + 8` or between them and
the caller's words. -/
def CalleeW (SX : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  (W SX m).toNat ≤ q.toNat ∧ (q.toNat < (B0 m).toNat + 24 ∨ ((B0 m).toNat + 304 ≤ q.toNat ∧
    q.toNat < (B0 m).toNat + 1096))

omit [XHostV] [AllocModel] in
/-- **The caller's words miss a callee's writes.** -/
theorem ws_notX {SX : Nat} {m : MachineData} (hBn : NoWrap (B0 m) 1168) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → CalleeW SX m q) : ∀ p ∈ ws m, ∀ j < 8, ¬X (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  have h := (hX _ hx).2
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [frame_word_nat hBn (by dsimp only; omega) hj] at h; dsimp only at h; omega_only [h, hj])

/-- **`Fx` through a callee** writing only `CalleeW` bytes. -/
theorem Fx.callW {SX : Nat} {m d d' : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) (hI : Fx SX m d)
    (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → CalleeW SX m q) : Fx SX m d' := by
  have g := geo hpre h16
  obtain ⟨-, hBn⟩ := frame_ok hpre h16 (Kept.refl _)
  have hin : ∀ q, X q → (W SX m).toNat ≤ q.toNat ∧ q.toNat < (W SX m).toNat + (SX + 1136) := fun q h => by
    have := hX q h
    unfold CalleeW at this
    omega_only [this, g.hB, g.hW, g.sp, h16]
  have hsame : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    have := hin _ hx
    rw [e] at this
    omega_only [this, hi, g.w0, g.wG]
  have hkd : Kept d.dmem d'.dmem := kept_of_so hf fun q hx => by
    have h1 := hin q hx
    exact hcf.kept _ (Reg0Alloc.mapped_at hpre.wMap ((inW hpre (Nat.le_refl _)).mpr
      ⟨h1.1, by omega_only [h1]⟩))
  refine ⟨hcf, hI.ew.keep hf fun p hp j hj hx => ?_, (hI.fr.trans hf).mono fun q h => h.elim id fun h =>
    .inl ((inW hpre (by omega)).mpr (hin q h)), fun q hq => (hsame q).trans (hI.lv q hq), rg_same hI.rg hsame hkd⟩
  have h := (hX _ hx).2
  simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    (rw [frame_word_nat hBn (by dsimp only; omega) hj] at h; dsimp only at h; omega_only [h, hj])

end

end

/-- `wc_open hp w hwf hpc hm [stops] as st hm hc hpc`: `walk_open` without its refutation pass (whose failed
`leaf_only` attempts log errors on these walks' wrapping conditions); every leaf stays a goal. -/
syntax "wc_open " term:max term:max term:max term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]"
  " as " ident ident ident ident : tactic

macro_rules
  | `(tactic| wc_open $hp $w $hwf $hpc $hm [$ss,*] as $st $hm' $hc $hpc') => `(tactic| (
      refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and, $ss,*]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
        simp -failIfUnchanged only [$ss,*] at $hpc':ident))

end X86.Pilot.WhirCommit
