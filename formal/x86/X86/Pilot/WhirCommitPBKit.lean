module

public import X86.Pilot.WhirCommitPBDefs

/-!
# `stable_pcs::whir::commit_words`: a callee's writes below the frame

`LoW SX m d`: the bytes a callee called at `G - 8` may write and that keep the frame: not data memory at the call
(`d`), the registry, the window below `G`. They miss the frame's words (`lo_fw`, hence the caller's and the stored
arguments), the blocks the call allocated (`lo_blk`), and lie in `Xf` (`lo_xf`). `loKeep`: `Fx`, the frame words
and `NFix` through such a callee.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- What a callee called at `G - 8` may write, as seen from the call's data memory `d`. -/
def LoW (SX : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  d.get? q = none ∨ InRange base size q ∨ ((W SX m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)

/-- A frame word's bytes are not `LoW`. -/
theorem lo_fw {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} (hk : Kept m.dmem d)
    {o : Nat} (ho : o + 8 ≤ 1152) : ∀ j < 8, ¬LoW SX m d (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hx
  have g := geo hpre h16
  obtain ⟨hBm, hBn⟩ := frame_ok hpre h16 hk
  have e := frame_word_nat hBn ho hj
  rcases hx with hx | hx | hx
  · have := hBm (o + j + 16) (by omega)
    rw [show B0 m + BitVec.ofNat 64 (o + j + 16) = G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j by
      rw [G_off, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega, hx] at this
    exact absurd this (by decide)
  · rw [inRange_iff g.b0, e] at hx
    omega_only [hx, g.wG, g.hB, g.hW, g.sp, g.w0, h16, ho, hj]
  · rw [e] at hx
    omega_only [hx, g.hB, g.hG, ho, hj]

/-- A `LoW` byte lies in `Xf`. -/
theorem lo_xf {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} (hk : Kept m.dmem d)
    {q : BitVec 64} (h : LoW SX m d q) : Xf SX m q := by
  have g := geo hpre h16
  rcases h with h | h | h
  · refine .inr (.inr ?_)
    cases hq : m.dmem.get? q with
    | none => rfl
    | some x =>
      have := hk q (by rw [hq]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  · exact .inr (.inl h)
  · exact .inl ((inW hpre (by omega)).mpr (by omega_only [h, g.hG, g.hW, g.sp]))

/-- A block allocated in this call's run, data memory at `d`, has no `LoW` byte. -/
theorem lo_blk {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} {p : BitVec 64}
    {n : Nat} (hb : Blk m.dmem d p n) (hn : 0 < n) : ∀ i < n, ¬LoW SX m d (p + BitVec.ofNat 64 i) := by
  intro i hi hx
  have g := geo hpre h16
  have ho := blk_out hpre hb hn
  have hnw := hb.nw
  have hrg := hb.rg
  unfold NoWrap at hnw
  unfold Apart at hrg
  have e : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx
  · have := hb.map i hi
    rw [hx] at this
    exact absurd this (by decide)
  · rw [inRange_iff g.b0, e] at hx
    omega
  · rw [e] at hx
    omega_only [hx, ho, hi, g.hG, g.hW, g.sp]

/-- **Through a callee writing `LoW` bytes**: `Fx`, the frame's words, `NFix` (with the registry kept). -/
theorem loKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : MachineData}
    (hI : Fx SX m d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → LoW SX m d.dmem q)
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) (hrg : RegInv d.dmem → RegInv d'.dmem) :
    Fx SX m d' ∧ ∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o := by
  have hk := hI.cf.kept
  refine ⟨hI.call hcf hf (fun q h => lo_xf hpre h16 hk (hX q h)) (fun p hp j hj hx => ?_) hlv hrg,
    fun o ho => fw_keep hf fun j hj hx => lo_fw hpre h16 hk ho j hj (hX _ hx)⟩
  have ho : p.1 + 8 ≤ 1152 := by
    simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  exact lo_fw hpre h16 hk ho j hj (hX _ hx)

/-- The caller's words miss `LoW` bytes. -/
theorem lo_ws {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} (hk : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hX : ∀ q, X q → LoW SX m d q) :
    ∀ p ∈ ws m, ∀ j < 8, ¬X (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  have ho : p.1 + 8 ≤ 1152 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact lo_fw hpre h16 hk ho j hj (hX _ hx)

/-- **`NFix` through a callee writing `LoW` bytes**, the registry kept. -/
theorem NFix.lo {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem} (hn : NFix m d)
    (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, live d' q = live d q) (hX : ∀ q, X q → LoW SX m d q) : NFix m d' :=
  hn.keep hf hk hlv (fun o ho j hj hx => lo_fw hpre h16 hk0 (by unfold nfO at ho; omega) j hj (hX _ hx))
    fun i hi hx => lo_blk hpre h16 hn.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi (hX _ hx)

end

end

end X86.Pilot.WhirCommit
