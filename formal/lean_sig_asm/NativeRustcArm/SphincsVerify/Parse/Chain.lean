module

public import NativeRustcArm.SphincsVerify.Parse.Slot

/-!
# The 72-turn loops copying a layer's chain values

`chainLoop`: a copy loop whose turn `i` moves the 18 bytes at `sb + 18 i` of the raw signature to
`92 + 18 i`, X8 counting `18 i`, X9 the source, `dr` the destination. The three loops of the
parse (`b9`, `b17`, `b25`) are instances: the loop's invariant carries a predicate `K` on memory
and `Q` on registers the turns keep.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

public section

/-- A slot turn's symbolic state: the frame slot, the raw slice, the pointers' sums. -/
@[expose] def slotS (dr : XReg) : SState :=
  init [(18, false), (18, false)] .sp [] [] []
    [(.bin .add .W64 (.reg .X9) (.reg .X8), 1, 0), (.bin .add .W64 (.reg dr) (.reg .X8), 0, 0)]

variable (r : Run)

/-- **A slot turn's state matches** when X8 is the turn's offset and X9 and `dr` its pointers. -/
theorem match_slot [Labels] (dr : XReg) {m : MachineData} {sb i : Nat}
    (h8 : Run.RegIs m .X8 (BitVec.ofNat 64 (18 * i)))
    (h9 : Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 sb))
    (hd : Run.RegIs m dr (r.off 92)) :
    Match (envS r m (92 + 18 * i) (sb + 18 * i)) (slotS dr) m := by
  refine match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), ⟨rfl, fun h ↦ absurd h (by decide),
    trivial⟩⟩ rfl trivial trivial trivial ?_
  refine ⟨?_, ?_, trivial⟩
  · show Sym.eval _ (.bin .add .W64 (.reg .X9) (.reg .X8)) = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    show (m.regs.getXReg .X9).toBitVec + (m.regs.getXReg .X8).toBitVec = _
    rw [h9, h8]
    show _ = r.sigPtr + BitVec.ofNat 64 (sb + 18 * i) + BitVec.ofInt 64 0
    rw [BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add]
  · show Sym.eval _ (.bin .add .W64 (.reg dr) (.reg .X8)) = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    show (m.regs.getXReg dr).toBitVec + (m.regs.getXReg .X8).toBitVec = _
    rw [hd, h8]
    show _ = r.off (92 + 18 * i) + BitVec.ofInt 64 0
    rw [BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [Run.off_add]

theorem step_eq (i : Nat) (hi : i < 72) :
    (BitVec.ofNat 64 (18 * i) + 18#64 == 1296#64) = decide (i = 71) := by
  have hbig : (1296 : Nat) < 2 ^ 64 := by norm_num
  have e : BitVec.ofNat 64 (18 * i) + 18#64 = BitVec.ofNat 64 (18 * (i + 1)) := by
    rw [show 18#64 = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]
    rw [show 18 * i + 18 = 18 * (i + 1) by omega]
  rw [e, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    have h1 : 18 * (i + 1) < 2 ^ 64 := lt_of_le_of_lt (by omega : 18 * (i + 1) ≤ 1296) hbig
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hbig] at this
    omega
  · rintro rfl
    rfl

variable [NativeRustcArm.Host]

/-- **A 72-turn copy loop**: turn `i` copies the slice at `sb + 18 i` to `92 + 18 i`. -/
theorem chainLoop (hp : Placed code r.k) (hpre : r.Pre) {K : DataMem → Prop}
    {Q : MachineData → Prop} {ks : List XReg}
    (hK : ∀ (m m₁ : MachineData) (a n : Nat), 92 ≤ a → a + n ≤ 1388 →
      SameOutside m.dmem m₁.dmem (InRange (r.off a) n) → K m.dmem → K m₁.dmem)
    (hQ : ∀ m m₁ : MachineData, (∀ y ∈ ks, m₁.regs.getXReg y = m.regs.getXReg y) → Q m → Q m₁)
    {dr : XReg} (hdr : dr ∈ ks) (h9 : XReg.X9 ∈ ks) {sb : Nat} (hsb : sb + 1296 ≤ 9930)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {S' : SState} {l : Label}
    (hx : exec ds (slotS dr) = some (S', .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.reg .X8) (.lit 18)) (.lit 1296))) l))
    (hsp : S'.sp = .sp) (hx29 : S'.reg .X29 = some (.reg .X29))
    (hcopy : copies S'.mem 0 0 1 0 18 = true)
    (hmem : S'.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 18)) = true)
    (hX8 : S'.reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 18)))
    (hkeep : ∀ y ∈ ks, S'.reg y = some (.reg y))
    (hl : Labels.label l = r.pc j) :
    ∀ {i : Nat} {m : MachineData}, i < 72 → r.Frame m → K m.dmem → Q m →
      Run.RegIs m .X8 (BitVec.ofNat 64 (18 * i)) → Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 sb) →
      Run.RegIs m dr (r.off 92) → BytesAt m.dmem (r.off 92) (slice r.sigBytes sb (18 * i)) →
      Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc j' ∧ r.Frame st.data ∧
        K st.data.dmem ∧ Q st.data ∧ Run.RegIs st.data .X8 (BitVec.ofNat 64 1296) ∧
        Run.RegIs st.data .X9 (r.sigPtr + BitVec.ofNat 64 sb) ∧ Run.RegIs st.data dr (r.off 92) ∧
        BytesAt st.data.dmem (r.off 92) (slice r.sigBytes sb 1296)) ⟨m, r.pc j⟩ := by
  intro i m hi hF hKm hQm h8 h9' hd hbytes
  refine count_loop (tr := step1 NativeRustcArm.Host.exe)
    (P := fun i s ↦ s.pc = r.pc j ∧ r.Frame s.data ∧ K s.data.dmem ∧ Q s.data ∧
      Run.RegIs s.data .X8 (BitVec.ofNat 64 (18 * i)) ∧
      Run.RegIs s.data .X9 (r.sigPtr + BitVec.ofNat 64 sb) ∧ Run.RegIs s.data dr (r.off 92) ∧
      BytesAt s.data.dmem (r.off 92) (slice r.sigBytes sb (18 * i))) 72 (fun i s hi hP ↦ ?_)
    (j := i) (s := ⟨m, r.pc j⟩) hi ⟨rfl, hF, hKm, hQm, h8, h9', hd, hbytes⟩
  obtain ⟨m, pc⟩ := s
  obtain ⟨hpc, hF, hKm, hQm, h8, h9', hd, hbytes⟩ := hP
  simp only at hpc
  subst hpc
  have hm := match_slot r dr h8 h9' hd
  refine slotTurn r hp hpre hb hj hne hx hF (d := 92 + 18 * i) (s := sb + 18 * i) (by omega)
    (by omega) hm hsp hx29 hcopy hmem ?_
  intro m₁ hm₁ hF₁ hbyt hout
  have hK₁ := hK m m₁ (92 + 18 * i) 18 (by omega) (by omega) hout hKm
  have hsame : ∀ y ∈ ks, m₁.regs.getXReg y = m.regs.getXReg y := fun y hy ↦
    UInt64.toBitVec_inj.mp (hm₁.regs y _ (hkeep y hy))
  have hQ₁ := hQ m m₁ hsame hQm
  have h8₁ : Run.RegIs m₁ .X8 (BitVec.ofNat 64 (18 * (i + 1))) := by
    have e := hm₁.regs .X8 _ hX8
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
    unfold Run.RegIs
    rw [e]
    show (m.regs.getXReg .X8).toBitVec + 18#64 = _
    rw [h8, show 18#64 = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]
    rw [show 18 * i + 18 = 18 * (i + 1) by omega]
  have h9₁ : Run.RegIs m₁ .X9 (r.sigPtr + BitVec.ofNat 64 sb) := by
    unfold Run.RegIs; rw [hsame .X9 h9]; exact h9'
  have hd₁ : Run.RegIs m₁ dr (r.off 92) := by
    unfold Run.RegIs; rw [hsame dr hdr]; exact hd
  have hb₁ : BytesAt m₁.dmem (r.off (92 + 18 * i)) (slice r.sigBytes (sb + 18 * i) 18) := hbyt
  have hkept : BytesAt m₁.dmem (r.off 92) (slice r.sigBytes sb (18 * i)) :=
    keep r hpre hbytes hout (L := 18 * i) (by simp [slice, r.hsig]; omega) (by omega)
      (by omega) (by omega)
  have hbytes₁ : BytesAt m₁.dmem (r.off 92) (slice r.sigBytes sb (18 * (i + 1))) := by
    have hcat := bytesAt_cat (r := r) (o := 92) (n := 18 * i) (by simp [slice, r.hsig]; omega)
      hkept hb₁
    rwa [← slice_add, show 18 * i + 18 = 18 * (i + 1) by omega] at hcat
  have hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.lit 18)) (.lit 1296))).eval
      (envS r m (92 + 18 * i) (sb + 18 * i)) = !decide (i = 71) := by
    sym_simp
    show (!((m.regs.getXReg .X8).toBitVec + 18#64 == BitVec.ofNat 64 1296)) = _
    rw [h8, show (BitVec.ofNat 64 1296) = 1296#64 from rfl, step_eq i hi]
  refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · rw [hc] at htrue
    have hne71 : i ≠ 71 := by simpa using htrue
    rw [hl]
    exact .done _ (Or.inr ⟨by omega, rfl, hF₁, hK₁, hQ₁, h8₁, h9₁, hd₁, hbytes₁⟩)
  · rw [hc] at hfalse
    have h71 : i = 71 := by simpa using hfalse
    subst h71
    exact .done _ (Or.inl ⟨rfl, hF₁, hK₁, hQ₁, h8₁, h9₁, hd₁, hbytes₁⟩)

end

end NativeRustcArm.SphincsVerifyProof.Parse
