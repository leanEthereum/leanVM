module

public import NativeRustcArm.SphincsVerify.Glue
public meta import NativeRustcArm.SphincsVerify.Step
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2

/-!
# The comparison with `PK.root` and the return

From the last tree's root `s` at `10520`: `b92` copies it to `signed` and compares its first byte
with `PK.root`'s, `b93` to `b109` the others (`Run.cmpByte`), each exiting to `b113` at the first
difference; `b110` returns 1 (`mov w0, #1`, then the epilogue).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

/-- The known registers of the comparison's first blocks. -/
@[expose] public def kA : List (XReg × Sym) := [(.X21, .ptr 0 22544)]
/-- The known registers of the comparison's later blocks. -/
@[expose] public def kB : List (XReg × Sym) := [(.X21, .ptr 0 22544), (.X10, .ptr 0 22544)]

set_option Elab.async false

def k92 : List (XReg × Sym) := [(.X21, .ptr 0 22544), (.X22, .ptr 0 10520)]
sym_block run_b92 := exec b92 (frameS k92)
sym_block run_b110 := exec b110 (frameS kB)
sym_block run_b93 := exec b93 (frameS kA)
sym_block run_b94 := exec b94 (frameS kA)
sym_block run_b95 := exec b95 (frameS kA)
sym_block run_b96 := exec b96 (frameS kA)
sym_block run_b97 := exec b97 (frameS kA)
sym_block run_b98 := exec b98 (frameS kB)
sym_block run_b99 := exec b99 (frameS kB)
sym_block run_b100 := exec b100 (frameS kB)
sym_block run_b101 := exec b101 (frameS kB)
sym_block run_b102 := exec b102 (frameS kB)
sym_block run_b103 := exec b103 (frameS kB)
sym_block run_b104 := exec b104 (frameS kB)
sym_block run_b105 := exec b105 (frameS kB)
sym_block run_b106 := exec b106 (frameS kB)
sym_block run_b107 := exec b107 (frameS kB)
sym_block run_b108 := exec b108 (frameS kB)
sym_block run_b109 := exec b109 (frameS kB)

public section

/-- A byte comparison at 32 bits. -/
theorem cmp_bytes (x y : UInt8) :
    (!BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) == BitVec.setWidth 32 (BitVec.ofNat 64 y.toNat)) =
      decide (x ≠ y) := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have key : (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) ==
      BitVec.setWidth 32 (BitVec.ofNat 64 y.toNat)) = decide (x = y) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      apply UInt8.toNat_inj.mp
      omega
    · rintro rfl
      rfl
  rw [key]
  simp

variable [NativeRustcArm.Host]

/-- **One byte of the comparison**: the block's condition is the difference of byte `i` of `s` at
`25640` and byte `i` of `root` at `74`. -/
theorem Run.cmpByte (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k k' : List (XReg × Sym)} {S' : SState} {l : Label}
    {i : Nat} (hx : exec ds (frameS k) = some (S', .cond (.not (.cmp .eq .W32
      (.load 0 (25640 + i) 1) (.load 0 (74 + i) 1))) l))
    (hok : keepOK S' = true) (hn : Run.noWriteIn S' 25640 18 = true) (hn2 : Run.noWriteIn S' 74 18 = true)
    (hreg : ∀ m m₁, Match (r.env m) S' m₁ → KnownOK r m₁ k')
    (hl : Labels.label l = r.pc Sphincs.SphincsVerify.b113Offset)
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {s root : List UInt8}
    (hs : s.length = 18) (hroot : root.length = 18) (hbs : BytesAt m.dmem (r.off 25640) s)
    (hbr : BytesAt m.dmem (r.off 74) root) (hi : i < 18) {R : MachineState → Prop}
    (hfail : ∀ m₁, Keep r m₁ → s[i]'(by omega) ≠ root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc Sphincs.SphincsVerify.b113Offset⟩)
    (hpass : ∀ m₁, Keep r m₁ → KnownOK r m₁ k' → BytesAt m₁.dmem (r.off 25640) s →
      BytesAt m₁.dmem (r.off 74) root → s[i]'(by omega) = root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine Run.condStep r hp hpre hb hj hne hx hok hK hk fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e1 := r.load_byte (vars := fun _ ↦ 0) (bytesAt_index hbs (by omega : i < s.length))
  have e2 := r.load_byte (vars := fun _ ↦ 0) (bytesAt_index hbr (by omega : i < root.length))
  have hc : (SBool.not (.cmp .eq .W32 (.load 0 (25640 + i) 1) (.load 0 (74 + i) 1))).eval (r.env m) =
      decide (s[i]'(by omega) ≠ root[i]'(by omega)) := by
    sym_simp
    rw [e1, e2]
    exact cmp_bytes _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hc] at h
    have hne' : s[i]'(by omega) ≠ root[i]'(by omega) := by simpa using h
    rw [hl]
    exact hfail m₁ hK₁ hne'
  · rw [hc] at h
    have heq : s[i]'(by omega) = root[i]'(by omega) := by simpa using h
    exact hpass m₁ hK₁ (hreg m m₁ hm₁) (hkb 25640 s (by omega) (by simpa [hs] using hn) hbs)
      (hkb 74 root (by omega) (by simpa [hroot] using hn2) hbr) heq

/-- **The comparison and the return**: from the last tree's root `s` at `10520`, `sphincs_verify`
returns whether it is `PK.root`. -/
theorem Run.tail (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {s : List UInt8} (hs : s.length = 18) {m : MachineData} (hK : Keep r m)
    (hbs : BytesAt m.dmem (r.off 10520) s) (hX21 : Run.RegIs m .X21 (r.off 22544))
    (hX22 : Run.RegIs m .X22 (r.off 10520)) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (s == r.pk.root))
      ⟨m, r.pc Sphincs.SphincsVerify.b92Offset⟩ := by
  have hroot : r.pk.root.length = 18 := by
    simp [Run.pk, PublicKey.fromBytes, r.hpk]
  have hbr : ∀ m', Keep r m' → BytesAt m'.dmem (r.off 74) r.pk.root := by
    intro m' hK'
    have h := bytesAt_slice hK'.2.1.1 18 18 (by rw [r.hpk])
    rw [Run.off_add] at h
    rwa [show (r.pkBytes.drop 18).take 18 = r.pk.root by
      rw [Run.pk, PublicKey.fromBytes]
      exact List.take_of_length_le (by simp [r.hpk])] at h
  have hl113 : Labels.label ".LSphincsVerify_55" = r.pc Sphincs.SphincsVerify.b113Offset :=
    r.label_of_block hp Sphincs.SphincsVerify.b113_in_code rfl
  have hFail : ∀ m₁, Keep r m₁ → ∀ i (hi : i < 18), s[i]'(by omega) ≠ r.pk.root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) (r.Done (s == r.pk.root))
        ⟨m₁, r.pc Sphincs.SphincsVerify.b113Offset⟩ := by
    intro m₁ hK₁ i hi hne
    have hf : (s == r.pk.root) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hne
      subst h
      rfl
    exact Eventually.mono (fail_return r hp hpre m₁ hK₁.1) fun st h ↦ by rwa [hf]
  have hk0 : KnownOK r m k92 := knownOK_ptr hX21 (knownOK_ptr hX22 (knownOK_nil m))
  refine Run.condStep r hp hpre Sphincs.SphincsVerify.b92_in_code Sphincs.SphincsVerify.b92_next
    (List.cons_ne_nil _ _) run_b92 (by decide) hK hk0 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e1 : (r.env m).load 0 74 1 = BitVec.ofNat 64 (r.pk.root[0]'(by omega)).toNat :=
    r.load_byte (bytesAt_index (hbr m hK) (by omega))
  have e0 : BitVec.ofNat 64 (((r.env m).load 0 10520 8).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1)) =
        BitVec.ofNat 64 (s[0]'(by omega)).toNat := by
    have h8 : BytesAt m.dmem (r.off 10520) (s.take 8) := bytesAt_take hbs 8
    have := byteOf_load (env := r.env m) (r := 0) (off := 10520) (n := 8) (t := 0) (by omega) (by omega)
    have h0 := h8 0 (by simp; omega)
    simp only [Nat.add_zero] at this h0
    have h0' : (m.dmem.get? (r.base + BitVec.ofNat 64 10520)) = some (s[0]'(by omega)) := by
      simpa [Run.off] using h0
    have hb0 : ((r.env m).load 0 10520 8).toNat % 256 = (s[0]'(by omega)).toNat := by
      have h1 : byteOf ((r.env m).load 0 10520 8) 0 = s[0]'(by omega) := by
        rw [this]
        show (m.dmem.get? (r.base + BitVec.ofNat 64 10520)).getD 0 = _
        rw [h0']
        rfl
      have := congrArg UInt8.toNat h1
      simpa [Sym.byteOf, UInt8.toNat_ofNat] using this
    rw [show ((r.env m).load 0 10520 8).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1) =
      ((r.env m).load 0 10520 8).toNat % 256 by simp, hb0]
  have hc92 : (SBool.not (.cmp .eq .W32 (.un (.bytes 0 1) .W64 (.load 0 10520 8)) (.load 0 74 1))).eval
      (r.env m) = decide (s[0]'(by omega) ≠ r.pk.root[0]'(by omega)) := by
    sym_simp
    rw [e0, e1]
    exact cmp_bytes _ _
  have hbs1 : BytesAt m₁.dmem (r.off 25640) s := by
    have a1 := r.write_load hm₁ (o := 25640) (a := 10520) (n := 8) (by omega) (by omega)
      (by decide) (bytesAt_take hbs 8) (bs := s.take 8) (by simp; omega)
    have a2 := r.write_load hm₁ (o := 25648) (a := 10528) (n := 8) (by omega) (by omega)
      (by decide) (bs := (s.drop 8).take 8) (by
        have := bytesAt_slice hbs 8 8 (by omega)
        rwa [Run.off_add] at this) (by simp; omega)
    have a3 := r.write_load hm₁ (o := 25656) (a := 10536) (n := 2) (by omega) (by omega)
      (by decide) (bs := s.drop 16) (by
        have := bytesAt_slice hbs 16 2 (by omega)
        rw [Run.off_add] at this
        rwa [List.take_of_length_le (by simp; omega)] at this) (by simp; omega)
    have c1 := bytesAt_cat (r := r) (o := 25640) (n := 8) (p := s.take 8)
      (q := (s.drop 8).take 8) (by simp; omega) a1 a2
    have := bytesAt_cat (r := r) (o := 25640) (n := 16) (p := s.take 8 ++ (s.drop 8).take 8)
      (q := s.drop 16) (by simp; omega) c1 a3
    rwa [show s.take 8 ++ (s.drop 8).take 8 ++ s.drop 16 = s by
      rw [show s.drop 16 = (s.drop 8).drop 8 by simp [List.drop_drop], List.append_assoc,
        List.take_append_drop, List.take_append_drop]] at this
  have hbr1 := hkb 74 r.pk.root (by omega) (by rw [hroot]; decide) (hbr m hK)
  have hK1 := hK₁
  have hk1 : KnownOK r m₁ kA := knownOK_ptr (regIs_ptr hm₁ (by decide)) (knownOK_nil m₁)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hc92] at h
    have hne : s[0]'(by omega) ≠ r.pk.root[0]'(by omega) := by simpa using h
    rw [hl113]
    exact hFail m₁ hK₁ 0 (by omega) hne
  rw [hc92] at h
  have heq0 : s[0]'(by omega) = r.pk.root[0]'(by omega) := by simpa using h
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b93_in_code Sphincs.SphincsVerify.b93_next (List.cons_ne_nil _ _)
    (k' := kA) (i := 1) run_b93 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁)) hl113 hK1 hk1 hs hroot hbs1 hbr1 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (1) (by omega) hne) ?_
  intro m₁ hK2 hk2 hbs2 hbr2 heq1
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b94_in_code Sphincs.SphincsVerify.b94_next (List.cons_ne_nil _ _)
    (k' := kA) (i := 2) run_b94 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁)) hl113 hK2 hk2 hs hroot hbs2 hbr2 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (2) (by omega) hne) ?_
  intro m₁ hK3 hk3 hbs3 hbr3 heq2
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b95_in_code Sphincs.SphincsVerify.b95_next (List.cons_ne_nil _ _)
    (k' := kA) (i := 3) run_b95 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁)) hl113 hK3 hk3 hs hroot hbs3 hbr3 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (3) (by omega) hne) ?_
  intro m₁ hK4 hk4 hbs4 hbr4 heq3
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b96_in_code Sphincs.SphincsVerify.b96_next (List.cons_ne_nil _ _)
    (k' := kA) (i := 4) run_b96 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁)) hl113 hK4 hk4 hs hroot hbs4 hbr4 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (4) (by omega) hne) ?_
  intro m₁ hK5 hk5 hbs5 hbr5 heq4
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b97_in_code Sphincs.SphincsVerify.b97_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 5) run_b97 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK5 hk5 hs hroot hbs5 hbr5 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (5) (by omega) hne) ?_
  intro m₁ hK6 hk6 hbs6 hbr6 heq5
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b98_in_code Sphincs.SphincsVerify.b98_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 6) run_b98 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK6 hk6 hs hroot hbs6 hbr6 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (6) (by omega) hne) ?_
  intro m₁ hK7 hk7 hbs7 hbr7 heq6
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b99_in_code Sphincs.SphincsVerify.b99_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 7) run_b99 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK7 hk7 hs hroot hbs7 hbr7 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (7) (by omega) hne) ?_
  intro m₁ hK8 hk8 hbs8 hbr8 heq7
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b100_in_code Sphincs.SphincsVerify.b100_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 8) run_b100 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK8 hk8 hs hroot hbs8 hbr8 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (8) (by omega) hne) ?_
  intro m₁ hK9 hk9 hbs9 hbr9 heq8
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b101_in_code Sphincs.SphincsVerify.b101_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 9) run_b101 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK9 hk9 hs hroot hbs9 hbr9 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (9) (by omega) hne) ?_
  intro m₁ hK10 hk10 hbs10 hbr10 heq9
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b102_in_code Sphincs.SphincsVerify.b102_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 10) run_b102 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK10 hk10 hs hroot hbs10 hbr10 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (10) (by omega) hne) ?_
  intro m₁ hK11 hk11 hbs11 hbr11 heq10
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b103_in_code Sphincs.SphincsVerify.b103_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 11) run_b103 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK11 hk11 hs hroot hbs11 hbr11 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (11) (by omega) hne) ?_
  intro m₁ hK12 hk12 hbs12 hbr12 heq11
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b104_in_code Sphincs.SphincsVerify.b104_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 12) run_b104 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK12 hk12 hs hroot hbs12 hbr12 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (12) (by omega) hne) ?_
  intro m₁ hK13 hk13 hbs13 hbr13 heq12
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b105_in_code Sphincs.SphincsVerify.b105_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 13) run_b105 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK13 hk13 hs hroot hbs13 hbr13 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (13) (by omega) hne) ?_
  intro m₁ hK14 hk14 hbs14 hbr14 heq13
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b106_in_code Sphincs.SphincsVerify.b106_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 14) run_b106 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK14 hk14 hs hroot hbs14 hbr14 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (14) (by omega) hne) ?_
  intro m₁ hK15 hk15 hbs15 hbr15 heq14
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b107_in_code Sphincs.SphincsVerify.b107_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 15) run_b107 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK15 hk15 hs hroot hbs15 hbr15 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (15) (by omega) hne) ?_
  intro m₁ hK16 hk16 hbs16 hbr16 heq15
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b108_in_code Sphincs.SphincsVerify.b108_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 16) run_b108 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK16 hk16 hs hroot hbs16 hbr16 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (16) (by omega) hne) ?_
  intro m₁ hK17 hk17 hbs17 hbr17 heq16
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b109_in_code Sphincs.SphincsVerify.b109_next (List.cons_ne_nil _ _)
    (k' := kB) (i := 17) run_b109 (by decide) (by decide) (by decide)
    (fun m m₁ hm ↦ knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_ptr (regIs_ptr hm (by decide)) (knownOK_nil m₁))) hl113 hK17 hk17 hs hroot hbs17 hbr17 (by omega) (fun m₁ hK₁ hne ↦ hFail m₁ hK₁ (17) (by omega) hne) ?_
  intro m₁ hK18 hk18 hbs18 hbr18 heq17
  have hall : s = r.pk.root := List.ext_getElem (by omega) fun i h1 h2 ↦ by
    have : i < 18 := by omega
    interval_cases i <;> assumption
  refine Run.jumpStep r hp hpre Sphincs.SphincsVerify.b110_in_code (List.cons_ne_nil _ _) run_b110
    (by decide) hK18 hk18 fun m₂ hm₂ hK₂ ↦ ?_
  rw [r.label_of_block hp Sphincs.SphincsVerify.b114_in_code rfl]
  have hx0 : m₂.regs.X0 = 1 := by
    have := regIs_lit hm₂ (by decide : (_ : SState).reg .X0 = some (.lit 1))
    exact UInt64.toBitVec_inj.mp this
  have hv : (s == r.pk.root) = true := by rw [← hall]; simp
  rw [hv]
  exact done_of_epilogue r hp hpre m₂ hK₂.1 (v := true) (by rw [hx0]; rfl)

end

end NativeRustcArm.SphincsVerifyProof
