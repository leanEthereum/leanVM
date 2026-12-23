module

public import NativeRustcArm.SphincsVerify.Core
public meta import NativeRustcArm.SphincsVerify.Step
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part4

/-!
# The comparison with `PK.root` and the return

From the last tree's root `s` at `7512`: `b80` copies it to `signed` and compares its first byte
with `PK.root`'s, `b81` to `b99` the others (`Run.cmpByte`), each exiting to `b103` at the first
difference; `b100` returns 1 (`mov w0, #1`, then the epilogue `b104`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

/-- The known registers of the comparison's first six blocks: X21 `signed`'s base minus `800`, the
key `15256`. -/
@[expose] public def kCmp0 : List (XReg × Sym) := [(.X21, .ptr 0 15256)]

/-- The known registers of the comparison's other blocks: X10, the same address, which the sixth
block computes. -/
@[expose] public def kCmp1 : List (XReg × Sym) := [(.X10, .ptr 0 15256), (.X21, .ptr 0 15256)]

set_option Elab.async false

sym_block run_b79 := exec b80 (frameS kCmp0)
sym_block run_b80 := exec b81 (frameS kCmp0)
sym_block run_b81 := exec b82 (frameS kCmp0)
sym_block run_b82 := exec b83 (frameS kCmp0)
sym_block run_b83 := exec b84 (frameS kCmp0)
sym_block run_b84 := exec b85 (frameS kCmp0)
sym_block run_b85 := exec b86 (frameS kCmp1)
sym_block run_b86 := exec b87 (frameS kCmp1)
sym_block run_b87 := exec b88 (frameS kCmp1)
sym_block run_b88 := exec b89 (frameS kCmp1)
sym_block run_b89 := exec b90 (frameS kCmp1)
sym_block run_b90 := exec b91 (frameS kCmp1)
sym_block run_b91 := exec b92 (frameS kCmp1)
sym_block run_b92 := exec b93 (frameS kCmp1)
sym_block run_b93 := exec b94 (frameS kCmp1)
sym_block run_b94 := exec b95 (frameS kCmp1)
sym_block run_b95 := exec b96 (frameS kCmp1)
sym_block run_b96 := exec b97 (frameS kCmp1)
sym_block run_b97 := exec b98 (frameS kCmp1)
sym_block run_b98 := exec b99 (frameS kCmp1)
sym_block run_b99 := exec b100 (frameS kCmp1)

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
`16056` and byte `i` of `root` at `92`. -/
theorem Run.cmpByte (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k k' : List (XReg × Sym)} {S' : SState} {l : Label}
    {i : Nat} (hx : exec ds (frameS k) = some (S', .cond (.not (.cmp .eq .W32
      (.load 0 (16056 + i) 1) (.load 0 (92 + i) 1))) l))
    (hok : keepOK S' = true) (hn : Run.noWriteIn S' 16056 20 = true)
    (hn2 : Run.noWriteIn S' 92 20 = true) (hreg : ∀ m m₁, Match (r.env m) S' m₁ → KnownOK r m₁ k')
    (hl : Labels.label l = r.pc Sphincs.SphincsVerify.b103Offset)
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {s root : List UInt8}
    (hs : s.length = 20) (hroot : root.length = 20) (hbs : BytesAt m.dmem (r.off 16056) s)
    (hbr : BytesAt m.dmem (r.off 92) root) (hi : i < 20) {R : MachineState → Prop}
    (hfail : ∀ m₁, Keep r m₁ → s[i]'(by omega) ≠ root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc Sphincs.SphincsVerify.b103Offset⟩)
    (hpass : ∀ m₁, Keep r m₁ → KnownOK r m₁ k' → BytesAt m₁.dmem (r.off 16056) s →
      BytesAt m₁.dmem (r.off 92) root → s[i]'(by omega) = root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine Run.condStep r hp hpre hb hj hne hx hok hK hk fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e1 := r.load_byte (vars := fun _ ↦ 0) (bytesAt_index hbs (by omega : i < s.length))
  have e2 := r.load_byte (vars := fun _ ↦ 0) (bytesAt_index hbr (by omega : i < root.length))
  have hc : (SBool.not (.cmp .eq .W32 (.load 0 (16056 + i) 1) (.load 0 (92 + i) 1))).eval (r.env m) =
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
    exact hpass m₁ hK₁ (hreg m m₁ hm₁) (hkb 16056 s (by omega) (by simpa [hs] using hn) hbs)
      (hkb 92 root (by omega) (by simpa [hroot] using hn2) hbr) heq

/-- **The comparison and the return**: from the last tree's root `s` at `7512`, `sphincs_verify`
returns whether it is `PK.root`. -/
theorem Run.tail (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {s : List UInt8} (hs : s.length = 20) {m : MachineData} (hK : Keep r m)
    (hbs : BytesAt m.dmem (r.off 7512) s) (hX21 : Run.RegIs m .X21 (r.off 15256)) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (s == r.pk.root))
      ⟨m, r.pc Sphincs.SphincsVerify.b80Offset⟩ := by
  have hroot : r.pk.root.length = 20 := by
    simp [Run.pk, PublicKey.fromBytes, r.hpk]
  have hbr : ∀ m', Keep r m' → BytesAt m'.dmem (r.off 92) r.pk.root := by
    intro m' hK'
    have h := bytesAt_slice hK'.2.1.1 20 20 (by rw [r.hpk])
    rw [Run.off_add] at h
    rwa [show (r.pkBytes.drop 20).take 20 = r.pk.root by
      rw [Run.pk, PublicKey.fromBytes]
      exact List.take_of_length_le (by simp [r.hpk])] at h
  have hl99 : Labels.label ".LSphincsVerify_49" = r.pc Sphincs.SphincsVerify.b103Offset :=
    r.label_of_block hp Sphincs.SphincsVerify.b103_in_code rfl
  have hFail : ∀ m₁, Keep r m₁ → ∀ i (hi : i < 20), s[i]'(by omega) ≠ r.pk.root[i]'(by omega) →
      Eventually (step1 NativeRustcArm.Host.exe) (r.Done (s == r.pk.root))
        ⟨m₁, r.pc Sphincs.SphincsVerify.b103Offset⟩ := by
    intro m₁ hK₁ i hi hne
    have hf : (s == r.pk.root) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hne
      subst h
      rfl
    exact Eventually.mono (fail_return r hp hpre m₁ hK₁.1) fun st h ↦ by rwa [hf]
  have hk0 : KnownOK r m kCmp0 := knownOK_ptr hX21 (knownOK_nil m)
  have hreg0 : ∀ m m₁ S', Match (r.env m) S' m₁ → S'.reg .X21 = some (.ptr 0 15256) →
      KnownOK r m₁ kCmp0 := fun m m₁ S' hm h ↦ knownOK_ptr (regIs_ptr hm h) (knownOK_nil m₁)
  have hreg1 : ∀ m m₁ S', Match (r.env m) S' m₁ → S'.reg .X10 = some (.ptr 0 15256) →
      S'.reg .X21 = some (.ptr 0 15256) → KnownOK r m₁ kCmp1 := fun m m₁ S' hm h h' ↦
    knownOK_ptr (regIs_ptr hm h) (knownOK_ptr (regIs_ptr hm h') (knownOK_nil m₁))
  refine Run.condStep r hp hpre Sphincs.SphincsVerify.b80_in_code Sphincs.SphincsVerify.b80_next
    (List.cons_ne_nil _ _) run_b79 (by native_decide) hK hk0 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e1 : (r.env m).load 0 92 1 = BitVec.ofNat 64 (r.pk.root[0]'(by omega)).toNat :=
    r.load_byte (bytesAt_index (hbr m hK) (by omega))
  have e0 : BitVec.ofNat 64 (((r.env m).load 0 7512 8).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1)) =
        BitVec.ofNat 64 (s[0]'(by omega)).toNat := by
    have h8 : BytesAt m.dmem (r.off 7512) (s.take 8) := bytesAt_take hbs 8
    have := byteOf_load (env := r.env m) (r := 0) (off := 7512) (n := 8) (t := 0) (by omega) (by omega)
    have h0 := h8 0 (by simp; omega)
    simp only [Nat.add_zero] at this h0
    have h0' : (m.dmem.get? (r.base + BitVec.ofNat 64 7512)) = some (s[0]'(by omega)) := by
      simpa [Run.off] using h0
    have hb0 : ((r.env m).load 0 7512 8).toNat % 256 = (s[0]'(by omega)).toNat := by
      have h1 : byteOf ((r.env m).load 0 7512 8) 0 = s[0]'(by omega) := by
        rw [this]
        show (m.dmem.get? (r.base + BitVec.ofNat 64 7512)).getD 0 = _
        rw [h0']
        rfl
      have := congrArg UInt8.toNat h1
      simpa [Sym.byteOf, UInt8.toNat_ofNat] using this
    rw [show ((r.env m).load 0 7512 8).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1) =
      ((r.env m).load 0 7512 8).toNat % 256 by simp, hb0]
  have hc79 : (SBool.not (.cmp .eq .W32 (.un (.bytes 0 1) .W64 (.load 0 7512 8)) (.load 0 92 1))).eval
      (r.env m) = decide (s[0]'(by omega) ≠ r.pk.root[0]'(by omega)) := by
    sym_simp
    rw [e0, e1]
    exact cmp_bytes _ _
  have hbs1 : BytesAt m₁.dmem (r.off 16056) s :=
    r.copy20 hm₁ (o := 16056) (a := 7512) (by omega) (by native_decide) (by native_decide) (by native_decide) hs hbs
  have hbr1 := hkb 92 r.pk.root (by omega) (by rw [hroot]; native_decide) (hbr m hK)
  have hk1 : KnownOK r m₁ kCmp0 := hreg0 m m₁ _ hm₁ (by native_decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hc79] at h
    have hne : s[0]'(by omega) ≠ r.pk.root[0]'(by omega) := by simpa using h
    rw [hl99]
    exact hFail m₁ hK₁ 0 (by omega) hne
  rw [hc79] at h
  have heq0 : s[0]'(by omega) = r.pk.root[0]'(by omega) := by simpa using h
  clear hc79 e0 e1 h
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b81_in_code Sphincs.SphincsVerify.b81_next
    (List.cons_ne_nil _ _) (i := 1) run_b80 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg0 m m₁ _ hm (by native_decide)) hl99 hK₁ hk1 hs hroot hbs1 hbr1 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 1 (by omega) hne) ?_
  intro m₁ hK2 hk2 hbs2 hbr2 heq1
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b82_in_code Sphincs.SphincsVerify.b82_next
    (List.cons_ne_nil _ _) (i := 2) run_b81 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg0 m m₁ _ hm (by native_decide)) hl99 hK2 hk2 hs hroot hbs2 hbr2 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 2 (by omega) hne) ?_
  intro m₁ hK3 hk3 hbs3 hbr3 heq2
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b83_in_code Sphincs.SphincsVerify.b83_next
    (List.cons_ne_nil _ _) (i := 3) run_b82 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg0 m m₁ _ hm (by native_decide)) hl99 hK3 hk3 hs hroot hbs3 hbr3 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 3 (by omega) hne) ?_
  intro m₁ hK4 hk4 hbs4 hbr4 heq3
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b84_in_code Sphincs.SphincsVerify.b84_next
    (List.cons_ne_nil _ _) (i := 4) run_b83 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg0 m m₁ _ hm (by native_decide)) hl99 hK4 hk4 hs hroot hbs4 hbr4 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 4 (by omega) hne) ?_
  intro m₁ hK5 hk5 hbs5 hbr5 heq4
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b85_in_code Sphincs.SphincsVerify.b85_next
    (List.cons_ne_nil _ _) (i := 5) run_b84 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK5 hk5 hs hroot hbs5 hbr5 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 5 (by omega) hne) ?_
  intro m₁ hK6 hk6 hbs6 hbr6 heq5
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b86_in_code Sphincs.SphincsVerify.b86_next
    (List.cons_ne_nil _ _) (i := 6) run_b85 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK6 hk6 hs hroot hbs6 hbr6 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 6 (by omega) hne) ?_
  intro m₁ hK7 hk7 hbs7 hbr7 heq6
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b87_in_code Sphincs.SphincsVerify.b87_next
    (List.cons_ne_nil _ _) (i := 7) run_b86 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK7 hk7 hs hroot hbs7 hbr7 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 7 (by omega) hne) ?_
  intro m₁ hK8 hk8 hbs8 hbr8 heq7
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b88_in_code Sphincs.SphincsVerify.b88_next
    (List.cons_ne_nil _ _) (i := 8) run_b87 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK8 hk8 hs hroot hbs8 hbr8 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 8 (by omega) hne) ?_
  intro m₁ hK9 hk9 hbs9 hbr9 heq8
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b89_in_code Sphincs.SphincsVerify.b89_next
    (List.cons_ne_nil _ _) (i := 9) run_b88 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK9 hk9 hs hroot hbs9 hbr9 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 9 (by omega) hne) ?_
  intro m₁ hK10 hk10 hbs10 hbr10 heq9
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b90_in_code Sphincs.SphincsVerify.b90_next
    (List.cons_ne_nil _ _) (i := 10) run_b89 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK10 hk10 hs hroot hbs10 hbr10 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 10 (by omega) hne) ?_
  intro m₁ hK11 hk11 hbs11 hbr11 heq10
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b91_in_code Sphincs.SphincsVerify.b91_next
    (List.cons_ne_nil _ _) (i := 11) run_b90 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK11 hk11 hs hroot hbs11 hbr11 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 11 (by omega) hne) ?_
  intro m₁ hK12 hk12 hbs12 hbr12 heq11
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b92_in_code Sphincs.SphincsVerify.b92_next
    (List.cons_ne_nil _ _) (i := 12) run_b91 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK12 hk12 hs hroot hbs12 hbr12 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 12 (by omega) hne) ?_
  intro m₁ hK13 hk13 hbs13 hbr13 heq12
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b93_in_code Sphincs.SphincsVerify.b93_next
    (List.cons_ne_nil _ _) (i := 13) run_b92 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK13 hk13 hs hroot hbs13 hbr13 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 13 (by omega) hne) ?_
  intro m₁ hK14 hk14 hbs14 hbr14 heq13
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b94_in_code Sphincs.SphincsVerify.b94_next
    (List.cons_ne_nil _ _) (i := 14) run_b93 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK14 hk14 hs hroot hbs14 hbr14 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 14 (by omega) hne) ?_
  intro m₁ hK15 hk15 hbs15 hbr15 heq14
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b95_in_code Sphincs.SphincsVerify.b95_next
    (List.cons_ne_nil _ _) (i := 15) run_b94 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK15 hk15 hs hroot hbs15 hbr15 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 15 (by omega) hne) ?_
  intro m₁ hK16 hk16 hbs16 hbr16 heq15
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b96_in_code Sphincs.SphincsVerify.b96_next
    (List.cons_ne_nil _ _) (i := 16) run_b95 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK16 hk16 hs hroot hbs16 hbr16 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 16 (by omega) hne) ?_
  intro m₁ hK17 hk17 hbs17 hbr17 heq16
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b97_in_code Sphincs.SphincsVerify.b97_next
    (List.cons_ne_nil _ _) (i := 17) run_b96 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK17 hk17 hs hroot hbs17 hbr17 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 17 (by omega) hne) ?_
  intro m₁ hK18 hk18 hbs18 hbr18 heq17
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b98_in_code Sphincs.SphincsVerify.b98_next
    (List.cons_ne_nil _ _) (i := 18) run_b97 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK18 hk18 hs hroot hbs18 hbr18 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 18 (by omega) hne) ?_
  intro m₁ hK19 hk19 hbs19 hbr19 heq18
  refine r.cmpByte hp hpre Sphincs.SphincsVerify.b99_in_code Sphincs.SphincsVerify.b99_next
    (List.cons_ne_nil _ _) (i := 19) run_b98 (by native_decide) (by native_decide) (by native_decide)
    (fun m m₁ hm ↦ hreg1 m m₁ _ hm (by native_decide) (by native_decide)) hl99 hK19 hk19 hs hroot hbs19 hbr19 (by omega)
    (fun m₁ hK' hne ↦ hFail m₁ hK' 19 (by omega) hne) ?_
  intro m₁ hK20 hk20 hbs20 hbr20 heq19
  have hall : s = r.pk.root := List.ext_getElem (by omega) fun i h1 h2 ↦ by
    have : i < 20 := by omega
    interval_cases i <;> assumption
  refine Run.jumpStep r hp hpre Sphincs.SphincsVerify.b100_in_code (List.cons_ne_nil _ _) run_b99
    (by native_decide) hK20 hk20 fun m₂ hm₂ hK₂ ↦ ?_
  rw [r.label_of_block hp Sphincs.SphincsVerify.b104_in_code rfl]
  have hx0 : m₂.regs.X0 = 1 := by
    have := regIs_lit hm₂ (by decide : (_ : SState).reg .X0 = some (.lit 1))
    exact UInt64.toBitVec_inj.mp this
  have hv : (s == r.pk.root) = true := by rw [← hall]; simp
  rw [hv]
  exact done_of_epilogue r hp hpre m₂ hK₂.1 (v := true) (by rw [hx0]; rfl)

end

end NativeRustcArm.SphincsVerifyProof
