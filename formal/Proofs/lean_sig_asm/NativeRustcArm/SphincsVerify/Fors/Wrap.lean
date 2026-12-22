module

public import NativeRustcArm.SphincsVerify.Fors.Glue

/-!
# The callees' wrappers over `fS`, and the trees' window

`Run.memsetCallG`, `Run.memcpyCallG`, `Run.updateCallG`, `Run.finalizeCallG`, `Run.keccakFCallG`:
the wrappers of `Step` for blocks run from `fS`. `OutW` is where the trees' blocks and calls do
not write (`Out`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

section
variable [NativeRustcArm.Host]

/-- **`memset(a, 0, n)`** after a block. -/
theorem Run.memsetCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.lit 0))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r2 := x2_lit hm₁ h2 (by omega)
  have r1 : m₁.regs.X1.toUInt8 = 0 := by
    have := regIs_lit hm₁ h1
    unfold Run.RegIs at this
    rw [← getXReg_X1, UInt64.toUInt8, UInt64.toNat, this]
    rfl
  refine ⟨r.memset_pre hpre hK₁.1 r0 r2 (by omega), fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  rw [r1] at hB
  exact h m₁ hm₁ hK₁ hkb m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs'` at `b`. -/
theorem Run.memcpyCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 16960)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs' : List UInt8} (hl : bs'.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs' ∧
        After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs') R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hbs', hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.memcpy_pre hpre hK₁.1 r0 r1 r2 (by omega) hbn hd, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs'] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **`Hasher::update(a, b, n)`** after a block, the pointer `b` given by the registers. -/
theorem Run.updateCallR (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : ∀ m₁, Match (r.env m) S' m₁ → Run.RegIs m₁ .X1 (r.off b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 16960)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs' : List UInt8} (hl : bs'.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs' ∧
        After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ bs')) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := h1 m₁ hm₁
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hH, hbs', hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.update_pre hpre hK₁.1 r0 r1 r2 (by omega) hbn hd hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hA, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hF₂ := r.frame_of_call hpre hK₁.1 hS (by omega) (by native_decide) hout
  have hA' := hA x hH.holds
  rw [← hl, bytesOf_of_bytesAt hbs'] at hA'
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout)
    ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF₂ (by omega)).1, hA'⟩

/-- **`Hasher::update(a, b, n)`** after a block. -/
theorem Run.updateCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 16960)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs' : List UInt8} (hl : bs'.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs' ∧
        After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ bs')) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.updateCallR r hp hpre hc hb hj hx hok hK hk hbs hws h0 (fun _ hm₁ ↦ regIs_ptr hm₁ h1) h2 ha hbn
    hd hl h

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem Run.finalizeCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Finalize.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {o a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 16960) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        After r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.2.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.finalize_pre hpre hK₁.1 r0 r1 (by omega) ha hd hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.finalize_out r0 r1 hQ
  rw [Keccak.finalize_eq hH.holds] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **`keccak_f(a)`** after a block. -/
theorem Run.keccakFCallG (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.KeccakF.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (ha : Scratch a 200) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      After r m₁ a 200 j' (fun m₂ ↦
        BytesAt m₂.dmem (r.off a) (Keccak.keccakF (bytesOf m₁.dmem (r.off a) 200))) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.2.2.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  refine ⟨r.keccakF_pre hpre hK₁.1 r0 (by omega), fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.keccakF_out r0 hQ
  exact h m₁ hm₁ hK₁ hkb m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

end

/-! ## The window -/

/-- The frame's bytes `o .. o + n` outside the trees' window: below the tree's words at `56`, between
them and the scratch, between the levels' scratch and the address's scratch (the index word and
the leaves), and from the roots on. -/
def OutW (o n : Nat) : Prop :=
  o + n ≤ 56 ∨ (72 ≤ o ∧ o + n ≤ 6884) ∨ (13792 ≤ o ∧ o + n ≤ 15256) ∨ 15456 ≤ o

/-- What a stretch of the trees' states keeps: the frame's bytes outside the window. -/
def Out (r : Run) (m m₁ : MachineData) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16960 → OutW o bs.length →
    BytesAt m.dmem (r.off o) bs → BytesAt m₁.dmem (r.off o) bs

/-- The writes of a state are in the window: the tree's words `56 .. 72`, `6884 .. 13792` (the node
address's scratch, hasher A, the levels' scratch, the padded block) or `15256 .. 15456` (the
address, the state's copy). -/
def winOK (S : SState) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && (decide (56 ≤ w.off ∧ w.off + w.n ≤ 72) ||
    decide (6884 ≤ w.off ∧ w.off + w.n ≤ 13792) || decide (15256 ≤ w.off ∧ w.off + w.n ≤ 15456))

theorem Out.refl (r : Run) (m : MachineData) : Out r m m := fun _ _ _ _ h ↦ h

theorem Out.trans {r : Run} {m₁ m₂ m₃ : MachineData} (h₁ : Out r m₁ m₂) (h₂ : Out r m₂ m₃) :
    Out r m₁ m₃ := fun o bs ho hw h ↦ h₂ o bs ho hw (h₁ o bs ho hw h)

theorem Out.of_kb {r : Run} {S : SState} {m m₁ : MachineData} (hkb : KB r S m m₁)
    (hw : winOK S = true) : Out r m m₁ := by
  intro o bs ho hout h
  refine hkb o bs ho ?_ h
  simp only [winOK, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at hw
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  intro w hwm
  obtain ⟨h0, h1⟩ := hw w hwm
  unfold OutW at hout
  rcases h1 with (h1 | h1) | h1 <;> omega

theorem Out.of_kc {r : Run} {m m₁ : MachineData} {a n : Nat} (hkc : KC r m m₁ a n)
    (ha : (56 ≤ a ∧ a + n ≤ 72) ∨ (6884 ≤ a ∧ a + n ≤ 13792) ∨ (15256 ≤ a ∧ a + n ≤ 15456)) :
    Out r m m₁ := by
  intro o bs ho hout h
  refine hkc o bs ho ?_ h
  unfold OutW at hout
  omega

end

end NativeRustcArm.SphincsVerifyProof
