module

public import NativeRustcArm.SphincsVerify.Digest.Keep

/-!
# Blocks and calls of the digest

`Run.frameCallX` is a block ending in a call, run in an environment whose region 0 is the frame
(`EnvF`), `Run.frameFallX` a block falling through; `Run.frameCallD` and `Run.frameFallD` the
blocks of the frame alone (`frameS`). One wrapper per callee, as in `Run.memsetCall`, with what
the digest keeps (`KeepD`): `Run.memsetCallD`, `Run.memcpyCallD`, `Run.updateCallD`,
`Run.finalizeCallD`; `Run.memcpyCallX` a `memcpy` after a block of such an environment.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- The frame's symbolic state for a state of the digest. -/
theorem frame_matchD {r : Run} [Labels] (hpre : r.Pre) {m : MachineData} (hK : KeepD r m)
    {k : List (XReg × Sym)} (hk : KnownOK r m k) : Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.1 (known := (.X29, .ptr 0 25680) :: k)
    (known_cons (o := 25680) hK.1.2.1 hk) trivial trivial trivial

/-- What follows a call returning in `m₂`: what the digest keeps, the callee-saved registers, the
frame's bytes apart from `a .. a + n`. -/
abbrev AfterD (r : Run) (m₁ : MachineData) (a n : Nat) (j' : Nat) (Res : MachineData → Prop)
    (R : MachineState → Prop) [NativeRustcArm.Host] : Prop :=
  ∀ m₂, KeepD r m₂ → Saved m₁ m₂ → KC r m₁ m₂ a n → Res m₂ →
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩

variable [NativeRustcArm.Host]

/-- **A block of an environment with the frame as region 0, then its callee.** -/
theorem Run.frameCallX (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {env : Env} {S₀ S' : SState} {l : Label}
    (hx : exec ds S₀ = some (S', .call l)) (hok : keepOKD S' = true) {m : MachineData}
    (hK : KeepD r m) (hm : Match env S₀ m) (hwf : env.WF) (hE : EnvF r m env)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → KeepD r m₁ → KB r S' m m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.callStep r hp hb hj hwf hx hm hspec fun m₁ hm₁ ↦
    h m₁ hm₁ (KeepD.of_blockX hpre hK hm₁ hwf hE hok) (kb_of_blockX hpre hm₁ hwf hE hok)

/-- **A block of an environment with the frame as region 0 falling through.** -/
theorem Run.frameFallX (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {env : Env} {S₀ S' : SState}
    (hx : exec ds S₀ = some (S', .fall)) (hok : keepOKD S' = true) {m : MachineData}
    (hK : KeepD r m) (hm : Match env S₀ m) (hwf : env.WF) (hE : EnvF r m env)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.fallStep r hp hb hj hne hwf hx hm fun m₁ hm₁ ↦
    h m₁ hm₁ (KeepD.of_blockX hpre hK hm₁ hwf hE hok) (kb_of_blockX hpre hm₁ hwf hE hok)

/-- **A block of the frame, then its callee.** -/
theorem Run.frameCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {k : List (XReg × Sym)} {S' : SState} {l : Label}
    (hx : exec ds (frameS k) = some (S', .call l)) (hok : keepOKD S' = true)
    {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.frameCallX r hp hpre hb hj hx hok hK (frame_matchD hpre hK hk)
    (r.frame_wf hpre hK.1 (fun _ ↦ 0)) (envF_ofMachine r m [] _) hspec h

/-- **A block of the frame falling through.** -/
theorem Run.frameFallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .fall)) (hok : keepOKD S' = true)
    {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.frameFallX r hp hpre hb hj hne hx hok hK (frame_matchD hpre hK hk)
    (r.frame_wf hpre hK.1 (fun _ ↦ 0)) (envF_ofMachine r m [] _) h

/-- **`memset(a, 0, n)`** after a block. -/
theorem Run.memsetCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {a n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.lit 0))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      AfterD r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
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
  exact h m₁ hm₁ hK₁ hkb m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs` at `b`. -/
theorem Run.memcpyCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 25776)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs ∧
        AfterD r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.memcpy_pre hpre hK₁.1 r0 r1 r2 (by omega) hbn hd, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

/-- **`Hasher::update(a, b, n)`** after a block, the hasher at `a` having absorbed `x`, the bytes
`bs` at `b`. -/
theorem Run.updateCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 25776)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs : List UInt8} (hl : bs.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs ∧
        AfterD r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ bs)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hH, hbs, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.update_pre hpre hK₁.1 r0 r1 r2 (by omega) hbn hd hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hA, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hF₂ := r.frame_of_call hpre hK₁.1 hS (by omega) (by decide) hout
  have hA' := hA x hH.holds
  rw [← hl, bytesOf_of_bytesAt hbs] at hA'
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout)
    ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF₂ (by omega)).1, hA'⟩

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem Run.finalizeCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Finalize.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {o a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 25776) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        AfterD r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.2.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.finalize_pre hpre hK₁.1 r0 r1 (by omega) ha hd hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.finalize_out r0 r1 hQ
  rw [Keccak.finalize_eq hH.holds] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB


/-- **`memcpy(a, b, n)`** after a block of an environment with the frame as region 0, the bytes
`bs` at `b`. -/
theorem Run.memcpyCallX (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {env : Env} {S₀ S' : SState}
    (hx : exec ds S₀ = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hm : Match env S₀ m)
    (hwf : env.WF) (hE : EnvF r m env) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 25776)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs ∧
        AfterD r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallX r hp hpre hb hj hx hok hK hm hwf hE hc.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptrX hE hm₁ h0
  have r1 := regIs_ptrX hE hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.memcpy_pre hpre hK₁.1 r0 r1 r2 (by omega) hbn hd, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

end

end NativeRustcArm.SphincsVerifyProof.Digest
