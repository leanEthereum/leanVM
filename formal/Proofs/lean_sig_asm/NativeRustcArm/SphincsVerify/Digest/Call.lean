module

public import NativeRustcArm.SphincsVerify.Digest.Keep

/-!
# Blocks and calls of the digest

`Run.frameCallX` is a block ending in a call, run in an environment whose region 0 is the frame
(`EnvF`), `Run.frameFallX` a block falling through; `Run.frameCallD` and `Run.frameFallD` the
blocks of the frame alone (`frameS`). One wrapper per callee, as in `Run.memcpyCall`, with what
the digest keeps (`KeepD`): `Run.memcpyCallX` a `memcpy` after a block of such an environment,
`Run.hashCallD` a `keccak256::hash`.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- The frame's symbolic state for a state of the digest. -/
theorem frame_matchD {r : Run} [Labels] (hpre : r.Pre) {m : MachineData} (hK : KeepD r m)
    {k : List (XReg × Sym)} (hk : KnownOK r m k) : Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.1 (known := (.X29, .ptr 0 16864) :: k)
    (known_cons (o := 16864) hK.1.2.1 hk) trivial trivial trivial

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

/-- **`keccak256::hash(o, d, n)`**'s precondition, the output at `o`, the input at `d`. -/
theorem Run.hash_pre {r : Run} (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    {o d n : Nat} (h0 : Run.RegIs m .X0 (r.off o)) (h1 : Run.RegIs m .X1 (r.off d))
    (h2 : m.regs.X2.toNat = n) (hn : n < 135) (ho : o + 32 ≤ 16960) (hd : d + n ≤ 16960) :
    HashPre m := by
  simp only [HashPre]
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1]
  have hN : hashStack ≤ calleeStack := by native_decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF hd
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF ho
  exact ⟨hn, r.stackOk hpre hF hN, r.rcAt hpre hF hN, m1, w1, m2, w2,
    r.apart_off_below hpre hF hd hN, r.apart_off_below hpre hF ho hN⟩

omit [NativeRustcArm.Host] in
/-- **After `keccak256::hash(o, d, n)`**: the 32 bytes at `o` the digest of the `n` bytes from `d`,
the rest kept. -/
theorem Run.hash_out {r : Run} {m m' : MachineData} {o d n : Nat} (h0 : Run.RegIs m .X0 (r.off o))
    (h1 : Run.RegIs m .X1 (r.off d)) (h2 : m.regs.X2.toNat = n) (h : HashPost m m') :
    BytesAt m'.dmem (r.off o) (Keccak.hashBytes (bytesOf m.dmem (r.off d) n)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m o 32 hashStack) ∧ Saved m m' := by
  simp only [HashPost] at h
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **`keccak256::hash(o, d, n)`** after a block, the bytes `bs` at `d`. -/
theorem Run.hashCallD (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Hash.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {o d n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 d))
    (h2 : S'.reg .X2 = some (.lit n)) (hn : n < 135) (ho : Scratch o 32) (hd : d + n ≤ 16960)
    {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off d) bs ∧
        AfterD r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes bs)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.2.2.2.2.2 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨Run.hash_pre hpre hK₁.1 r0 r1 r2 hn (by omega) hd, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := Run.hash_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **`keccak256::hash(o, d, n)`** after a block of an environment with the frame as region 0, the
bytes `bs` at `d`. -/
theorem Run.hashCallX (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {env : Env} {S₀ S' : SState}
    (hx : exec ds S₀ = some (S', .call NativeRustcArm.Common.Hash.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hm : Match env S₀ m)
    (hwf : env.WF) (hE : EnvF r m env) {o d n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 d))
    (h2 : S'.reg .X2 = some (.lit n)) (hn : n < 135) (ho : Scratch o 32) (hd : d + n ≤ 16960)
    {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off d) bs ∧
        AfterD r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes bs)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCallX r hp hpre hb hj hx hok hK hm hwf hE hc.2.2.2.2.2 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptrX hE hm₁ h0
  have r1 := regIs_ptrX hE hm₁ h1
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨Run.hash_pre hpre hK₁.1 r0 r1 r2 hn (by omega) hd, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := Run.hash_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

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
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 16960)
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
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

end

end NativeRustcArm.SphincsVerifyProof.Digest
