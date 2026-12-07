module

public import NativeRustcArm.XmssVerify.Digest.Exec

/-!
# A block of the frame ending in a call

The digest writes only the frame's scratch from byte `1616` to the saved registers (`Scratch`): the
key and the parsed signature below it stay, with the frame's invariant (`Keep`), through a call
changing scratch (`Keep.of_call`) and through a block whose writes miss them (`Keep.of_block`).

A block run in the frame from `frameS k` (the registers `k` known, `KnownOK`) whose writes miss
what the digest keeps (`keepOK`), then its callee's contract: `Run.frameCall`, and per callee
(`Run.memsetCall`, `Run.memcpyCall`, `Run.updateCall`, `Run.updateCallMsg`, `Run.finalizeCall`).
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym

@[expose] public section

/-- **What the digest keeps**: the frame and the inputs. -/
def Keep (r : Run) (m : MachineData) : Prop := r.Frame m ∧ r.Inputs m

/-- The frame's scratch bytes `a .. a + n` the digest changes. -/
def Scratch (a n : Nat) : Prop := 1616 ≤ a ∧ a + n ≤ 4688

/-- A block's literal state keeps what the digest keeps: its writes in the frame's scratch, SP
and X29 as they were. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 0 1616 && S.sp == .ptr 0 0 &&
    S.reg .X29 == some (.ptr 0 4688)

/-- The known registers of `frameS k` hold their values. -/
def KnownOK [Labels] (r : Run) (m : MachineData) (k : List (XReg × Sym)) : Prop :=
  AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m)) k

/-- The frame's bytes a block from `m` to `m₁` (literal state `S`) did not write are kept. -/
def KB (r : Run) (S : SState) (m m₁ : MachineData) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 4784 → Run.noWriteIn S o bs.length = true →
    BytesAt m.dmem (r.off o) bs → BytesAt m₁.dmem (r.off o) bs

/-- The frame's bytes apart from `a .. a + n` are kept from `m₁` to `m₂`. -/
def KC (r : Run) (m₁ m₂ : MachineData) (a n : Nat) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 4784 → (o + bs.length ≤ a ∨ a + n ≤ o) →
    BytesAt m₁.dmem (r.off o) bs → BytesAt m₂.dmem (r.off o) bs

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

end

public section

theorem length_sigMem_run (r : Run) : (sigMem r.sig).length = 1556 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

section
variable {r : Run} [Labels]

/-- **A call changing scratch keeps what the digest keeps.** -/
theorem Keep.of_call (hpre : r.Pre) {m m' : MachineData} (hK : Keep r m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r m' := by
  obtain ⟨hF, h1, h2⟩ := hK
  unfold Scratch at ha
  refine ⟨r.frame_of_call hpre hF hS (by omega) hN hout,
    r.bytesAt_of_call hpre hF (by omega) hN hout ?_ ?_ h1,
    r.bytesAt_of_call hpre hF (by omega) hN hout ?_ ?_ h2⟩ <;>
    simp only [r.hpk, length_sigMem_run] <;> omega

/-- **A block whose writes miss the kept bytes keeps what the digest keeps.** -/
theorem Keep.of_block (hpre : r.Pre) {m m' : MachineData} (hK : Keep r m)
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (r.env m vars) S m')
    (hwf : (r.env m vars).WF) (hok : keepOK S = true) : Keep r m' := by
  obtain ⟨hF, h1, h2⟩ := hK
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hw, hn⟩, hsp⟩, hx29⟩ := hok
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw,
    r.bytesAt_kept hpre hm hwf ?_ h1 (noWriteIn_mono hn ?_ ?_),
    r.bytesAt_kept hpre hm hwf ?_ h2 (noWriteIn_mono hn ?_ ?_)⟩ <;>
    (try simp only [r.hpk, length_sigMem_run]) <;> omega

omit [Labels] in
theorem HasherAt.keepB {S : SState} {m m₁ : MachineData} (hk : KB r S m m₁) {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 4784)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m₁ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by rw [hl]; exact hn) hb, hh⟩

omit [Labels] in
theorem HasherAt.keepC {m₁ m₂ : MachineData} {a' n : Nat} (hk : KC r m₁ m₂ a' n)
    {a : Nat} {x : List UInt8} (h : HasherAt r m₁ a x) (ha : a + 344 ≤ 4784)
    (hd : a + 344 ≤ a' ∨ a' + n ≤ a) : HasherAt r m₂ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by omega) hb, hh⟩

omit [Labels] in
/-- Mapped bytes are what `bytesOf` reads. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hv]
  rfl

omit [Labels] in
theorem HasherAt.holds_some {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact ⟨x, hh⟩

omit [Labels] in
theorem HasherAt.holds {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

/-- The frame's symbolic state for a state of the frame. -/
theorem Run.frame_match (r : Run) (hpre : r.Pre) {m : MachineData} (hK : Keep r m)
    {k : List (XReg × Sym)} (hk : KnownOK r m k) : Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.1 (known := (.X29, .ptr 0 4688) :: k) ⟨hK.1.2.1, hk⟩ trivial trivial
    trivial

/-- X2 a literal `c < 2 ^ 64`: its value. -/
theorem x2_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .X2 = some (.lit c)) (hc : c < 2 ^ 64) : m'.regs.X2.toNat = c :=
  x2_eq hm h hc

theorem kc_of_call (hpre : r.Pre) {m₁ m₂ : MachineData} (hF : r.Frame m₁) {a n N : Nat}
    (ha : a + n ≤ 4784) (hN : N ≤ finalizeStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) : KC r m₁ m₂ a n :=
  fun _ _ ho hd h ↦ r.bytesAt_of_call hpre hF ha hN hout ho hd h

end

variable [NativeRustcArm.Host]

/-- **A block ending in a call**: the block run by the executor from `m` at directive `j`, the
callee's contract from where it calls, then the machine at the block's end `j'`. -/
theorem Run.callStep (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {env : Env} (hwf : env.WF) {S S' : SState} {l : Label} (hx : exec ds S = some (S', .call l))
    {m : MachineData} (hm : Match env S m) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) P Q)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hk := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hP, hc⟩ := h st.data hm'
  refine call_then hpc hspec hP fun st' hpc' hq ↦ ?_
  obtain ⟨m₂, pc⟩ := st'
  simp only at hpc'
  subst hpc'
  rw [Nat.add_assoc, hj]
  exact hc m₂ hq

/-- **A block of the frame, then its callee.** -/
theorem Run.frameCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j)
    (hj : j + ds.length = j') {k : List (XReg × Sym)} {S' : SState} {l : Label}
    (hx : exec ds (frameS k) = some (S', .call l)) (hok : keepOK S' = true)
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  exact Run.callStep r hp hb hj hwf hx (Run.frame_match r hpre hK hk) hspec fun m₁ hm₁ ↦
    h m₁ hm₁ (hK.of_block hpre hm₁ hwf hok) fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm₁ hwf ho hb hn

/-- What follows a call returning in `m₂`: what the digest keeps, the callee-saved registers, the
frame's bytes apart from `a .. a + n`. -/
abbrev After (r : Run) (m₁ : MachineData) (a n : Nat) (j' : Nat) (Res : MachineData → Prop)
    (R : MachineState → Prop) : Prop :=
  ∀ m₂, Keep r m₂ → Saved m₁ m₂ → KC r m₁ m₂ a n → Res m₂ →
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩

/-- **`memset(a, 0, n)`** after a block. -/
theorem Run.memsetCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.lit 0))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r2 := x2_lit hm₁ h2 (by omega)
  refine ⟨r.memset_pre hpre hK₁.1 r0 r2 (by omega), fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  rw [x1_zero hm₁ h1] at hB
  exact h m₁ hm₁ hK₁ hkb m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs` at `b`. -/
theorem Run.memcpyCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 4784)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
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
theorem Run.updateCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 4784)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs : List UInt8} (hl : bs.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ bs)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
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

/-- **`Hasher::update(a, msgPtr, 32)`** after a block where `X1` comes from register `y` holding
`r.msgPtr`. -/
theorem Run.updateCallMsg (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a : Nat}
    {y : XReg} (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.reg y))
    (hy : Run.RegIs m y r.msgPtr) (h2 : S'.reg .X2 = some (.lit 32)) (ha : Scratch a 344)
    {x : List UInt8} {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ r.msgB)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 : Run.RegIs m₁ .X1 r.msgPtr := (hm₁.regs .X1 _ h1).trans hy
  have r2 := x2_lit hm₁ h2 (by decide)
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.update_pre_msg hpre hK₁.1 r0 r1 r2 (by omega) hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hA, hout, hS⟩ := r.update_out_msg r0 r1 r2 hQ
  have hF₂ := r.frame_of_call hpre hK₁.1 hS (by omega) (by decide) hout
  have hA' := hA x hH.holds
  rw [← r.hmsg, bytesOf_of_bytesAt (r.msg_bytesAt hpre hK₁.1)] at hA'
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout)
    ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF₂ (by omega)).1, hA'⟩

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem Run.finalizeCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Finalize.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {o a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 4784) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        After r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.2.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.finalize_pre hpre hK₁.1 r0 r1 (by omega) ha hd hH.holds_some, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.finalize_out r0 r1 hQ
  rw [Keccak.finalize_eq hH.holds] at hB
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

end

end NativeRustcArm.XmssVerifyProof.Digest
