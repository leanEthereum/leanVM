module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The digest's blocks ending in a call (x86-64)

The digest writes only the frame's scratch (`Scratch`: `120 .. 2812`, between the key and the
parsed signature) and the slots below the frame; the frame's invariant and the inputs (the key
at `80`, the parsed signature at `2812`) stay (`Keep`): through a call changing scratch
(`Keep.of_call`), through a block whose writes miss them (`keepOK`, `inputs_of_block`).

A block run from the frame's symbolic state (`Run.frameState k`, the registers `k` known,
`KnownOK`) then its callee's contract (`Run.frameCall`), per callee with its arguments the frame's
bytes the block's literal state gives (`Run.memsetCall`, `Run.memcpyCall`, `Run.updateCall`,
`Run.updateCallMsg`, `Run.finalizeCall`). The proof continues from the block's end with the
frame's bytes the block did not write (`KB`), then from the return with what the digest keeps,
the callee-saved registers and the bytes the callee did not change (`After`, `KC`). A hasher in
the frame: `HasherAt`.
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym

@[expose] public section

/-- **What the digest keeps**: the frame and the inputs. -/
def Keep (r : Run) (m : MachineData) : Prop := r.Frame m ∧ r.Inputs m

/-- The frame's scratch bytes `a .. a + n` the digest's calls change. -/
def Scratch (a n : Nat) : Prop := 120 ≤ a ∧ a + n ≤ 2812

/-- A block's literal state keeps what the digest keeps: its writes in the frame below the saved
registers or the slots below it, off the key and the parsed signature. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 80 32 && Run.noWriteIn S 2812 1556

/-- The frame's bytes a block from `m` to `m₁` (literal state `S`) did not write are kept. -/
def KB (r : Run) (S : SState) (m m₁ : MachineData) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 4776 → Run.noWriteIn S o bs.length = true →
    BytesAt m.dmem (r.off o) bs → BytesAt m₁.dmem (r.off o) bs

/-- The frame's bytes apart from `a .. a + n` are kept from `m₁` to `m₂`. -/
def KC (r : Run) (m₁ m₂ : MachineData) (a n : Nat) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 4776 → (o + bs.length ≤ a ∨ a + n ≤ o) →
    BytesAt m₁.dmem (r.off o) bs → BytesAt m₂.dmem (r.off o) bs

/-- The known registers of `Run.frameState k` hold their values. -/
def KnownOK [Labels] (r : Run) (m : MachineData) (ret : BitVec 64) (k : List (Reg64 × Sym)) :
    Prop :=
  AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) k

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

end

public section

theorem length_sigMem' (r : Run) : (sigMem r.sig).length = 1556 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

section
variable {r : Run} [Labels]

/-- **A call changing scratch keeps what the digest keeps.** -/
theorem Keep.of_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) (hI : r.Inputs m)
    (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64) {a n N : Nat} (ha : Scratch a n)
    (hN : N ≤ finalizeStack) (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    Keep r m' := by
  obtain ⟨h1, h2⟩ := hI
  unfold Scratch at ha
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 120 ∨
      (2812 ≤ o ∧ o + bs.length ≤ 4776) → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hc (by omega) hN hout (by omega) (by omega) h
  refine ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout, hk ?_ h1, hk ?_ h2⟩ <;>
    simp only [r.hpk, length_sigMem'] <;> omega

/-- **A block whose writes miss the kept bytes** keeps the inputs. -/
theorem inputs_of_block (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m (fun _ ↦ 0) ret) S m') (hwf : (r.env m (fun _ ↦ 0) ret).WF)
    (hok : keepOK S = true) (hI : r.Inputs m) : r.Inputs m' := by
  simp only [keepOK, Bool.and_eq_true] at hok
  obtain ⟨⟨-, n1⟩, n2⟩ := hok
  exact ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; exact n1),
    r.bytesAt_kept hpre hm hwf (by rw [length_sigMem']; decide) hI.2 (by rw [length_sigMem']; exact n2)⟩

/-- RDX a literal `c < 2 ^ 64`: its value. -/
theorem rdx_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .rdx = some (.lit c)) (hc : c < 2 ^ 64) : (reg m' .rdx).toNat = c :=
  toNat_of_lit hm h hc

theorem knownOK_ptr {m : MachineData} {ret : BitVec 64} {y : Reg64} {o : Nat}
    {k : List (Reg64 × Sym)} (h : Run.RegIs m y (r.off o)) (hk : KnownOK r m ret k) :
    KnownOK r m ret ((y, .ptr 0 o) :: k) :=
  ⟨known_ptr h, hk⟩

omit [Labels] in
theorem HasherAt.keepB {S : SState} {m m₁ : MachineData} (hk : KB r S m m₁) {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 4776)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m₁ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by rw [hl]; exact hn) hb, hh⟩

omit [Labels] in
theorem HasherAt.holds {m : MachineData} {a : Nat} {x : List UInt8} (h : HasherAt r m a x) :
    Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

omit [Labels] in
theorem HasherAt.holds_some {m : MachineData} {a : Nat} {x : List UInt8} (h : HasherAt r m a x) :
    ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y :=
  ⟨x, h.holds⟩

end

/-! ## Steps -/

variable [Host]

/-- What follows a call returning in `m₂`: what the digest keeps, the callee-saved registers,
the frame's bytes apart from `a .. a + n`. -/
abbrev After (r : Run) (m₁ : MachineData) (a n : Nat) (j' : Nat) (Res : MachineData → Prop)
    (R : MachineState → Prop) : Prop :=
  ∀ m₂, Keep r m₂ → Saved m₁ m₂ → KC r m₁ m₂ a n → Res m₂ →
    Eventually (step1 Host.exe) R ⟨m₂, r.pc j'⟩

omit [Host] in
theorem kc_of_call {r : Run} [Labels] (hpre : r.Pre) {m₁ m₂ : MachineData} (hc : r.AtCall m₁)
    {a n N : Nat} (ha : a + n ≤ 4776) (hN : N ≤ finalizeStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) : KC r m₁ m₂ a n :=
  fun _ _ ho hd h ↦ r.bytesAt_of_call hpre hc ha hN hout ho hd h

/-- **A block of the frame, then its callee**: the callee entered at a call (`AtCall`), the
inputs there, its return at the block's end `j'` RSP 8 above. -/
theorem Run.frameCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j)
    (hj : j + ds.length = j') {k : List (Reg64 × Sym)} {S' : SState} {l : Label}
    (hx : exec ds (Run.frameState k) = some (S', .call l)) (hok : keepOK S' = true)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → r.AtCall m₁ →
      r.Inputs m₁ → KB r S' m m₁ → P m₁ ∧
      ∀ m₂, rspOf m₂ = rspOf m₁ + 8#64 → Q m₁ m₂ →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc j').toBitVec
  have hk' := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk' hx hwf
    (fun _ _ ↦ by show (r.pc j').toBitVec = _; rw [Run.pc, ← hj, Nat.add_assoc])
    (r.match_frame hpre hK.1 hk trivial trivial trivial) fun st hm₁ hpc ↦ ?_
  have hok' := hok
  simp only [keepOK, Bool.and_eq_true] at hok'
  have hc := Run.AtCall.of_match r hpre hK.1 hm₁ hwf hrsp hok'.1.1
  obtain ⟨hP, hc'⟩ := h st.data hm₁ hc (inputs_of_block hpre hm₁ hwf hok hK.2)
    fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm₁ hwf ho hb hn
  refine call_then hpc hspec hP fun st' hpc' hsp hq ↦ ?_
  obtain ⟨m₂, pc⟩ := st'
  simp only at hpc'
  subst hpc'
  rw [Nat.add_assoc, hj]
  exact hc' m₂ hsp hq

/-- **`memset(a, 0, n)`** after a block. -/
theorem Run.memsetCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (Run.frameState k) = some (S', .call NativeRustcX64.Common.Memset.entryLabel))
    (hok : keepOK S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k) {a n : Nat}
    (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.lit 0))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : Scratch a n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → KB r S' m m₁ →
      After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hrsp hK hk hc.2.1 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r2 := rdx_lit hm₁ h2 (by omega)
  have r1 : reg m₁ .rsi = 0 := regIs_lit hm₁ h1
  refine ⟨r.memset_pre hpre hc₁ r0 r2 (by omega), fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  rw [r1] at hB
  exact h m₁ hm₁ hkb m₂ (Keep.of_call hpre hc₁ hI₁ hS hsp (by unfold Scratch; omega)
    (by decide) hout) hS (kc_of_call hpre hc₁ (by omega) (by decide) hout) hB

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs` at `b`. -/
theorem Run.memcpyCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (Run.frameState k) = some (S', .call NativeRustcX64.Common.Memcpy.entryLabel))
    (hok : keepOK S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k) {a b n : Nat}
    (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.ptr 0 b))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 4776)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hrsp hK hk hc.1 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := rdx_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hc'⟩ := h m₁ hm₁ hkb
  refine ⟨r.memcpy_pre hpre hc₁ r0 r1 r2 (by omega) hbn hd, fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hc' m₂ (Keep.of_call hpre hc₁ hI₁ hS hsp (by unfold Scratch; omega) (by decide) hout)
    hS (kc_of_call hpre hc₁ (by omega) (by decide) hout) hB

/-- **`Hasher::update(a, b, n)`** after a block, the hasher at `a` having absorbed `x`, the bytes
`bs` at `b`. -/
theorem Run.updateCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (Run.frameState k) = some (S', .call NativeRustcX64.Common.Update.entryLabel))
    (hok : keepOK S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k) {a b n : Nat}
    (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.ptr 0 b))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 4776)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs : List UInt8} (hl : bs.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ bs)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hrsp hK hk hc.2.2.1 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := rdx_lit hm₁ h2 (by omega)
  obtain ⟨hH, hbs, hc'⟩ := h m₁ hm₁ hkb
  refine ⟨r.update_pre hpre hc₁ r0 r1 r2 (by omega) hbn hd hH.holds_some, fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hA, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hK₂ := Keep.of_call hpre hc₁ hI₁ hS hsp (by unfold Scratch; omega) (by decide) hout
  have hA' := hA x hH.holds
  rw [← hl, bytesOf_of_bytesAt hbs] at hA'
  exact hc' m₂ hK₂ hS (kc_of_call hpre hc₁ (by omega) (by decide) hout)
    ⟨_, Hasher.bytesAt_bytesOf (r.frame_mapped hpre hK₂.1.2.2.2 (by omega)).1, hA'⟩

/-- **`Hasher::update(a, *(8(%rsp)), 32)`** after a block, updating with the caller's message. -/
theorem Run.updateCallMsg (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (Run.frameState k) = some (S', .call NativeRustcX64.Common.Update.entryLabel))
    (hok : keepOK S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k) {a : Nat}
    (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.load 0 8 8))
    (h2 : S'.reg .rdx = some (.lit 32)) (ha : Scratch a 344)
    (hmp : r.WordAt m 8 (UInt64.ofBitVec r.msgPtr)) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        After r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ r.msgB)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCall r hp hpre hb hj hx hok hrsp hK hk hc.2.2.1 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 : Run.RegIs m₁ .rsi r.msgPtr := (hm₁.regs .rsi _ h1).trans (load_word hmp)
  have r2 := rdx_lit hm₁ h2 (by decide)
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hkb
  refine ⟨r.update_pre_msg hpre hc₁ r0 r1 r2 (by omega) hH.holds_some, fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hA, hout, hS⟩ := r.update_out_msg r0 r1 r2 hQ
  have hK₂ := Keep.of_call hpre hc₁ hI₁ hS hsp (by unfold Scratch; omega) (by decide) hout
  have hA' := hA x hH.holds
  have hmsg1 : BytesAt m₁.dmem r.msgPtr r.msgB := r.msg_at hpre hc₁.2.2.1
  rw [← r.hmsg, bytesOf_of_bytesAt hmsg1] at hA'
  exact hc' m₂ hK₂ hS (kc_of_call hpre hc₁ (by omega) (by decide) hout)
    ⟨_, Hasher.bytesAt_bytesOf (r.frame_mapped hpre hK₂.1.2.2.2 (by omega)).1, hA'⟩

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem Run.finalizeCall (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (Run.frameState k) = some (S', .call NativeRustcX64.Common.Finalize.entryLabel))
    (hok : keepOK S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData}
    (hK : Keep r m) (hk : KnownOK r m (r.pc j').toBitVec k) {o a : Nat}
    (h0 : S'.reg .rdi = some (.ptr 0 o)) (h1 : S'.reg .rsi = some (.ptr 0 a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 4776) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        After r m₁ o 32 j' (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCall r hp hpre hb hj hx hok hrsp hK hk hc.2.2.2.1
    fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hkb
  refine ⟨r.finalize_pre hpre hc₁ r0 r1 (by omega) ha hd hH.holds_some, fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.finalize_out r0 r1 hQ
  rw [Keccak.finalize_eq hH.holds] at hB
  exact hc' m₂ (Keep.of_call hpre hc₁ hI₁ hS hsp (by unfold Scratch; omega) (by decide) hout)
    hS (kc_of_call hpre hc₁ (by omega) (by decide) hout) hB

end

end NativeRustcX64.XmssVerifyProof.Digest
