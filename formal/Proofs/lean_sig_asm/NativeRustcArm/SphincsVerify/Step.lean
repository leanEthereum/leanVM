module

public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.SphincsVerify.Calls
public import NativeRustcArm.SphincsVerify.Sig
public import Elf.Arm.Sym

/-!
# Steps of a region in the frame: blocks and calls

A block of `sphincs_verify` run in the frame from a symbolic state `frameS k` (region 0 the frame,
SP its base, X29 the saved registers, the registers `k` known) by the executor, and a block ending
in a call to a callee whose contract is a hypothesis: `Run.frameCall`, `Run.frameFall`, with one
wrapper per callee (`Run.memsetCall`, `Run.memcpyCall`, `Run.updateCall`, `Run.finalizeCall`,
`Run.wotsLeafCall`, `Run.treeFoldCall`).

`Keep` is what a region from the FORS trees on keeps: the frame, the inputs, the index's words.
Those bytes are in the frame's persistent part (`Persist`): from `12` to `40` and from `72` to
`6884`; the scratch is from `6884` on (`Scratch`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- **What the layers keep**: the frame, the inputs, the index's words. -/
def Keep (r : Run) (m : MachineData) : Prop := r.Frame m ∧ r.Inputs m ∧ r.IdxWords m

/-- The frame's persistent bytes `o .. o + n`. -/
def Persist (o n : Nat) : Prop := (12 ≤ o ∧ o + n ≤ 40) ∨ (72 ≤ o ∧ o + n ≤ 6884)

/-- The frame's scratch bytes `a .. a + n`. -/
def Scratch (a n : Nat) : Prop := 6884 ≤ a ∧ a + n ≤ 16864

/-- The frame's symbolic state: region 0 the frame, SP its base, X29 the saved registers, the
registers `k`. -/
def frameS (k : List (XReg × Sym)) : SState :=
  init [(16960, true)] (.ptr 0 0) ((.X29, .ptr 0 16864) :: k)

section
variable {r : Run} [Labels]

/-- **A persistent byte stays through a call changing scratch.** -/
theorem low_of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {a n N : Nat}
    (ha : Scratch a n) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o : Nat} {bs : List UInt8}
    (hp : Persist o bs.length) (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs := by
  unfold Scratch at ha
  unfold Persist at hp
  exact r.bytesAt_of_call hpre hF (by omega) hN hout (by omega) (by omega) h

omit [Labels] in
/-- A callee-saved register stays through a call. -/
theorem regIs_of_saved {m m' : MachineData} (hS : Saved m m') {y : XReg} {v : BitVec 64}
    (hy : calleeSaved y = true) (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [hS.1 _ hy]
  exact h

omit [Labels] in
/-- The persistent facts of a state: each a persistent byte range. -/
theorem Keep.persist {m m' : MachineData} (hK : Keep r m)
    (hk : ∀ {o : Nat} {bs : List UInt8}, Persist o bs.length → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs) (hF : r.Frame m') : Keep r m' := by
  obtain ⟨_, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨w1, w2, w3, w4⟩⟩ := hK
  have e0 := r.length_layerBytes (l := 0) (by native_decide)
  have e1 := r.length_layerBytes (l := 1) (by native_decide)
  have e2 := r.length_layerBytes (l := 2) (by native_decide)
  refine ⟨hF, ⟨hk ?_ h1, hk ?_ h2, hk ?_ h3, hk ?_ h4, hk ?_ h5, hk ?_ h6, hk ?_ h7⟩,
    ⟨hk ?_ w1, hk ?_ w2, hk ?_ w3, hk ?_ w4⟩⟩ <;>
    simp only [Persist, r.hpk, r.length_forsMem, e0, e1, e2, r.length_pathsMem,
      r.length_randomizer, NativeRustc.length_wordBytes, List.length_take] <;> omega

/-- **A call changing scratch keeps what the layers keep.** -/
theorem Keep.of_call (hpre : r.Pre) {m m' : MachineData} (hK : Keep r m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r m' :=
  hK.persist (fun hp h ↦ low_of_call hpre hK.1 ha hN hout hp h)
    (r.frame_of_call hpre hK.1 hS (by unfold Scratch at ha; omega) hN hout)

omit [Labels] in
/-- No write of `S` in the region-0 bytes `o .. o + n` (`Run.noWriteIn`) is none in a part. -/
theorem noWriteIn_mono {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  have := h w hw
  omega

/-- A block's literal state keeps what the layers keep: its writes in the frame's scratch, SP and
X29 as they were. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 12 28 && Run.noWriteIn S 72 6812 && S.sp == .ptr 0 0 &&
    S.reg .X29 == some (.ptr 0 16864)

/-- **A persistent byte stays through a block** whose writes miss it. -/
theorem low_of_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF) (hok : keepOK S = true)
    {o : Nat} {bs : List UInt8} (ho : Persist o bs.length) (h : BytesAt m.dmem (r.off o) bs) :
    BytesAt m'.dmem (r.off o) bs := by
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hw, h0⟩, h56⟩, -⟩, -⟩ := hok
  unfold Persist at ho
  rcases ho with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
  · exact r.bytesAt_kept hpre hm hwf (by omega) h (noWriteIn_mono h0 ho1 (by omega))
  · exact r.bytesAt_kept hpre hm hwf (by omega) h (noWriteIn_mono h56 ho1 (by omega))

/-- **A block whose writes miss the kept bytes keeps what the layers keep.** -/
theorem Keep.of_block (hpre : r.Pre) {m m' : MachineData} (hK : Keep r m)
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (r.env m vars) S m')
    (hwf : (r.env m vars).WF) (hok : keepOK S = true) : Keep r m' := by
  have hok' := hok
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨⟨⟨hw, -⟩, -⟩, hsp⟩, hx29⟩ := hok'
  exact hK.persist (fun hp h ↦ low_of_block hpre hm hwf hok hp h)
    (Run.Frame.of_match r hpre hK.1 hm hwf hsp hx29 hw)

theorem eval_ptr0 (m : MachineData) (vars : Nat → BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (r.env m vars) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register the block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {y : XReg} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs
  rw [hm.regs y _ h, eval_ptr0]

/-- **A register the block sets to a literal.** -/
theorem regIs_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : XReg}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs
  rw [hm.regs y _ h]
  rfl

/-- X2 a literal `c < 2 ^ 64`: its value. -/
theorem x2_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .X2 = some (.lit c)) (hc : c < 2 ^ 64) : m'.regs.X2.toNat = c := by
  have := regIs_lit hm h
  unfold Run.RegIs at this
  rw [← getXReg_X2, UInt64.toNat, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- X5 a literal `c < 2 ^ 64`: its value. -/
theorem x5_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .X5 = some (.lit c)) (hc : c < 2 ^ 64) : m'.regs.X5.toNat = c := by
  have := regIs_lit hm h
  unfold Run.RegIs at this
  rw [← getXReg_X5, UInt64.toNat, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The frame's known registers for `Run.match_frame`: `RegIs` of each. -/
theorem known_cons {m : MachineData} {vars : Nat → BitVec 64} {y : XReg} {o : Nat}
    {k : List (XReg × Sym)} (h : Run.RegIs m y (r.off o))
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m vars)) k) :
    AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m vars))
      ((y, .ptr 0 o) :: k) :=
  ⟨by show _ = (Sym.ptr 0 o).eval (r.env m vars); rw [eval_ptr0]; exact h, hk⟩

/-- A known register holding a literal. -/
theorem known_lit {m : MachineData} {vars : Nat → BitVec 64} {y : XReg} {c : Nat}
    {k : List (XReg × Sym)} (h : Run.RegIs m y (BitVec.ofNat 64 c))
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m vars)) k) :
    AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m vars))
      ((y, .lit c) :: k) :=
  ⟨h, hk⟩

/-- **A register the block keeps** (its symbolic value its own atom). -/
theorem regIs_keep {m m' : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m regions vars) S m') {y : XReg} {v : BitVec 64}
    (h : S.reg y = some (.reg y)) (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [hm.regs y _ h]
  exact hv

/-- The known registers of `frameS k` hold their values. -/
def KnownOK (r : Run) (m : MachineData) (k : List (XReg × Sym)) : Prop :=
  AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m)) k

theorem knownOK_nil (m : MachineData) : KnownOK r m [] := trivial

theorem knownOK_ptr {m : MachineData} {y : XReg} {o : Nat} {k : List (XReg × Sym)}
    (h : Run.RegIs m y (r.off o)) (hk : KnownOK r m k) : KnownOK r m ((y, .ptr 0 o) :: k) :=
  known_cons h hk

theorem knownOK_lit {m : MachineData} {y : XReg} {c : Nat} {k : List (XReg × Sym)}
    (h : Run.RegIs m y (BitVec.ofNat 64 c)) (hk : KnownOK r m k) :
    KnownOK r m ((y, .lit c) :: k) :=
  known_lit h hk

/-- The frame's symbolic state for a state of the frame. -/
theorem Run.frame_match (r : Run) (hpre : r.Pre) {m : MachineData} (hK : Keep r m)
    {k : List (XReg × Sym)} (hk : KnownOK r m k) : Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.1 (known := (.X29, .ptr 0 16864) :: k)
    (known_cons (o := 16864) hK.1.2.1 hk) trivial trivial trivial

end

/-- The frame's bytes a block from `m` to `m₁` (literal state `S`) did not write are kept. -/
def KB (r : Run) (S : SState) (m m₁ : MachineData) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16960 → Run.noWriteIn S o bs.length = true →
    BytesAt m.dmem (r.off o) bs → BytesAt m₁.dmem (r.off o) bs

/-- The frame's bytes apart from `a .. a + n` are kept from `m₁` to `m₂`. -/
def KC (r : Run) (m₁ m₂ : MachineData) (a n : Nat) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16960 → (o + bs.length ≤ a ∨ a + n ≤ o) →
    BytesAt m₁.dmem (r.off o) bs → BytesAt m₂.dmem (r.off o) bs

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

end

public section

/-- Mapped bytes are what `bytesOf` reads. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hv]
  rfl

theorem HasherAt.holds_some {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact ⟨x, hh⟩

theorem HasherAt.holds {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

variable [NativeRustcArm.Host]

/-- **A block ending in a call**: the block run by the executor from `m` at directive `j`, the
callee's contract from where it calls, then the machine at the block's end `j'`. -/
theorem Run.callStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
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

/-- **A block falling through** to directive `j'`. -/
theorem Run.fallStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    (hne : ds ≠ []) {env : Env} (hwf : env.WF) {S S' : SState} (hx : exec ds S = some (S', .fall))
    {m : MachineData} (hm : Match env S m) {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hk := hb.trans hp.1 hne
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨m₁, pc⟩ := st
  simp only [PcOk] at hpc
  subst hpc
  rw [Nat.add_assoc, hj]
  exact h m₁ hm'

/-- **A label of the function** is the address of the block it starts. -/
theorem Run.label_of_block (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt Sphincs.SphincsVerify.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Labels.label l = r.pc j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

/-- **A block of the frame, then its callee.** -/
theorem Run.frameCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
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

/-- **A block of the frame falling through.** -/
theorem Run.frameFall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .fall)) (hok : keepOK S' = true)
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  exact Run.fallStep r hp hb hj hne hwf hx (Run.frame_match r hpre hK hk) fun m₁ hm₁ ↦
    h m₁ hm₁ (hK.of_block hpre hm₁ hwf hok) fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm₁ hwf ho hb hn

/-- What follows a call returning in `m₂`: what the layers keep, the callee-saved registers, the
frame's bytes apart from `a .. a + n`. -/
abbrev After (r : Run) (m₁ : MachineData) (a n : Nat) (j' : Nat) (Res : MachineData → Prop)
    (R : MachineState → Prop) : Prop :=
  ∀ m₂, Keep r m₂ → Saved m₁ m₂ → KC r m₁ m₂ a n → Res m₂ →
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩

omit [NativeRustcArm.Host] in
theorem kc_of_call {r : Run} [Labels] (hpre : r.Pre) {m₁ m₂ : MachineData} (hF : r.Frame m₁) {a n N : Nat}
    (ha : a + n ≤ 16960) (hN : N ≤ calleeStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) : KC r m₁ m₂ a n :=
  fun _ _ ho hd h ↦ r.bytesAt_of_call hpre hF ha hN hout ho hd h

/-- **`memset(a, 0, n)`** after a block. -/
theorem Run.memsetCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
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

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs` at `b`. -/
theorem Run.memcpyCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a n) (hbn : b + n ≤ 16960)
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
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **`Hasher::update(a, b, n)`** after a block, the hasher at `a` having absorbed `x`, the bytes
`bs` at `b`. -/
theorem Run.updateCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : Scratch a 344) (hbn : b + n ≤ 16960)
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
  have hF₂ := r.frame_of_call hpre hK₁.1 hS (by omega) (by native_decide) hout
  have hA' := hA x hH.holds
  rw [← hl, bytesOf_of_bytesAt hbs] at hA'
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout)
    ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF₂ (by omega)).1, hA'⟩

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem Run.finalizeCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Finalize.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {o a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 16960) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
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
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- The `wots_leaf` of the model on what a call reads: `None` gives the byte `0`, `Some (x, leaf)`
the byte `1`, the digits and the leaf. -/
@[irreducible] def LeafOut (seed : List UInt8) (key : OtsKey) (msg : List UInt8) (c : UInt32)
    (sg : List (List UInt8)) (d : DataMem) (a : BitVec 64) : Prop :=
  (wotsLeaf seed key msg c sg = none → BytesAt d a [0]) ∧
    ∀ x leaf, wotsLeaf seed key msg c sg = some (x, leaf) → BytesAt d a (1 :: (x ++ leaf))

omit [NativeRustcArm.Host] in
theorem LeafOut.none {seed key msg c sg d a} (h : LeafOut seed key msg c sg d a)
    (hw : wotsLeaf seed key msg c sg = none) : BytesAt d a [0] := by
  unfold LeafOut at h
  exact h.1 hw

omit [NativeRustcArm.Host] in
theorem LeafOut.some {seed key msg c sg d a} (h : LeafOut seed key msg c sg d a) {x leaf}
    (hw : wotsLeaf seed key msg c sg = some (x, leaf)) : BytesAt d a (1 :: (x ++ leaf)) := by
  unfold LeafOut at h
  exact h.2 x leaf hw

-- The linter's `whnf` unfolds `wotsLeaf` on the free variables of the hypotheses.
set_option linter.constructorNameAsVariable false in
/-- **`wots_leaf(o, p, k, x, c, s)`** after a block, the output at `o`: what the callee reads
(the seed at `p`, the key at `k`, the message at `x`, the counter in X4, the 40 digests at `s`) and
what it writes. -/
theorem Run.wotsLeafCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.WotsLeaf.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {o p kk xx s : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 p))
    (h2 : S'.reg .X2 = some (.ptr 0 kk)) (h3 : S'.reg .X3 = some (.ptr 0 xx))
    (h5 : S'.reg .X5 = some (.ptr 0 s)) (ho : Scratch o 61) (hp' : p + 20 ≤ 16960)
    (hk' : kk + 24 ≤ 16960) (hx' : xx + 20 ≤ 16960) (hs : s + 800 ≤ 16960)
    (dp : o + 61 ≤ p ∨ p + 20 ≤ o) (dk : o + 61 ≤ kk ∨ kk + 24 ≤ o)
    (dx : o + 61 ≤ xx ∨ xx + 20 ≤ o) (ds' : o + 61 ≤ s ∨ s + 800 ≤ o)
    (dpk : p + 20 ≤ kk ∨ kk + 24 ≤ p) (dpx : p + 20 ≤ xx ∨ xx + 20 ≤ p)
    (dkx : kk + 24 ≤ xx ∨ xx + 20 ≤ kk) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      ∃ seed key msg c sg, bytesOf m₁.dmem (r.off p) 20 = seed ∧ keyOfMem m₁.dmem (r.off kk) = key ∧
        bytesOf m₁.dmem (r.off xx) 20 = msg ∧ UInt32.ofNat m₁.regs.X4.toNat = c ∧
        digestsOfMem m₁.dmem (r.off s) 40 = sg ∧
        After r m₁ o 61 j' (fun m₂ ↦ LeafOut seed key msg c sg m₂.dmem (r.off o)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := regIs_ptr hm₁ h2
  have r3 := regIs_ptr hm₁ h3
  have r5 := regIs_ptr hm₁ h5
  obtain ⟨seed, key, msg, c, sg, e1, e2, e3, e4, e5, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.wotsLeaf_pre hpre hK₁.1 r0 r1 r2 r3 r5 (by omega) hp' hk' hx' hs dp dk dx ds' dpk dpx dkx,
    fun m₂ hQ ↦ ?_⟩
  have q0 : m₁.regs.X0.toBitVec = r.off o := r0
  have q1 : m₁.regs.X1.toBitVec = r.off p := r1
  have q2 : m₁.regs.X2.toBitVec = r.off kk := r2
  have q3 : m₁.regs.X3.toBitVec = r.off xx := r3
  have q5 : m₁.regs.X5.toBitVec = r.off s := r5
  simp only [WotsLeafPost] at hQ
  rw [q0, q1, q2, q3, q5, e1, e2, e3, e4, e5] at hQ
  obtain ⟨hB, hout, hS⟩ := hQ
  have hB' : LeafOut seed key msg c sg m₂.dmem (r.off o) := by
    unfold LeafOut
    cases hW : Sphincs.wotsLeaf seed key msg c sg with
    | none =>
      rw [hW] at hB
      exact ⟨(fun _ ↦ hB), (fun x l (h : none = some (x, l)) ↦ by cases h)⟩
    | some p =>
      obtain ⟨x, leaf⟩ := p
      rw [hW] at hB
      exact ⟨(fun (h : some (x, leaf) = none) ↦ by cases h),
        (fun x' l' (h : some (x, leaf) = some (x', l')) ↦ by cases h; exact hB)⟩
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB'

/-- The `tree_fold` of the model on what a call reads. -/
@[expose] def FoldOut (seed : List UInt8) (key : OtsKey) (leaf : List UInt8) (path : List (List UInt8))
    (d : DataMem) (a : BitVec 64) : Prop :=
  BytesAt d a (treeFold seed key leaf path)

/-- **`tree_fold(o, s, k, l, p, n)`** after a block, the output at `o`. -/
theorem Run.treeFoldCall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.TreeFold.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {o s kk l p n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 o)) (h1 : S'.reg .X1 = some (.ptr 0 s))
    (h2 : S'.reg .X2 = some (.ptr 0 kk)) (h3 : S'.reg .X3 = some (.ptr 0 l))
    (h4 : S'.reg .X4 = some (.ptr 0 p)) (h5 : S'.reg .X5 = some (.lit n))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 20) (ho : Scratch o 20) (hs : s + 20 ≤ 16960)
    (hk' : kk + 24 ≤ 16960) (hl : l + 20 ≤ 16960) (hp' : p + 20 * n ≤ 16960)
    (ds' : o + 20 ≤ s ∨ s + 20 ≤ o) (dk : o + 20 ≤ kk ∨ kk + 24 ≤ o)
    (dp : o + 20 ≤ p ∨ p + 20 * n ≤ o) (dlk : l + 20 ≤ kk ∨ kk + 24 ≤ l) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      ∃ seed key leaf path, bytesOf m₁.dmem (r.off s) 20 = seed ∧
        keyOfMem m₁.dmem (r.off kk) = key ∧ bytesOf m₁.dmem (r.off l) 20 = leaf ∧
        digestsOfMem m₁.dmem (r.off p) n = path ∧
        After r m₁ o 20 j' (fun m₂ ↦ FoldOut seed key leaf path m₂.dmem (r.off o)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ho
  refine Run.frameCall r hp hpre hb hj hx hok hK hk hc.2 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := regIs_ptr hm₁ h2
  have r3 := regIs_ptr hm₁ h3
  have r4 := regIs_ptr hm₁ h4
  have r5 := x5_lit hm₁ h5 (by omega)
  obtain ⟨seed, key, leaf, path, e1, e2, e3, e4, hc'⟩ := h m₁ hm₁ hK₁ hkb
  refine ⟨r.treeFold_pre hpre hK₁.1 r0 r1 r2 r3 r4 r5 hn1 hn2 (by omega) hs hk' hl hp' ds' dk dp dlk,
    fun m₂ hQ ↦ ?_⟩
  have q0 : m₁.regs.X0.toBitVec = r.off o := r0
  have q1 : m₁.regs.X1.toBitVec = r.off s := r1
  have q2 : m₁.regs.X2.toBitVec = r.off kk := r2
  have q3 : m₁.regs.X3.toBitVec = r.off l := r3
  have q4 : m₁.regs.X4.toBitVec = r.off p := r4
  simp only [TreeFoldPost] at hQ
  rw [q0, q1, q2, q3, q4, r5, e1, e2, e3, e4] at hQ
  obtain ⟨hB, hout, hS⟩ := hQ
  exact hc' m₂ (hK₁.of_call hpre hS ⟨ho.1, ho.2⟩ (by native_decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by native_decide) hout) hB

/-- **A block of the frame ending in a conditional branch.** -/
theorem Run.condStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') (hne : ds ≠ []) {k : List (XReg × Sym)} {S' : SState}
    {c : SBool} {l : Label} (hx : exec ds (frameS k) = some (S', .cond c l))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      (c.eval (r.env m) = true → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, Labels.label l⟩) ∧
      (c.eval (r.env m) = false → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩)) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hk' := hb.trans hp.1 hne
  refine exec_then hk' hx hwf (Run.frame_match r hpre hK hk) fun st hm' hpc ↦ ?_
  obtain ⟨m₁, pc⟩ := st
  have hK₁ := hK.of_block hpre hm' hwf hok
  have hkb : KB r S' m m₁ := fun _ _ ho hn hb ↦ r.bytesAt_kept hpre hm' hwf ho hb hn
  obtain ⟨h1, h2⟩ := h m₁ hm' hK₁ hkb
  simp only [PcOk] at hpc
  rw [Nat.add_assoc, hj] at hpc
  cases hc : c.eval (r.env m)
  · rw [hc] at hpc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    subst hpc
    exact h2 hc
  · rw [hc] at hpc
    simp only [↓reduceIte] at hpc
    subst hpc
    exact h1 hc

/-- **A block of the frame ending in a jump.** -/
theorem Run.jumpStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hne : ds ≠ []) {k : List (XReg × Sym)} {S' : SState} {l : Label}
    (hx : exec ds (frameS k) = some (S', .jump l)) (hok : keepOK S' = true)
    {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, Labels.label l⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hk' := hb.trans hp.1 hne
  refine exec_then hk' hx hwf (Run.frame_match r hpre hK hk) fun st hm' hpc ↦ ?_
  obtain ⟨m₁, pc⟩ := st
  simp only [PcOk] at hpc
  subst hpc
  exact h m₁ hm' (hK.of_block hpre hm' hwf hok)

/-- From one block's start in a state `P` to another's in `Q`, then on. -/
theorem Run.stage (r : Run) {j : Nat} {P : MachineData → Prop} {s : MachineState}
    {R : MachineState → Prop}
    (h : Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc j ∧ P st.data) s)
    (k : ∀ m, P m → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R s :=
  Eventually.bind h fun ⟨m, pc⟩ ⟨hpc, hP⟩ ↦ by
    simp only at hpc
    subst hpc
    exact k m hP

end

end NativeRustcArm.SphincsVerifyProof
