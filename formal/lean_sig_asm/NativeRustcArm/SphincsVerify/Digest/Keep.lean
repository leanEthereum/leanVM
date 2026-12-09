module

public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.Hasher.Bytes

/-!
# What the digest keeps, and blocks of the frame with further regions

Before the digest's last blocks the index's words are not yet written, so the digest keeps the
frame and the inputs only (`KeepD`: the persistent bytes are `56 .. 10024`). A block of the digest
runs in an environment whose region 0 is the frame and whose further regions are bytes the block
reads (`EnvF`): its writes are all in the frame (`frameWrites`), and what it does not write stays
(`lowD_of_blockX`, `Frame.of_matchX`, `KeepD.of_blockX`, `kb_of_blockX`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **What the digest keeps**: the frame and the inputs. -/
def KeepD (r : Run) (m : MachineData) : Prop := r.Frame m ∧ r.Inputs m

/-- The frame's persistent bytes `o .. o + n` of the digest. -/
def PersistD (o n : Nat) : Prop := 56 ≤ o ∧ o + n ≤ 10024

/-- The environment `env` has the frame as region 0 and the machine's memory. -/
def EnvF (r : Run) (m : MachineData) (env : Env) : Prop :=
  env.mem0 = m.dmem ∧ env.regions[0]? = some (r.base, 25776)

theorem envF_ofMachine (r : Run) (m : MachineData) (xs : List (BitVec 64 × Nat))
    (vars : Nat → BitVec 64) : EnvF r m (Env.ofMachine m ((r.base, 25776) :: xs) vars) := ⟨rfl, rfl⟩

theorem ofInt_ofBytes_wordBytes' (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes v)) = v.toBitVec := by
  have hw := Hasher.wordBytes_ofBitVec v.toBitVec
  have hb := Sym.ofBytes_byteOf v.toBitVec 0 8
  simp only [Nat.zero_add] at hb
  rw [show UInt64.ofBitVec v.toBitVec = v from rfl] at hw
  rw [hw, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have := v.toBitVec.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem getXReg_X9' (m : MachineData) : m.regs.getXReg .X9 = m.regs.X9 := rfl

section
variable {r : Run} [Labels]


omit [Labels] in
/-- **A frame word loaded**: the word at `o`, in an environment with the frame as region 0. -/
theorem load_wordX {m : MachineData} {env : Env} (hE : EnvF r m env) {o : Nat} {w : UInt64}
    (h : BytesAt m.dmem (r.off o) (wordBytes w)) : env.load 0 o 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (length_wordBytes w) (by rw [hE.1, Env.base_eq hE.2]; exact h),
    ofInt_ofBytes_wordBytes']

theorem eval_ptr0X {m : MachineData} {env : Env} (hE : EnvF r m env) (o : Nat) :
    (Sym.ptr 0 o).eval env = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast, Env.base_eq hE.2]

theorem known_ptrX {m : MachineData} {env : Env} (hE : EnvF r m env) {y : XReg} {o : Nat}
    (h : Run.RegIs m y (r.off o)) : (m.regs.getXReg y).toBitVec = (Sym.ptr 0 o).eval env := by
  rw [eval_ptr0X hE]
  exact h

/-- **A register the block sets to the frame's byte `o`.** -/
theorem regIs_ptrX {m m' : MachineData} {env : Env} {S : SState} (hE : EnvF r m env)
    (hm : Match env S m') {y : XReg} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs
  rw [hm.regs y _ h, eval_ptr0X hE]

/-- **A persistent byte stays through a call changing scratch.** -/
theorem lowD_of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {a n N : Nat}
    (ha : Scratch a n) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o : Nat} {bs : List UInt8}
    (hp : PersistD o bs.length) (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs := by
  unfold Scratch at ha
  unfold PersistD at hp
  exact r.bytesAt_of_call hpre hF (by omega) hN hout (by omega) (by omega) h

omit [Labels] in
/-- The persistent facts of a state: each a persistent byte range. -/
theorem KeepD.persist {m m' : MachineData} (hK : KeepD r m)
    (hk : ∀ {o : Nat} {bs : List UInt8}, PersistD o bs.length → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs) (hF : r.Frame m') : KeepD r m' := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := hK
  have e0 := r.length_layerBytes (l := 0) (by decide)
  have e1 := r.length_layerBytes (l := 1) (by decide)
  have e2 := r.length_layerBytes (l := 2) (by decide)
  refine ⟨hF, hk ?_ h1, hk ?_ h2, hk ?_ h3, hk ?_ h4, hk ?_ h5, hk ?_ h6, hk ?_ h7⟩ <;>
    simp only [PersistD, r.hpk, r.length_forsMem, e0, e1, e2, r.length_pathsMem,
      r.length_randomizer] <;> omega

/-- **A call changing scratch keeps what the digest keeps.** -/
theorem KeepD.of_call (hpre : r.Pre) {m m' : MachineData} (hK : KeepD r m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : KeepD r m' :=
  hK.persist (fun hp h ↦ lowD_of_call hpre hK.1 ha hN hout hp h)
    (r.frame_of_call hpre hK.1 hS (by unfold Scratch at ha; omega) hN hout)

/-- A block's literal state keeps what the digest keeps: its writes in the frame below the saved
registers and off `56 .. 10024`, SP and X29 as they were. -/
def keepOKD (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 56 9968 && S.sp == .ptr 0 0 &&
    S.reg .X29 == some (.ptr 0 25680)

/-- **A persistent byte stays through a block** whose writes miss it. -/
theorem lowD_of_blockX (hpre : r.Pre) {m m' : MachineData} {env : Env} {S : SState}
    (hm : Match env S m') (hwf : env.WF) (hE : EnvF r m env) (hok : keepOKD S = true)
    {o : Nat} {bs : List UInt8} (ho : PersistD o bs.length) (h : BytesAt m.dmem (r.off o) bs) :
    BytesAt m'.dmem (r.off o) bs := by
  simp only [keepOKD, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hw, h56⟩, -⟩, -⟩ := hok
  unfold PersistD at ho
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hoff := r.off_toNat hpre (a := o) (by omega)
  have hn := noWriteIn_mono h56 ho.1 (by omega : o + bs.length ≤ 56 + 9968)
  have hso := hm.sameOutside hwf
  rw [hE.1] at hso
  refine bytesAt_of_sameOutside h hso fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hn
  simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  have hw' := hn w hwm
  obtain ⟨hw0, -⟩ := hw w hwm
  rw [hw0, hE.2] at hr
  cases hr
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  rw [hw0] at hw'
  omega

/-- **The invariant after a block** run in an environment with the frame as region 0. -/
theorem Frame.of_matchX (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {env : Env}
    {S : SState} (hm : Match env S m') (hwf : env.WF) (hE : EnvF r m env)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 25680))
    (hw : Run.frameWrites S = true) : r.Frame m' := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hso := hm.sameOutside hwf
  have hkp := hm.kept hwf
  rw [hE.1] at hso hkp
  have h0 : env.base 0 = r.base := Env.base_eq hE.2
  refine Run.Frame.of_block hF ?_ ?_ hso ?_ hkp
  · rw [hm.sp, hsp]
    show env.base 0 + BitVec.ofInt 64 0 = r.base
    rw [h0]
    simp
  · rw [hm.regs .X29 _ hx29]
    show env.base 0 + BitVec.ofInt 64 25680 = r.off 25680
    rw [h0]
    rfl
  · rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
    simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hw
    obtain ⟨hw0, hwn⟩ := hw w hwm
    rw [hw0, hE.2] at hr
    cases hr
    exact r.inRange_off hpre (a := 0) (n := 25680) (by decide) (by
      rw [Run.off_zero, Sym.inRange_iff (by omega)]
      omega)

/-- **A block whose writes miss the kept bytes keeps what the digest keeps.** -/
theorem KeepD.of_blockX (hpre : r.Pre) {m m' : MachineData} (hK : KeepD r m) {env : Env}
    {S : SState} (hm : Match env S m') (hwf : env.WF) (hE : EnvF r m env)
    (hok : keepOKD S = true) : KeepD r m' := by
  have hok' := hok
  simp only [keepOKD, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨⟨hw, -⟩, hsp⟩, hx29⟩ := hok'
  exact hK.persist (fun hp h ↦ lowD_of_blockX hpre hm hwf hE hok hp h)
    (Frame.of_matchX hpre hK.1 hm hwf hE hsp hx29 hw)

/-- The frame's bytes a block did not write are kept (`KB`), in an environment with region 0 the
frame. -/
theorem kb_of_blockX (hpre : r.Pre) {m m' : MachineData} {env : Env} {S : SState}
    (hm : Match env S m') (hwf : env.WF) (hE : EnvF r m env) (hok : keepOKD S = true) :
    KB r S m m' := by
  simp only [keepOKD, Bool.and_eq_true] at hok
  have hw := hok.1.1.1
  intro o bs ho hn h
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hoff := r.off_toNat hpre (a := o) (by omega)
  have hso := hm.sameOutside hwf
  rw [hE.1] at hso
  refine bytesAt_of_sameOutside h hso fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hn
  simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  have hw' := hn w hwm
  obtain ⟨hw0, -⟩ := hw w hwm
  rw [hw0, hE.2] at hr
  cases hr
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  rw [hw0] at hw'
  omega

end

end

end NativeRustcArm.SphincsVerifyProof.Digest
