module

public import X86.Pilot.SpongeAbsorb
public import X86.Sym.ByteChain
public import X86.Code.F.Grind_check
public meta import X86.Code.F.Grind_check
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Transcript::grind_check`, a grinding nonce checked

`grind_check(&mut self, bits)` (`crates/verifier/src/transcript.rs`): with `bits > 0`, the next stream scalar read
(`StreamExhausted` past the end), absorbed with the nonce tag and duplexed (`Sponge::absorb_nonce`: the output's first
two lanes held as the next challenge), and, when the transcript is checked, the output's third lane's low `bits` bits
required zero (`GrindingNonce`). The transcript at RDI: the sponge at 0, the proof at 328, the stream offset at 336,
`checked` at 352. The result is `Result<(), VerifierError>`'s word: `-1` for `Ok`, `2` and `3` for the two errors.

Four walks: to the bounds check (`wA`, cut there, the element read only after it), to `absorb`, to `duplex`, to the
return. `duplex`'s input after `absorb` is `SpongeAbsorb.inpAbs`/`inpAbs4`. The binary masks with `BZHI`, whose count is
the low byte of `bits`: the contract asks `bits < 256`, which the callers' grinding bits meet (LTO).
-/

namespace X86.Pilot.GrindCheck

open X86.Sym X86.Model.Keccak X86.Code.F.Grind_check
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.Duplex (selfOf nOf inp)

@[expose] public section

def absL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6absorb"
def dupL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6duplex"

/-- The proof record's address and the stream element's. -/
def pS : Sym := .load 0 328 8
def eS : Sym := .bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.load 0 336 8) (.lit 4))

/-- The transcript (region 0), the frame from the calls' return address up (region 1), the proof record (region 2). -/
def SA : SState := (init [360, 40, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 32)]).withAlias pS 2 0
/-- Past the bounds check: the stream element (region 3). -/
def SA2 : SState := ((init [360, 40, 24, 16] [(.r14, .ptr 0 0), (.rdx, .ptr 2 0), (.rcx, .load 0 336 8),
  (.rsp, .ptr 1 8)]).withAlias pS 2 0).withAlias eS 3 0
/-- Back from `absorb`, and from `duplex`. -/
def SB : SState := init [360, 40] [(.r14, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [13] 0 SA
sym_walk wA2 := run code jumps [] 13 SA2
sym_walk wB := run code jumps [] 24 SB
sym_walk wC := run code jumps [] 26 SB

def kept5 : List Reg64 := [.rbx, .rbp, .r12, .r13, .r15]
def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rax == some (.lit 18446744073709551615) && wA.S0.reg .rsp == some (.ptr 1 40) &&
    csOk wA.S0 && wA.S0.mem == [] &&
    wA.S1.reg .rax == some (.lit 2) && wA.S1.reg .rsp == some (.ptr 1 40) && csOk wA.S1 &&
    writesWithin wA.S1 [(1, 8, 32)] && wA.S1.regions == [360, 40, 24] &&
    wA.S2.reg .r14 == some (.ptr 0 0) && wA.S2.reg .rdx == some (.load 0 328 8) &&
    wA.S2.reg .rcx == some (.load 0 336 8) && wA.S2.reg .rsp == some (.ptr 1 8) &&
    kept5.all (fun q => wA.S2.reg q == some (.reg q)) && loadSym wA.S2.mem 1 16 8 == .reg .rbx &&
    loadSym wA.S2.mem 1 24 8 == .reg .r14 && loadSym wA.S2.mem 1 32 8 == .load 1 32 8 &&
    writesWithin wA.S2 [(1, 8, 32)] && wA.S2.regions == [360, 40, 24]) = true := by decide +kernel

theorem wA_rsi : wA.S2.reg .rsi = some (.reg .rsi) := by decide +kernel

theorem wA2_ok : (wA2.S0.reg .rsi == some (.load 3 0 8) && wA2.S0.reg .rdx == some (.load 3 8 8) &&
    wA2.S0.reg .rcx == some (.lit 4) && wA2.S0.reg .rdi == some (.ptr 0 0) &&
    wA2.S0.reg .rbx == some (.un .trunc .W32 (.reg .rsi)) && wA2.S0.reg .rsp == some (.ptr 1 0) &&
    wA2.S0.reg .r14 == some (.ptr 0 0) && kept4.all (fun q => wA2.S0.reg q == some (.reg q)) &&
    loadSym wA2.S0.mem 0 336 8 == .bin .add .W64 (.load 0 336 8) (.lit 1) &&
    loadSym wA2.S0.mem 1 16 8 == .load 1 16 8 && loadSym wA2.S0.mem 1 24 8 == .load 1 24 8 &&
    loadSym wA2.S0.mem 1 32 8 == .load 1 32 8 &&
    writesWithin wA2.S0 [(0, 336, 344), (1, 0, 8)] && wA2.S0.regions == [360, 40, 24, 16]) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.ptr 0 0) && wB.S0.reg .rsp == some (.ptr 1 0) &&
    kept5.all (fun q => wB.S0.reg q == some (.reg q)) &&
    wB.S0.reg .r14 == some (.ptr 0 0) && loadSym wB.S0.mem 1 16 8 == .load 1 16 8 &&
    loadSym wB.S0.mem 1 24 8 == .load 1 24 8 && loadSym wB.S0.mem 1 32 8 == .load 1 32 8 &&
    writesWithin wB.S0 [(1, 0, 8)] && wB.S0.regions == [360, 40]) = true := by decide +kernel

/-- The checked result: `4 * (masked ≥ 1) - 1`. -/
def resS : Sym := .bin .add .W64 (.bin .mul .W64 (.bin .merge .W8 (.lit 0)
  (.ite (SBool.cmp .ult .W64 (.bin .bzhi .W64 (.load 0 40 8) (.reg .rbx)) (.lit 1)).not (.lit 1) (.lit 0))) (.lit 4))
  (.lit 18446744073709551615)

theorem wC_ok : (wC.S0.reg .rax == some (.lit 18446744073709551615) && wC.S1.reg .rax == some resS &&
    ([wC.S0, wC.S1]).all (fun S => S.reg .rsp == some (.ptr 1 40) && S.reg .rbx == some (.load 1 16 8) &&
      S.reg .r14 == some (.load 1 24 8) && kept4.all (fun q => S.reg q == some (.reg q)) &&
      loadSym S.mem 0 0 8 == .lit 1 && loadSym S.mem 0 8 8 == .load 0 24 8 && loadSym S.mem 0 16 8 == .load 0 32 8 &&
      writesWithin S [(0, 0, 24)] && S.regions == [360, 40])) = true := by decide +kernel


/-- The result word of the checked branch: `-1` when the masked lane is zero, else `3`. -/
theorem resS_eval [Labels] (E : Env) {p : BitVec 64} (h40 : (Sym.load 0 40 8).eval E = p) :
    resS.eval E = if BinOp.apply .bzhi .W64 p (E.regs .rbx) = 0 then 18446744073709551615#64 else 3#64 := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if (!(CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 ((Sym.load 0 40 8).eval E) (E.regs .rbx)) (BitVec.ofNat 64 1)))
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551615) = _
  rw [h40]
  generalize BinOp.apply .bzhi .W64 p (E.regs .rbx) = x
  by_cases hx : x = 0
  · subst hx
    decide
  · have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (h.trans rfl))
    have h1 : CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits]
      omega
    rw [h1]
    simp only [hx, ↓reduceIte]
    decide

theorem bits_test (x : BitVec 64) :
    (low .W32 (BinOp.apply .and .W32 x x) == low .W32 (BitVec.ofNat 64 0)) = decide (x.toNat % 2 ^ 32 = 0) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h : x.toNat % 2 ^ 32 = 0
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_setWidth] at this
    omega

def bitsOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat % 2 ^ 32
def proofOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 336)
def lenOf (m : MachineData) : Nat := (word m.dmem (proofOf m + BitVec.ofNat 64 16)).toNat
def elemOf (m : MachineData) : BitVec 64 := word m.dmem (proofOf m + BitVec.ofNat 64 8) + offOf m <<< 4
/-- The nonce: the next stream scalar's limbs. -/
def n0Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m)
def n1Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m + BitVec.ofNat 64 8)
/-- `absorb_nonce`'s duplex input, and the state after it. -/
def kIn (m : MachineData) : KeccakState :=
  if nOf m < 4 then SpongeAbsorb.inpAbs m (n0Of m) (n1Of m) 4 else SpongeAbsorb.inpAbs4 m (n0Of m) (n1Of m) 4
def K (m : MachineData) : KeccakState := keccakF1600 (kIn m)
def checkedOf (m : MachineData) : Bool := ((m.dmem.get? (selfOf m + BitVec.ofNat 64 352)).getD 0).toNat == 1
/-- The proof of work passes: the low `bits` bits of the third lane zero (all of it from 64 bits on). -/
def grindOk (m : MachineData) : Bool :=
  if bitsOf m < 64 then (lane (K m) 2).toNat % 2 ^ bitsOf m == 0 else (lane (K m) 2).toNat == 0
/-- `Result<(), VerifierError>`'s word: `-1` for `Ok`, `2` for `StreamExhausted`, `3` for `GrindingNonce`. -/
def res (m : MachineData) : BitVec 64 :=
  if bitsOf m = 0 then 18446744073709551615#64 else if lenOf m ≤ (offOf m).toNat then 2#64
  else if checkedOf m && !grindOk m then 3#64 else 18446744073709551615#64

theorem byte_test : ∀ b < 256, (low .W8 (BitVec.ofNat 64 b) == low .W8 (BitVec.ofNat 64 1)) = (b == 1) := by
  decide +kernel

/-- `BZHI` at the low byte of `bits < 256` against the Rust's mask. -/
theorem bzhi_ok (p x : BitVec 64) (hx : x.toNat % 2 ^ 32 < 256) :
    (BinOp.apply .bzhi .W64 p (UnOp.apply .trunc .W32 x) = 0) ↔
      (if x.toNat % 2 ^ 32 < 64 then p.toNat % 2 ^ (x.toNat % 2 ^ 32) = 0 else p.toNat = 0) := by
  have hl : (low .W8 (UnOp.apply .trunc .W32 x)).toNat = x.toNat % 2 ^ 32 := by
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
    omega
  by_cases h64 : x.toNat % 2 ^ 32 < 64
  · simp only [h64, ↓reduceIte]
    have := bzhi_toNat p (UnOp.apply .trunc .W32 x) (by rw [hl]; exact h64)
    rw [hl] at this
    constructor
    · intro h
      rw [h] at this
      simpa using this.symm
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [this, h]
      rfl
  · simp only [h64, ↓reduceIte]
    have hb : BinOp.apply .bzhi .W64 p (UnOp.apply .trunc .W32 x) = p := by
      simp only [BinOp.apply, low_W64, ext_W64, Width.bits, hl, show ¬x.toNat % 2 ^ 32 < 64 from h64, ↓reduceIte]
    rw [hb]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (h.trans rfl)

/-- The stack the function and its callees use: 1000 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1000

section
variable [Host]

/-- The precondition: no challenge held, at most four scalars pending, `bits < 256` (the callers'); the transcript,
the proof record, the stream element (when in bounds) and the stack data memory, apart, not wrapping; the stack
aligned and DF clear, as at a call; `keccak_f`'s tables, apart from the stack and the transcript. -/
structure Pre (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n4 : nOf m ≤ 4
  bits : bitsOf m < 256
  sMap : Mapped m.dmem (selfOf m) 360
  sNw : NoWrap (selfOf m) 360
  pMap : Mapped m.dmem (proofOf m) 24
  pNw : NoWrap (proofOf m) 24
  pS : Apart (proofOf m) 24 (selfOf m) 360
  pF : Apart (proofOf m) 24 (F m) 1008
  eMap : (offOf m).toNat < lenOf m → Mapped m.dmem (elemOf m) 16
  eNw : (offOf m).toNat < lenOf m → NoWrap (elemOf m) 16
  eS : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (selfOf m) 360
  eF : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (F m) 1008
  eP : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (proofOf m) 24
  sp : 1000 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1008
  fNw : NoWrap (F m) 1008
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (selfOf m) 360 (F m) 1008
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 1008
  rcS : Apart (tbl rcL) 192 (selfOf m) 360
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 1008
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 360
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 1008
  piS : Apart (tbl piL) 200 (selfOf m) 360
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- The postcondition: the result word; with `bits > 0` and the stream not exhausted, the nonce absorbed and the
state duplexed, its first two lanes held as the next challenge, the offset one more; every other byte as it was but
the transcript and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = res m ∧
  (bitsOf m ≠ 0 → (offOf m).toNat < lenOf m →
    (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (K m) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 8) = (lane (K m) 0).toBitVec ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 16) = (lane (K m) 1).toBitVec ∧
    word m'.dmem (selfOf m) = 1 ∧ word m'.dmem (selfOf m + BitVec.ofNat 64 320) = 0 ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 360 p ∨ InRange (F m) 1000 p) ∧ Saved m m'

/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 968

/-- Past the bounds check: the three pushes made, the nonce in bounds. -/
structure At13 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  bits : bitsOf m ≠ 0
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  r14 : st.data.regs.get64 .r14 = selfOf m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdx : st.data.regs.get64 .rdx = proofOf m
  rcx : st.data.regs.get64 .rcx = offOf m
  kept : ∀ q ∈ kept5, st.data.regs.get64 q = m.regs.get64 q
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r14
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 8) 24)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- **The entry**: `bits = 0` and an exhausted stream return at once; else the machine reaches the bounds check's
far side. -/
theorem early {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ∨
      At13 k m st) ⟨m, Host.addrOf k⟩ := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have p0 := hpre.pNw
  have sF := hpre.sF
  have pS := hpre.pS
  have pF := hpre.pF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 p0
  unfold Apart at sF pS pF
  have hF : (F m).toNat = (rspOf m).toNat - 1000 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hR : Fr m + BitVec.ofNat 64 32 = rspOf m := by
    unfold Fr; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _
  have hR8 : Fr m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
    rw [← hR, BitVec.add_assoc]
    exact congrArg _ (by decide)
  have hmFr : Mapped m.dmem (Fr m) 40 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (by omega) (by omega)
  have hFr : (Fr m).toNat = (F m).toNat + 968 := by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]
  have hsFr : Apart (selfOf m) 360 (Fr m) 40 := by unfold Apart; omega
  have hsP : Apart (selfOf m) 360 (proofOf m) 24 := by unfold Apart; omega
  have hFrP : Apart (Fr m) 40 (proofOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(selfOf m, 360), (Fr m, 40), (proofOf m, 24)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, ⟨hpre.pMap, hpre.pNw⟩, trivial⟩
    (by simp [EA, hsFr, hsP, hFrP])
  have hm : Match EA SA m := by
    have h0 : Match EA (init [360, 40, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 32)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hR.symm.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show (Sym.load 0 328 8).eval EA = EA.base 2 + BitVec.ofInt 64 0
    rw [show (Sym.load 0 328 8).eval EA = word m.dmem (selfOf m + BitVec.ofNat 64 328) from
      load_eq (r := 0) rfl hpre.sMap (by decide), Env.base_eq (b := proofOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hbits : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval EA =
      decide (bitsOf m = 0) := bits_test _
  have hlen : (SBool.cmp .ult .W64 (.load 0 336 8) (.load 2 16 8)).eval EA = decide ((offOf m).toNat < lenOf m) := by
    show CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA) = _
    rw [show (Sym.load 0 336 8).eval EA = offOf m from load_eq (r := 0) rfl hpre.sMap (by decide),
      show (Sym.load 2 16 8).eval EA = word m.dmem (proofOf m + BitVec.ofNat 64 16) from
        load_eq (r := 2) rfl hpre.pMap (by decide)]
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rfl
  have hlen' : CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA) =
      decide ((offOf m).toNat < lenOf m) := hlen
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hmem0⟩, hax1⟩, hsp1⟩, hcs1⟩, hww1⟩, hr1⟩, h14⟩, hdx⟩, hcx⟩, hsp2⟩, hk5⟩,
    hs16⟩, hs24⟩, hs32⟩, hww2⟩, hr2⟩ := hok
  have hret : (Sym.load 1 32 8).eval EA = word m.dmem (rspOf m) := by
    rw [← hR]; exact load_eq (r := 1) rfl hmFr (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_),
    fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_), fun st ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · have h0 : decide (bitsOf m = 0) = true := hbits ▸ hc.1
    simp only [decide_eq_true_eq] at h0
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem0
    have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EA) := hpc
    refine ⟨by rw [hpc', hret]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 40).trans hR8), ?_, fun h => absurd h0 h,
      fun p _ => by rw [hd], hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
    rw [hm'.regs .rax _ hax0]
    unfold res
    simp only [h0, ↓reduceIte]
    rfl
  · have h0 : decide ((offOf m).toNat < lenOf m) = false := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    have h1 : decide (bitsOf m = 0) = false := hbits ▸ (hc.2.1)
    simp only [decide_eq_false_iff_not] at h0 h1
    have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EA) := hpc
    have hf := hm'.sameOutside_range hwf hww1 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hnFr.mono (by omega)) (by decide)
    refine ⟨by rw [hpc', hret]; rfl, (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 40).trans hR8), ?_,
      fun _ h => absurd h h0, hf.mono fun p h => .inr ?_, hm'.calleeSaved hcs1, hm'.kept hwf, hm'.df⟩
    · rw [hm'.regs .rax _ hax1]
      unfold res
      simp only [h1, show lenOf m ≤ (offOf m).toNat by omega, ↓reduceIte]
      rfl
    · unfold Fr at h
      rw [← add_ofNat_add] at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by omega)
  · have h0 : decide ((offOf m).toNat < lenOf m) = true := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    have h1 : decide (bitsOf m = 0) = false := hbits ▸ (hc.2.1)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h0 h1
    have hw : ∀ o, o + 8 ≤ 40 → word st.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 1 o 8).eval EA :=
      fun o ho => hm'.word hwf (r := 1) (by rw [hr2]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww2 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hnFr.mono (by omega)) (by decide)
    refine ⟨hpc, h1, h0, (hm'.regs .rsp _ hsp2).trans (eval_ptr rfl 8),
      (hm'.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, hf,
      hm'.kept hwf, hm'.df⟩
    · exact hm'.regs .rsi _ wA_rsi
    · exact (hm'.regs .rdx _ hdx).trans (load_eq (r := 0) rfl hpre.sMap (by decide))
    · exact (hm'.regs .rcx _ hcx).trans (load_eq (r := 0) rfl hpre.sMap (by decide))
    · exact hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    · rw [hw 16 (by decide), hs16]; rfl
    · rw [hw 24 (by decide), hs24]; rfl
    · rw [hw 32 (by decide), hs32, ← hR]
      exact load_eq (r := 1) rfl hmFr (by decide)


/-- Back from `duplex`: the nonce absorbed and the state duplexed. -/
structure AtRet (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  bits : bitsOf m ≠ 0
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  r14 : st.data.regs.get64 .r14 = selfOf m
  rbx : st.data.regs.get64 .rbx = UnOp.apply .trunc .W32 (m.regs.get64 .rsi)
  kept : ∀ q ∈ kept4, st.data.regs.get64 q = m.regs.get64 q
  lanes : ∀ j < 25, word st.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (K m) j).toBitVec
  cnt : word st.data.dmem (selfOf m + BitVec.ofNat 64 320) = 0
  off : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1
  chk : st.data.dmem.get? (selfOf m + BitVec.ofNat 64 352) = m.dmem.get? (selfOf m + BitVec.ofNat 64 352)
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r14
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (selfOf m) 360 p ∨ InRange (F m) 1000 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- Past the bounds check: the transcript, the frame, the proof record, the stream element. -/
abbrev E2 (k : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(selfOf m, 360), (Fr m, 40), (proofOf m, 24), (elemOf m, 16)] (fun _ => 0)
    (Host.addrOf (k + 24)).toBitVec

theorem fr_nat {m : MachineData} (hpre : Pre m) :
    (Fr m).toNat = (rspOf m).toNat - 32 ∧ (F m).toNat = (rspOf m).toNat - 1000 := by
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hF : (F m).toNat = (rspOf m).toNat - 1000 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  refine ⟨?_, hF⟩
  unfold Fr
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem e2_wf {k : Nat} {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hlt : (offOf m).toNat < lenOf m) : (E2 k m d).WF := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have p0 := hpre.pNw
  have e0 := hpre.eNw hlt
  have sF := hpre.sF
  have pS := hpre.pS
  have pF := hpre.pF
  have eS := hpre.eS hlt
  have eF := hpre.eF hlt
  have eP := hpre.eP hlt
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 p0 e0
  unfold Apart at sF pS pF eS eF eP
  exact Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨(hpre.fMap.shift (by omega)).of_kept hk,
    hpre.fNw.shift (by omega) (by omega)⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩, ⟨(hpre.eMap hlt).of_kept hk,
    hpre.eNw hlt⟩, trivial⟩ (by simp only [E2, Env.ofMachine_regions]; unfold Apart; simp; omega)

theorem e2_match {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At13 k m st) :
    Match (E2 k m st.data) SA2 st.data := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have p0 := hpre.pNw
  have sF := hpre.sF
  have pF := hpre.pF
  have hsp := hpre.sp
  unfold NoWrap at s0 p0
  unfold Apart at sF pF
  have hk0 := hA.kptm
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬InRange (Fr m + BitVec.ofNat 64 8) 24 (a + BitVec.ofNat 64 i)) →
      word st.data.dmem a = word m.dmem a := fun a ha => hA.frame.word ha
  have h336 : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m := hst _ fun i hi => by range_omega
  have h8 : word st.data.dmem (proofOf m + BitVec.ofNat 64 8) = word m.dmem (proofOf m + BitVec.ofNat 64 8) :=
    hst _ fun i hi => by range_omega
  have h328 : word st.data.dmem (selfOf m + BitVec.ofNat 64 328) = proofOf m := hst _ fun i hi => by range_omega
  have l336 : (Sym.load 0 336 8).eval (E2 k m st.data) = word st.data.dmem (selfOf m + BitVec.ofNat 64 336) :=
    load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) (by decide)
  have l328 : (Sym.load 0 328 8).eval (E2 k m st.data) = word st.data.dmem (selfOf m + BitVec.ofNat 64 328) :=
    load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) (by decide)
  have l8 : (Sym.load 2 8 8).eval (E2 k m st.data) = word st.data.dmem (proofOf m + BitVec.ofNat 64 8) :=
    load_eq (r := 2) rfl (hpre.pMap.of_kept hk0) (by decide)
  have h0 : Match (E2 k m st.data) (init [360, 40, 24, 16] [(.r14, .ptr 0 0), (.rdx, .ptr 2 0), (.rcx, .load 0 336 8),
      (.rsp, .ptr 1 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.r14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hA.rdx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hA.rcx.trans (l336.trans h336).symm,
      hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show (Sym.load 0 328 8).eval (E2 k m st.data) = (E2 k m st.data).base 2 + BitVec.ofInt 64 0
    rw [l328, h328, Env.base_eq (b := proofOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 ((Sym.load 2 8 8).eval (E2 k m st.data)) (BinOp.apply .shl .W64
      ((Sym.load 0 336 8).eval (E2 k m st.data)) (BitVec.ofNat 64 4)) = (E2 k m st.data).base 3 + BitVec.ofInt 64 0
    rw [l8, l336, h8, h336, Env.base_eq (b := elemOf m) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    rfl


/-- At `absorb`'s entry: the nonce in RSI:RDX, the tag 4, the offset advanced. -/
structure AtAbs (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label absL
  ret : retOf st.data = Host.addrOf (k + 24)
  bits : bitsOf m ≠ 0
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m
  rdi : st.data.regs.get64 .rdi = selfOf m
  rsi : st.data.regs.get64 .rsi = n0Of m
  rdx : st.data.regs.get64 .rdx = n1Of m
  rcx : st.data.regs.get64 .rcx = 4
  rbx : st.data.regs.get64 .rbx = UnOp.apply .trunc .W32 (m.regs.get64 .rsi)
  r14 : st.data.regs.get64 .r14 = selfOf m
  kept : ∀ q ∈ kept4, st.data.regs.get64 q = m.regs.get64 q
  sponge : ∀ o, o + 8 ≤ 336 → word st.data.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o)
  off : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1
  chk : st.data.dmem.get? (selfOf m + BitVec.ofNat 64 352) = m.dmem.get? (selfOf m + BitVec.ofNat 64 352)
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r14
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 336) 8 p ∨ InRange (Fr m) 32 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem toAbs {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At13 k m st)
    {R : MachineState → Prop} (cont : ∀ st1, AtAbs k m st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have e0 := hpre.eNw hA.lt
  have sF := hpre.sF
  have eF := hpre.eF hA.lt
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 e0
  unfold Apart at sF eF
  have hk0 := hA.kptm
  have hwf := e2_wf (k := k) hpre hk0 hA.lt
  have hm := e2_match hpre hA
  have hok := wA2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hdx⟩, hcx⟩, hdi⟩, hbx⟩, hsp1⟩, h14⟩, hk4⟩, hw336⟩, hs16⟩, hs24⟩, hs32⟩, hww⟩, hr⟩ := hok
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬InRange (Fr m + BitVec.ofNat 64 8) 24 (a + BitVec.ofNat 64 i)) →
      word st.data.dmem a = word m.dmem a := fun a ha => hA.frame.word ha
  have hnFr32 : NoWrap (Fr m) 32 := hpre.fNw.shift (o := 968) (by omega) (by omega)
  refine walk_then hp wA2 hwf (by walk_ret) hA.pc hm ⟨fun st1 h => ?_, trivial⟩
  obtain ⟨hm1, _, hpc1⟩ := h
  have hpc1' : st1.pc = Labels.label absL ∧ retOf st1.data = Host.addrOf (k + 24) := hpc1
  apply cont
  have hw0 : ∀ o, o + 8 ≤ 360 → word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wA2.S0.mem 0 o 8).eval (E2 k m st.data) :=
    fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hw1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA2.S0.mem 1 o 8).eval (E2 k m st.data) :=
    fun o ho => hm1.word hwf (r := 1) (by rw [hr]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (Fr m) 8 q) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hL0 : ∀ o, o + 8 ≤ 360 → (Sym.load 0 o 8).eval (E2 k m st.data) = word st.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) ho
  have hL1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval (E2 k m st.data) = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hk0) ho
  have hL3 : ∀ o, o + 8 ≤ 16 → (Sym.load 3 o 8).eval (E2 k m st.data) = word st.data.dmem (elemOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 3) rfl ((hpre.eMap hA.lt).of_kept hk0) ho
  have hslot : ∀ o, 16 ≤ o → o + 8 ≤ 40 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf1.word fun i hi => by range_omega
  refine ⟨hpc1'.1, hpc1'.2, hA.bits, hA.lt, (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm1.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_, (hm1.regs .rcx _ hcx),
    (hm1.regs .rbx _ hbx).trans (by rw [show (Sym.un .trunc .W32 (.reg .rsi)).eval (E2 k m st.data) =
      UnOp.apply .trunc .W32 (st.data.regs.get64 .rsi) from rfl, hA.rsi]),
    (hm1.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), fun q hq => ?_, fun o ho => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hk0.trans (hm1.kept hwf), hm1.df.trans hA.df⟩
  · rw [hm1.regs .rsi _ hsi, hL3 0 (by decide), BitVec.add_zero, hst _ fun i hi => by range_omega]
    rfl
  · rw [hm1.regs .rdx _ hdx, hL3 8 (by decide), hst _ fun i hi => by range_omega]
    rfl
  · exact (hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 q hq))).trans (hA.kept q (by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [kept5]))
  · rw [hf1.word fun i hi => by range_omega, hst _ fun i hi => by range_omega]
  · rw [hw0 336 (by decide), hw336]
    show BinOp.apply .add .W64 ((Sym.load 0 336 8).eval (E2 k m st.data)) (BitVec.ofNat 64 1) = _
    rw [hL0 336 (by decide), hst _ fun i hi => by range_omega]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [hf1 _ fun h => by revert h; range_omega, hA.frame _ fun h => by revert h; range_omega]
  · rw [hslot 16 (by decide) (by decide)]; exact hA.rbxS
  · rw [hslot 24 (by decide) (by decide)]; exact hA.r14S
  · rw [hslot 32 (by decide) (by decide)]; exact hA.retS
  · intro p hp
    rw [hf1 p fun h => hp (h.elim .inl fun h => .inr (h.mono (by omega))),
      hA.frame p fun h => hp (.inr (h.widen (by omega) hnFr32 (by omega)))]


/-- Back from `absorb`: any machine with this sponge has `duplex`'s input `kIn`. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  bits : bitsOf m ≠ 0
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  r14 : st.data.regs.get64 .r14 = selfOf m
  rbx : st.data.regs.get64 .rbx = UnOp.apply .trunc .W32 (m.regs.get64 .rsi)
  kept : ∀ q ∈ kept4, st.data.regs.get64 q = m.regs.get64 q
  inpOk : ∀ d : MachineData, selfOf d = selfOf m → (∀ o, 24 ≤ o → o + 8 ≤ 328 →
    word d.dmem (selfOf m + BitVec.ofNat 64 o) = word st.data.dmem (selfOf m + BitVec.ofNat 64 o)) → inp d = kIn m
  cnt : (word st.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  off : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1
  chk : st.data.dmem.get? (selfOf m + BitVec.ofNat 64 352) = m.dmem.get? (selfOf m + BitVec.ofNat 64 352)
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r14
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (selfOf m) 360 p ∨ InRange (F m) 1000 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem absPre {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (h : AtAbs k m st1) :
    SpongeAbsorb.Pre st1.data := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have rh0 := hpre.rhoNw
  have pi0 := hpre.piNw
  have sF := hpre.sF
  have rF := hpre.rcF
  have rhF := hpre.rhoF
  have piF := hpre.piF
  have rS := hpre.rcS
  have rhS := hpre.rhoS
  have piS := hpre.piS
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF rS rhS piS
  have hs1 : selfOf st1.data = selfOf m := h.rdi
  have hn1 : nOf st1.data = nOf m := by unfold nOf; rw [hs1, h.sponge 320 (by decide)]
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hk1 := h.kptm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_,
    hpre.rhoPi⟩ <;> try simp only [hs1, hFA, hn1]
  · have h0 := h.sponge 0 (by decide)
    simp only [BitVec.add_zero] at h0
    rw [h0]
    exact hpre.ground
  · exact hpre.n4
  · exact (hpre.sMap.mono (by omega)).of_kept hk1
  · exact hpre.sNw.mono (by omega)
  · rw [h.rsp]; omega
  · exact (hpre.fMap.mono (by omega)).of_kept hk1
  · exact hpre.fNw.mono (by omega)
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df
  · unfold Apart; omega
  · exact hpre.rcAt.of_sameOutside h.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
  · unfold Apart; omega
  · exact hpre.rhoAt.of_sameOutside h.frame fun i hi => by rw [rhoBytes_length] at hi; range_omega
  · unfold Apart; omega
  · exact hpre.piAt.of_sameOutside h.frame fun i hi => by rw [piBytes_length] at hi; range_omega
  · unfold Apart; omega

theorem inpOk_of {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (h : AtAbs k m st1)
    {d2 : MachineData} (hQ : SpongeAbsorb.Post st1.data d2) (d : MachineData) (hds : selfOf d = selfOf m)
    (hdw : ∀ o, 24 ≤ o → o + 8 ≤ 328 →
      word d.dmem (selfOf m + BitVec.ofNat 64 o) = word d2.dmem (selfOf m + BitVec.ofNat 64 o)) :
    inp d = kIn m := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0
  unfold Apart at sF
  have hs1 : selfOf st1.data = selfOf m := h.rdi
  have hn1 : nOf st1.data = nOf m := by unfold nOf; rw [hs1, h.sponge 320 (by decide)]
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  obtain ⟨hlt4, heq4, -, -⟩ := hQ
  have hc0 : SpongeAbsorb.c0Of st1.data = n0Of m := h.rsi
  have hc1 : SpongeAbsorb.c1Of st1.data = n1Of m := h.rdx
  have hct : SpongeAbsorb.tagOf st1.data = 4 := h.rcx
  simp only [hs1, hn1, hc0, hc1, hct, hFA] at hlt4 heq4
  have hds' : selfOf d = selfOf st1.data := hds.trans hs1.symm
  have hinp1 : inp st1.data = inp m := Duplex.inp_congr hs1 (fun o h1 h2 => h.sponge o (by omega)) hpre.n4
  have hn4 := hpre.n4
  unfold kIn
  by_cases hn : nOf m < 4
  · obtain ⟨w0, w1, w2, wc, hf'⟩ := hlt4 hn
    simp only [hn, ↓reduceIte]
    have hn' : nOf st1.data < 4 := hn1 ▸ hn
    rw [SpongeAbsorb.inp_after_lt (m := st1.data) (m' := d) hds' hn'
      (by rw [hs1, hn1, hdw _ (by omega) (by omega), w0, hc0])
      (by rw [hs1, hn1, hdw _ (by omega) (by omega), w1, hc1])
      (by rw [hs1, hn1, hdw _ (by omega) (by omega), w2, hct])
      (by rw [hs1, hn1, hdw _ (by omega) (by omega), wc])
      (fun o h1 h2 => by
        rw [hs1, hdw _ h1 (by rw [hn1] at h2; omega), hf'.word fun i hi => by rw [hn1] at h2; range_omega]),
      hc0, hc1, hct]
    exact SpongeAbsorb.inpAbs_congr hs1 (fun o h1 h2 => h.sponge o (by omega)) hn _ _ _
  · have hn' : nOf m = 4 := by omega
    obtain ⟨hl, w0, w1, w2, wc, -⟩ := heq4 hn'
    simp only [hn, ↓reduceIte]
    rw [SpongeAbsorb.inp_after_eq (m := st1.data) (m' := d) hds'
      (fun j hj => by rw [hs1, hdw _ (by omega) (by omega), hl j hj, hinp1])
      (by rw [hs1, hdw _ (by omega) (by omega), w0, hc0])
      (by rw [hs1, hdw _ (by omega) (by omega), w1, hc1])
      (by rw [hs1, hdw _ (by omega) (by omega), w2, hct])
      (by rw [hs1, hdw _ (by omega) (by omega), wc]), hc0, hc1, hct]
    unfold SpongeAbsorb.inpAbs4 SpongeAbsorb.inWAbs4
    rw [hinp1]

theorem atB_of {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (h : AtAbs k m st1)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 24)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : SpongeAbsorb.Post st1.data st2.data) : AtB k m st2 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hs1 : selfOf st1.data = selfOf m := h.rdi
  have hn1 : nOf st1.data = nOf m := by unfold nOf; rw [hs1, h.sponge 320 (by decide)]
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hinp := inpOk_of hpre h hQ
  have hn4 := hpre.n4
  obtain ⟨hlt4, heq4, hfA, hsvA⟩ := hQ
  simp only [hs1, hn1, hFA] at hlt4 heq4 hfA
  have hk1 := h.kptm
  refine ⟨hpc2, h.bits, h.lt, hsp2.trans (by rw [h.rsp]), (hsvA.1 .r14 rfl).trans h.r14,
    (hsvA.1 .rbx rfl).trans h.rbx, fun q hq => ?_, hinp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk1.trans hsvA.2.1,
    hsvA.2.2.trans h.df⟩
  · have hcs : calleeSaved q = true := by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
    exact (hsvA.1 q hcs).trans (h.kept q hq)
  · by_cases hn : nOf m < 4
    · obtain ⟨-, -, -, wc, -⟩ := hlt4 hn
      rw [wc, BitVec.toNat_ofNat]
      omega
    · obtain ⟨-, -, -, -, wc, -⟩ := heq4 (by omega)
      rw [wc]
      decide
  · rw [hfA.word fun i hi => by range_omega]; exact h.off
  · rw [hfA _ fun h => by revert h; range_omega]; exact h.chk
  · rw [hfA.word fun i hi => by range_omega]; exact h.rbxS
  · rw [hfA.word fun i hi => by range_omega]; exact h.r14S
  · rw [hfA.word fun i hi => by range_omega]; exact h.retS
  · refine (h.frame.trans hfA).mono fun p hp => ?_
    rcases hp with (hp | hp) | (hp | hp)
    · exact .inl (hp.widen (by omega) hpre.sNw (by omega))
    · exact .inr ((show InRange (F m + BitVec.ofNat 64 968) 32 p from hp).widen (by omega) (hpre.fNw.mono (by omega))
        (by omega))
    · exact .inl (hp.mono (by omega))
    · exact .inr (hp.mono (by omega))

theorem absStep (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post) {k : Nat} {m : MachineData}
    (hpre : Pre m) (st1 : MachineState) (h : AtAbs k m st1) {R : MachineState → Prop}
    (cont : ∀ st2, AtB k m st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 :=
  call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 24) ⟨h.pc, h.ret⟩ hab (absPre hpre h)
    fun st2 hpc2 hsp2 hQ => cont st2 (atB_of hpre h hpc2 hsp2 hQ)


/-- At `duplex`'s entry, from `st2` back from `absorb`. -/
structure AtDup (k : Nat) (m : MachineData) (st2 st3 : MachineState) : Prop where
  pc : st3.pc = Labels.label dupL
  ret : retOf st3.data = Host.addrOf (k + 26)
  rsp : rspOf st3.data = Fr m
  rdi : st3.data.regs.get64 .rdi = selfOf m
  r14 : st3.data.regs.get64 .r14 = selfOf m
  regs : ∀ q ∈ kept5, st3.data.regs.get64 q = st2.data.regs.get64 q
  frame : SameOutside st2.data.dmem st3.data.dmem (InRange (Fr m) 8)
  kptm : Kept st2.data.dmem st3.data.dmem
  df : st3.data.df = st2.data.df

theorem toDup {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st2 : MachineState) (h : AtB k m st2)
    {R : MachineState → Prop} (cont : ∀ st3, AtDup k m st2 st3 → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st2 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (o := 968) (by omega) (by omega)
  have hsFr : Apart (selfOf m) 360 (Fr m) 40 := by unfold Apart; omega
  let EB := Env.ofMachine st2.data [(selfOf m, 360), (Fr m, 40)] (fun _ => 0) (Host.addrOf (k + 26)).toBitVec
  have hwf : EB.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept h.kptm, hpre.sNw⟩,
    ⟨(hpre.fMap.shift (o := 968) (by omega)).of_kept h.kptm, hnFr⟩, trivial⟩ (by simp [EB, hsFr])
  have hm : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.r14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsp3⟩, hk5⟩, h14⟩, -⟩, -⟩, -⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) h.pc hm ⟨fun st3 hh => ?_, trivial⟩
  obtain ⟨hm3, _, hpc3⟩ := hh
  have hpc3' : st3.pc = Labels.label dupL ∧ retOf st3.data = Host.addrOf (k + 26) := hpc3
  apply cont
  have hf := hm3.sameOutside_range hwf hww (r := 1) (sz := 40) (lo := 0) (hi := 8) rfl (hnFr.mono (by omega))
    (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  exact ⟨hpc3'.1, hpc3'.2, (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm3.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm3.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    fun q hq => hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq)), hf, hm3.kept hwf, hm3.df⟩


theorem dupF {k : Nat} {m : MachineData} {st2 st3 : MachineState} (hd : AtDup k m st2 st3) :
    Duplex.F st3.data = F m + BitVec.ofNat 64 48 := by
  unfold Duplex.F
  rw [hd.rsp]
  unfold Fr
  rw [show BitVec.ofNat 64 968 = BitVec.ofNat 64 48 + BitVec.ofNat 64 920 from rfl, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

theorem dupPre {k : Nat} {m : MachineData} (hpre : Pre m) {st2 st3 : MachineState} (h : AtB k m st2)
    (hd : AtDup k m st2 st3) : Duplex.Pre st3.data := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have rh0 := hpre.rhoNw
  have pi0 := hpre.piNw
  have sF := hpre.sF
  have rF := hpre.rcF
  have rhF := hpre.rhoF
  have piF := hpre.piF
  have rS := hpre.rcS
  have rhS := hpre.rhoS
  have piS := hpre.piS
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF rS rhS piS
  have hs3 : selfOf st3.data = selfOf m := hd.rdi
  have hDF := dupF hd
  have hk3 : Kept m.dmem st3.data.dmem := h.kptm.trans hd.kptm
  have hfr := h.frame.trans hd.frame
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_,
    hpre.rhoPi⟩ <;> try simp only [hs3, hDF]
  · unfold nOf
    rw [hs3, hd.frame.word fun i hi => by range_omega]
    exact h.cnt
  · exact (hpre.sMap.mono (by omega)).of_kept hk3
  · exact hpre.sNw.mono (by omega)
  · rw [hd.rsp]; omega
  · exact (hpre.fMap.shift (by omega)).of_kept hk3
  · exact hpre.fNw.shift (by omega) (by omega)
  · rw [hd.rsp]; omega
  · exact hd.df.trans (h.df.trans hpre.df)
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact hpre.rcAt.of_sameOutside hfr fun i hi => by rw [rcBytes_length] at hi; range_omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact hpre.rhoAt.of_sameOutside hfr fun i hi => by rw [rhoBytes_length] at hi; range_omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact hpre.piAt.of_sameOutside hfr fun i hi => by rw [piBytes_length] at hi; range_omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem atRet_of {k : Nat} {m : MachineData} (hpre : Pre m) {st2 st3 st4 : MachineState} (h : AtB k m st2)
    (hd : AtDup k m st2 st3) (hpc4 : st4.pc = Host.addrOf (k + 26)) (hsp4 : rspOf st4.data = rspOf st3.data + 8#64)
    (hQ : Duplex.Post st3.data st4.data) : AtRet k m st4 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hs3 : selfOf st3.data = selfOf m := hd.rdi
  have hDF := dupF hd
  obtain ⟨hout, h320, hfD, hsvD⟩ := hQ
  simp only [hs3, hDF] at hout h320 hfD
  have hinp : inp st3.data = kIn m := h.inpOk st3.data hs3 fun o h1 h2 => hd.frame.word fun i hi => by range_omega
  rw [hinp] at hout
  have hk4 : Kept m.dmem st4.data.dmem := h.kptm.trans (hd.kptm.trans hsvD.2.1)
  have hw4 : ∀ a : BitVec 64, (∀ i < 8, ¬(InRange (selfOf m + BitVec.ofNat 64 24) 200 (a + BitVec.ofNat 64 i) ∨
      InRange (selfOf m + BitVec.ofNat 64 320) 8 (a + BitVec.ofNat 64 i) ∨
      InRange (F m + BitVec.ofNat 64 48) 920 (a + BitVec.ofNat 64 i))) →
      (∀ i < 8, ¬InRange (Fr m) 8 (a + BitVec.ofNat 64 i)) → word st4.data.dmem a = word st2.data.dmem a :=
    fun a h1 h2 => (hfD.word h1).trans (hd.frame.word h2)
  refine ⟨hpc4, h.bits, h.lt, hsp4.trans (by rw [hd.rsp]), (hsvD.1 .r14 rfl).trans hd.r14,
    (hsvD.1 .rbx rfl).trans ((hd.regs .rbx (by simp [kept5])).trans h.rbx), fun q hq => ?_, fun j hj => hout j hj,
    h320, ?_, ?_, ?_, ?_, ?_, ?_, hk4, hsvD.2.2.trans (hd.df.trans h.df)⟩
  · have hcs : calleeSaved q = true := by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
    have hq5 : q ∈ kept5 := by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp [kept5]
    exact (hsvD.1 q hcs).trans ((hd.regs q hq5).trans (h.kept q hq))
  · rw [hw4 _ (fun i hi => by range_omega) (fun i hi => by range_omega)]; exact h.off
  · rw [hfD _ (fun h => by revert h; range_omega), hd.frame _ (fun h => by revert h; range_omega)]; exact h.chk
  · rw [hw4 _ (fun i hi => by range_omega) (fun i hi => by range_omega)]; exact h.rbxS
  · rw [hw4 _ (fun i hi => by range_omega) (fun i hi => by range_omega)]; exact h.r14S
  · rw [hw4 _ (fun i hi => by range_omega) (fun i hi => by range_omega)]; exact h.retS
  · refine (h.frame.trans (hd.frame.trans hfD)).mono fun p hp => ?_
    rcases hp with hp | hp | hp | hp | hp
    · exact hp
    · exact .inr ((show InRange (F m + BitVec.ofNat 64 968) 8 p from hp).widen (by omega) (hpre.fNw.mono (by omega))
        (by omega))
    · exact .inl (hp.widen (by omega) hpre.sNw (by omega))
    · exact .inl (hp.widen (by omega) hpre.sNw (by omega))
    · exact .inr (hp.widen (by omega) (hpre.fNw.mono (by omega)) (by omega))

theorem dupStep (hdx : Spec (Labels.label dupL) Duplex.Pre Duplex.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    {st2 : MachineState} (h : AtB k m st2) (st3 : MachineState) (hd : AtDup k m st2 st3) :
    Eventually (step1 Host.exe) (AtRet k m) st3 :=
  call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) (k := k) (i := 26) ⟨hd.pc, hd.ret⟩ hdx
    (dupPre hpre h hd) fun _ hpc4 hsp4 hQ => .done _ (atRet_of hpre h hd hpc4 hsp4 hQ)


/-- **The return**: the next challenge held, the grinding check, the saves restored. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st4 : MachineState)
    (h : AtRet k m st4) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st4 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  have hb := hpre.bits
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (o := 968) (by omega) (by omega)
  have hmFr : Mapped st4.data.dmem (Fr m) 40 := (hpre.fMap.shift (o := 968) (by omega)).of_kept h.kptm
  have hsFr : Apart (selfOf m) 360 (Fr m) 40 := by unfold Apart; omega
  have hR : Fr m + BitVec.ofNat 64 32 = rspOf m := by
    unfold Fr; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _
  have hR8 : Fr m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
    rw [← hR, BitVec.add_assoc]
    exact congrArg _ (by decide)
  let EC := Env.ofMachine st4.data [(selfOf m, 360), (Fr m, 40)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept h.kptm, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EC, hsFr])
  have hm : Match EC SB st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.r14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hL0 : ∀ o, o + 8 ≤ 360 → (Sym.load 0 o 8).eval EC = word st4.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept h.kptm) ho
  have hL1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EC = word st4.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmFr ho
  have hchk : CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1) = checkedOf m := by
    rw [eval_load1 (r := 0) rfl 352, h.chk]
    exact byte_test _ (UInt8.toNat_lt _)
  have h40 : (Sym.load 0 40 8).eval EC = (lane (K m) 2).toBitVec := (hL0 40 (by decide)).trans (h.lanes 2 (by decide))
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hax0, hax1⟩, hall⟩ := hok
  have facts : ∀ S ∈ [wC.S0, wC.S1], ∀ st5 : MachineState, Match EC S st5.data →
      st5.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EC) →
      st5.pc = retOf m ∧ rspOf st5.data = rspOf m + 8#64 ∧
      (∀ j < 25, word st5.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (K m) j).toBitVec) ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 8) = (lane (K m) 0).toBitVec ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 16) = (lane (K m) 1).toBitVec ∧
      word st5.data.dmem (selfOf m) = 1 ∧ word st5.data.dmem (selfOf m + BitVec.ofNat 64 320) = 0 ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1 ∧
      SameOutside m.dmem st5.data.dmem (fun p => InRange (selfOf m) 360 p ∨ InRange (F m) 1000 p) ∧ Saved m st5.data := by
    intro S hS st5 hm5 hpc5
    have hf := List.all_eq_true.mp hall S hS
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp5, hbx5⟩, h145⟩, hk45⟩, hw0⟩, hw8⟩, hw16⟩, hww⟩, hr5⟩ := hf
    have hw : ∀ o, o + 8 ≤ 360 → word st5.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval EC :=
      fun o ho => hm5.word hwf (r := 0) (by rw [hr5]; rfl) rfl ho
    have hf5 := hm5.sameOutside_range hwf hww (r := 0) (sz := 360) (lo := 0) (hi := 24) rfl (hpre.sNw.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf5
    have hkeep : ∀ o, 24 ≤ o → o + 8 ≤ 360 →
        word st5.data.dmem (selfOf m + BitVec.ofNat 64 o) = word st4.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hf5.word fun i hi => by range_omega
    refine ⟨by rw [hpc5, hL1 32 (by decide), h.retS]; rfl, (hm5.regs .rsp _ hsp5).trans ((eval_ptr rfl 40).trans hR8),
      fun j hj => (hkeep _ (by omega) (by omega)).trans (h.lanes j hj), ?_, ?_, ?_,
      (hkeep 320 (by decide) (by decide)).trans h.cnt, (hkeep 336 (by decide) (by decide)).trans h.off, ?_, ?_,
      h.kptm.trans (hm5.kept hwf), hm5.df.trans h.df⟩
    · rw [hw 8 (by decide), hw8, hL0 24 (by decide)]; exact h.lanes 0 (by decide)
    · rw [hw 16 (by decide), hw16, hL0 32 (by decide)]; exact h.lanes 1 (by decide)
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw 0 (by decide), hw0]; rfl
    · refine (h.frame.trans hf5).mono fun p hp => ?_
      rcases hp with hp | hp
      · exact hp
      · exact .inl (hp.mono (by omega))
    · intro r hr
      have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
      rcases hcases with rfl | rfl | hq
      · rw [hm5.regs .rbx _ hbx5, hL1 16 (by decide)]; exact h.rbxS
      · rw [hm5.regs .r14 _ h145, hL1 24 (by decide)]; exact h.r14S
      · exact (hm5.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk45 r hq))).trans (h.kept r hq)
  refine walk_then hp wC hwf (by walk_ret) h.pc hm ⟨fun st5 ⟨hm5, hc, hpc5⟩ => .done _ ?_,
    fun st5 ⟨hm5, hc, hpc5⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hpcR, hspR, hl, h8, h16, h0, h320, h336, hfr, hsv⟩ := facts wC.S0 (by simp) st5 hm5 hpc5
    have hc' : (!(CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1))) = true := hc.1
    rw [hchk] at hc'
    refine ⟨hpcR, hspR, ?_, fun _ _ => ⟨hl, h8, h16, h0, h320, h336⟩, hfr, hsv⟩
    rw [hm5.regs .rax _ hax0]
    unfold res
    simp only [h.bits, show ¬lenOf m ≤ (offOf m).toNat by have := h.lt; omega, ↓reduceIte]
    simp only [Bool.not_eq_true'] at hc'
    simp only [hc', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨hpcR, hspR, hl, h8, h16, h0, h320, h336, hfr, hsv⟩ := facts wC.S1 (by simp) st5 hm5 hpc5
    have hc' : (!(CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1))) = false := hc.1
    rw [hchk] at hc'
    simp only [Bool.not_eq_false'] at hc'
    refine ⟨hpcR, hspR, ?_, fun _ _ => ⟨hl, h8, h16, h0, h320, h336⟩, hfr, hsv⟩
    rw [hm5.regs .rax _ hax1, resS_eval EC h40]
    have hrbx : EC.regs .rbx = UnOp.apply .trunc .W32 (m.regs.get64 .rsi) := h.rbx
    rw [hrbx]
    have hz := bzhi_ok (lane (K m) 2).toBitVec (m.regs.get64 .rsi) hb
    unfold res grindOk
    simp only [h.bits, show ¬lenOf m ≤ (offOf m).toNat by have := h.lt; omega, ↓reduceIte, hc', Bool.true_and]
    unfold bitsOf at hz ⊢
    by_cases hg : (if (m.regs.get64 .rsi).toNat % 2 ^ 32 < 64 then
        (lane (K m) 2).toBitVec.toNat % 2 ^ ((m.regs.get64 .rsi).toNat % 2 ^ 32) = 0
        else (lane (K m) 2).toBitVec.toNat = 0)
    · simp only [hz.mpr hg, ↓reduceIte]
      split <;> simp_all
    · have hne : ¬BinOp.apply .bzhi .W64 (lane (K m) 2).toBitVec (UnOp.apply .trunc .W32 (m.regs.get64 .rsi)) = 0 :=
        fun h => hg (hz.mp h)
      simp only [hne, ↓reduceIte]
      split <;> simp_all

/-- **The contract**: placed anywhere, `grind_check` checks the next grinding nonce. -/
theorem spec {k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post)
    (hdx : Spec (Labels.label dupL) Duplex.Pre Duplex.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (early hp hpre) fun st h => ?_
  rcases h with h | hA
  · exact .done _ h
  · exact toAbs hp hpre st hA fun st1 h1 => absStep hab hpre st1 h1 fun st2 h2 => toDup hp hpre st2 h2 fun st3 h3 =>
      Eventually.bind (dupStep hdx hpre h2 st3 h3) fun st4 h4 => finish hp hpre st4 h4

end

end

end X86.Pilot.GrindCheck
