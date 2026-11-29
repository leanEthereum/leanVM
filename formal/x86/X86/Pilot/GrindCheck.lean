module

public import X86.Pilot.SpongeAbsorb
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

def bitsOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat % 2 ^ 32
def proofOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 336)
def lenOf (m : MachineData) : Nat := (word m.dmem (proofOf m + BitVec.ofNat 64 16)).toNat
def elemOf (m : MachineData) : BitVec 64 := word m.dmem (proofOf m + BitVec.ofNat 64 8) + offOf m <<< 4
/-- The nonce: the next stream scalar's limbs. -/
def n0Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m)
def n1Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m + BitVec.ofNat 64 8)
/-- The state after `absorb_nonce`'s duplex. -/
def K (m : MachineData) : KeccakState := keccakF1600
  (if nOf m < 4 then SpongeAbsorb.inpAbs m (n0Of m) (n1Of m) 4 else SpongeAbsorb.inpAbs4 m (n0Of m) (n1Of m) 4)
def checkedOf (m : MachineData) : Bool := (m.dmem.get? (selfOf m + BitVec.ofNat 64 352)).getD 0 == 1
/-- The proof of work passes: the low `bits` bits of the third lane zero (all of it from 64 bits on). -/
def grindOk (m : MachineData) : Bool :=
  if bitsOf m < 64 then (lane (K m) 2).toNat % 2 ^ bitsOf m == 0 else (lane (K m) 2).toNat == 0
/-- `Result<(), VerifierError>`'s word: `-1` for `Ok`, `2` for `StreamExhausted`, `3` for `GrindingNonce`. -/
def res (m : MachineData) : BitVec 64 :=
  if bitsOf m = 0 then 18446744073709551615#64 else if lenOf m ≤ (offOf m).toNat then 2#64
  else if checkedOf m && !grindOk m then 3#64 else 18446744073709551615#64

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

end

end

end X86.Pilot.GrindCheck
