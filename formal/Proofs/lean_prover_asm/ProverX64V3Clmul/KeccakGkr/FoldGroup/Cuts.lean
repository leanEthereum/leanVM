module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Model

/-!
# `fold_group::<N>`'s cut: the columns built (x86-64)

The proof of each instance has two halves, which meet at one cut, the head of the limb loop
(`head N`) on its first pass:

- from the entry to the cut (`FoldGroup.Head`): the prologue, each slot's 64 words turned into
  eight byte columns on the stack (`byte_columns`), the `BitFold` checks, the `memset` of the
  words' buffer, the mask broadcast;
- from the cut to the return (`FoldGroup.Tail`, agent FoldCols): `fold_columns` inlined (the
  limbs' and halves' column loops, the transposes and stores into the words' buffer), then the
  `F192`s assembled into `out`, the epilogue.

`ColsAt`: the machine at the cut. The frame's base `F` is RSP there, `frameBytes N` below the
entry's RSP: the columns at `F + colsOff N` (column `j`'s 64 bytes from `F + colsOff N + 64 j`,
byte `q` the code's `colsOf`), the words' buffer zero at `F + wordsOff N`, the registers the loop
reads (`nibR N` the nibble entries' address plus `480`, `limbR N` zero, `halfR N` the columns' upper
half, `outR N` the address `out`, YMM0 the mask `0x0f` in each byte), the pushed callee-saved
registers on the frame's top and the others as at the entry, memory as at the entry outside the
entry's stack.

| N | `head N` | pushes | locals | `colsOff` | `wordsOff` | `nibR` | `limbR` | `halfR` | `outR` |
|---|---|---|---|---|---|---|---|---|---|
| 8 | 141 | rbx r12 r14 r15 | 2200 | 152 | 664 | r14 | r12 | r15 | rbx |
| 16 | 166 | all six | 2728 | 1704 | 168 | rbx | r15 | rdx | r14 |
| 32 | 162 | all six | 3752 | 1704 | 168 | r14 | r15 | rdx | rbx |
| 64 | 286 | rbx r12 r14 r15 | 5784 | 144 | 4248 | r14 | r12 | r15 | rbx |
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters

@[expose] public section

/-- The cut's directive index: the limb loop's head. -/
def head : Nat → Nat
  | 8 => 141
  | 16 => 166
  | 32 => 162
  | _ => 286

/-- The callee-saved registers the prologue pushes, the first pushed first. -/
def pushed : Nat → List Reg64
  | 8 => [.r15, .r14, .r12, .rbx]
  | 64 => [.r15, .r14, .r12, .rbx]
  | _ => [.rbp, .r15, .r14, .r13, .r12, .rbx]

/-- The locals below the pushes. -/
def locals : Nat → Nat
  | 8 => 2200
  | 16 => 2728
  | 32 => 3752
  | _ => 4096 + 1688

/-- RSP at the cut, below the entry's: the pushes and the locals. -/
def frameBytes (N : Nat) : Nat := 8 * (pushed N).length + locals N

/-- The columns' offset from RSP at the cut. -/
def colsOff : Nat → Nat
  | 8 => 152
  | 16 => 1704
  | 32 => 1704
  | _ => 144

/-- The words' buffer's offset from RSP at the cut: three limbs of 64 words. -/
def wordsOff : Nat → Nat
  | 8 => 664
  | 16 => 168
  | 32 => 168
  | _ => 4248

/-- The register holding the nibble entries' address plus `480`. -/
def nibR : Nat → Reg64
  | 16 => .rbx
  | _ => .r14

/-- The register holding the limb's offset in the words' buffer, `512 k`. -/
def limbR : Nat → Reg64
  | 8 => .r12
  | 64 => .r12
  | _ => .r15

/-- The register holding the columns' upper half's address. -/
def halfR : Nat → Reg64
  | 8 => .r15
  | 64 => .r15
  | _ => .rdx

/-- The register holding `out`. -/
def outR : Nat → Reg64
  | 16 => .r14
  | _ => .rbx

/-- The mask register's value: the byte `0x0f` in each of its 32 bytes. -/
def maskYmm : BitVec 256 := BitVec.ofLanes .W256 .W8 fun _ ↦ 0x0f#8

/-- **The machine at the cut** of `fold_group::<N>`, from the entry `m0` (the contract's
precondition there, `nib` its nibble entries' address), `S` bytes of stack. -/
structure ColsAt [Host] (N k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out nib : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop where
  pre : FoldGroupPre N S ws cs n slots start out m0
  frameLe : frame N ≤ S
  nibAt : FoldBitFoldAt m0.dmem N (reg m0 .rdi) nib ws
  readNib : ∀ p, ReadFp N (reg m0 .rdi) nib (reg m0 .rsi) cs.length m0 p →
    ¬ scratchRet m0 S p ∧ ¬ InRange out outBytes p
  pc : st.pc = Host.addrOf (k + head N)
  rsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (frameBytes N)
  cols : ∀ j < N, ∀ q < 64, st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (colsOff N + 64 * j + q)) =
    some (colsOf N cs.toArray n slots start j q)
  words : ∀ i < 1536, st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 (wordsOff N + i)) = some 0
  nibReg : reg st.data (nibR N) = nib + 480#64
  limbReg : reg st.data (limbR N) = 0#64
  halfReg : reg st.data (halfR N) = rspOf st.data + BitVec.ofNat 64 (colsOff N + 32)
  outReg : reg st.data (outR N) = out
  mask : (st.data.zmms.get512 .mm0).setWidth 256 = maskYmm
  pushes : ∀ i < (pushed N).length,
    WordAt st.data.dmem (rspOf m0 - BitVec.ofNat 64 (8 * (i + 1))) 8 (reg m0 ((pushed N).getD i .rax)).toNat
  kept : ∀ r, calleeSaved r = true → r ∉ pushed N → reg st.data r = reg m0 r
  same : SameOutside m0.dmem st.data.dmem (scratch m0 S)
  mapped : Kept m0.dmem st.data.dmem
  df : st.data.df = false

/-- **The tail's statement** (FoldCols): from the cut, the machine returns as the contract asks, or
stops. -/
def TailSpec [Host] (N k S : Nat) : Prop :=
  ∀ ws cs n slots start out nib m0 st, ColsAt N k S ws cs n slots start out nib m0 st →
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        FoldGroupPost N S ws cs n slots start out m0 st'.data) ∨ AtStop st') st

/-- **The head's statement**: from the entry, the machine reaches the cut, or stops. -/
def HeadSpec [Host] (N k S : Nat) : Prop :=
  ∀ ws cs n slots start out m0, FoldGroupPre N S ws cs n slots start out m0 →
    Eventually (step1 Host.exe) (fun st ↦
      (∃ nib, ColsAt N k S ws cs n slots start out nib m0 st) ∨ AtStop st)
      ⟨m0, Kraken.label! (label N)⟩

end

public section

/-- **The two halves give the contract.** -/
theorem foldGroupSpec_of [Host] {N k S : Nat} (hh : HeadSpec N k S) (ht : TailSpec N k S) :
    FoldGroupSpec N S := by
  intro ws cs n slots start out m0 hpre
  refine (hh ws cs n slots start out m0 hpre).bind fun st hst ↦ ?_
  rcases hst with ⟨nib, hc⟩ | hstop
  · exact (ht ws cs n slots start out nib m0 st hc).mono fun st' h ↦ h
  · exact .done _ (.inr hstop)

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
