module

public import X86.Pilot.WhirCommitSpec

/-!
# `stable_pcs::whir::commit_words`: the cuts after the hasher

`RestOk` (`H50` to the return) through two more cuts:

- `T120 i`: `AdditiveNttF64::standard`'s outer loop head (`.LWhir_commit_words_41efdcb8_13`) with the steps `< i` done: `s`
  (63 words at `G + 336`) is `sSt ld i`, rows `< i` written in the rows' block (`from_elem`'s `Vec` at `G + 16`, its
  pointer and length copied to `G + 40`, `G + 104`);
- `D206`: the `divq` of `encode`'s `msg.len() / n_lanes` (directive 206), the twiddles' rows complete and the
  `AdditiveNttF64` moved to `G + 112` (rows' capacity, pointer, length, `dim`).

What both keep past the hasher (`NFix`): the hasher (`G + 864`: state, `row_bytes`, `image`), the leaves (the `filled`
block of `2^ld` zero digests, its pointer at `G + 176` and count at `G + 184`), `log_domain` at `G + 64`,
`leaf_words` at `G + 272`, the hasher's address at `G + 288`, the rows' `Vec` (length `nRows`, a capacity at least
that, as `from_elem`'s contract states it).

The steps: `PBOk` (`H50` to `T120 0`, or with `log_domain = 0` to `D206`: `__rust_alloc` and the `filled` dispatch,
`from_elem`, `memset`, `s`'s powers), `PCOk` (a turn of the outer loop: `F64::inv`, the inner loop), `PDOk` (`D206` to
the return: `encode`'s `written` dispatch, `transform`'s top layers and blocks with the leaves hashed, the tree's
levels, the result). `rest_of`: `RestOk` from them, the outer loop by the steps left.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak

@[expose] public section

/-- The rows' words: `dim (dim - 1) / 2`. -/
def nRows (dim : Nat) : Nat := dim * (dim - 1) / 2

section
variable [XHostV] [AllocModel]

/-- **What every cut past the hasher keeps.** -/
structure NFix (m : MachineData) (d : DataMem) : Prop where
  hs : StAt m d 864 (argsOf m).hst
  rb : fw m d 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  im : fw m d 1072 = BitVec.ofNat 64 (argsOf m).img
  lb : Blk m.dmem d (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  lz : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4, word d (fw m d 176 + BitVec.ofNat 64 (32 * t + 8 * j)) = 0
  ln : fw m d 184 = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  ld : fw m d 64 = BitVec.ofNat 64 (argsOf m).ld
  lw : fw m d 272 = reg m .r8
  ha : fw m d 288 = G m + BitVec.ofNat 64 864
  rc : nRows (argsOf m).ld ≤ (fw m d 16).toNat
  cb : 8 * (fw m d 16).toNat < 2 ^ 63
  rl : fw m d 32 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  rbk : (fw m d 16).toNat ≠ 0 → Blk m.dmem d (fw m d 24) (8 * (fw m d 16).toNat)
  ap : (fw m d 16).toNat ≠ 0 → Apart (fw m d 24) (8 * (fw m d 16).toNat) (fw m d 176) (32 * 2 ^ (argsOf m).ld)

/-- Row `i`'s words in the rows' block at `p`. -/
def RowsAt (dim : Nat) (d : DataMem) (p : BitVec 64) (i : Nat) : Prop :=
  ∀ j, i < j → j < dim → word d (p + BitVec.ofNat 64 (8 * (rowAt dim i + (j - i - 1)))) = rowW dim i j

/-- **`standard`'s outer loop head**, steps `< i` done. -/
structure T120 (SX k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 120)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  lt : i < (argsOf m).ld
  rsp : rspOf st.data = G m
  rp : fw m st.data.dmem 40 = fw m st.data.dmem 24
  rn : fw m st.data.dmem 104 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  s : ∀ j < 63, fw m st.data.dmem (336 + 8 * j) = sSt (argsOf m).ld i j
  rows : ∀ i' < i, RowsAt (argsOf m).ld st.data.dmem (fw m st.data.dmem 24) i'
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (344 + 8 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).ld - BitVec.ofNat 64 (2 + i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((argsOf m).ld - 1 - i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowAt (argsOf m).ld i)

/-- **At `encode`'s division** (`msg.len() / n_lanes`): every row written, the transform at `G + 112`, `n_lanes`
at `G + 200`, `lane_major` at `G + 7`. -/
structure D206 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 206)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  rsp : rspOf st.data = G m
  rows : ∀ i < (argsOf m).ld, RowsAt (argsOf m).ld st.data.dmem (fw m st.data.dmem 24) i
  nt : fw m st.data.dmem 112 = fw m st.data.dmem 16 ∧ fw m st.data.dmem 120 = fw m st.data.dmem 24 ∧
    fw m st.data.dmem 128 = fw m st.data.dmem 32 ∧ fw m st.data.dmem 136 = BitVec.ofNat 64 (argsOf m).ld
  nl : fw m st.data.dmem 200 = reg m .rcx
  lm : st.data.dmem.get? (G m + BitVec.ofNat 64 7) = m.dmem.get? (rspOf m + BitVec.ofNat 64 16)
  rax : st.data.regs.get64 .rax = reg m .rdx
  rdx : st.data.regs.get64 .rdx = 0
  rsi : st.data.regs.get64 .rsi = reg m .rcx
  r8 : st.data.regs.get64 .r8 = reg m .rdx
  dil : byteOf (st.data.regs.get64 .rdi) 0 = (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0

def PBOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, H50 SX k m st → Eventually stepX (fun st' => T120 SX k m 0 st' ∨ D206 SX k m st') st

def PCOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ i st, T120 SX k m i st →
    Eventually stepX (fun st' => T120 SX k m (i + 1) st' ∨ D206 SX k m st') st

def PDOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, D206 SX k m st → Eventually stepX (Ret SX m) st

/-- `standard`'s outer loop: from a head, to the division. -/
theorem loopT {SX k : Nat} (hc : PCOk SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ n i st, (argsOf m).ld - i = n → T120 SX k m i st → Eventually stepX (D206 SX k m) st := by
  intro n
  induction n with
  | zero => intro i st hn hT; exact absurd hT.lt (by omega)
  | succ n ih =>
    intro i st hn hT
    refine (hc m hpre i st hT).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (i + 1) s1 (by omega) h1
    · exact .done _ h1

/-- **`RestOk` from the steps.** -/
theorem rest_of {SX k : Nat} (hb : PBOk SX k) (hc : PCOk SX k) (hd : PDOk SX k) : RestOk SX k :=
  fun m hpre st hH => (hb m hpre st hH).bind fun s1 h1 => by
    have hD : Eventually stepX (D206 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopT hc hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hD.bind fun s2 h2 => hd m hpre s2 h2

end

end

end X86.Pilot.WhirCommit
