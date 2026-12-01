module

public import X86.Pilot.WhirCommitPDTDefs
public import X86.Pilot.WhirCommitPDMDefs

/-!
# `commit_words`: the cuts of `transform`'s blocks

From `L421`: `2^split` blocks (`Args.nbk`) of `slab` words, each with an `out` of `2^(log_d - split)` digests
(`Args.bR`); the blocks' `Vec` at `q` (`__rust_alloc(32 nbk, 8)`), filled with the `(block, out)` pairs (`ElAt`);
`dispatch` of `New_call_27` over them (the codeword `cwM`, the leaves `nodeW 0`); the blocks' and the rows' `free`;
the levels' `malloc(24)` with level 0 the leaves, to `M538 1`.

The cuts: `Y435` (past `len / slab`), `C456` (back from the blocks' `__rust_alloc`), `H474 i` (the fill loop, `i`
pairs written), `E490` (every pair written), `D507` (back from `dispatch`), `F511` (back from the blocks' `free`),
`F516` (the rows freed). Before `dispatch` the cuts keep `XQ` (`TQ0`, the codeword `cwT`, the frame words the blocks
read) and `XB` (the blocks' `Vec`); after it `XR` (the frame, the leaves' and the codeword's blocks, the codeword
`cwM`, the leaves). `blk_of`: `BlkOk` from the steps, the fill loop by its count.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `log_d - split`: a block's rows are `2^bR`. -/
def Args.bR (a : Args) : Nat := a.ld - a.split
/-- The blocks of layer `split`. -/
def Args.nbk (a : Args) : Nat := 2 ^ a.split

/-- The blocks' pairs `< n` at `q`: block `e` (pointer into the codeword at `p`, words), its `out` (pointer into the
leaves at `lp`, digests). -/
def ElAt (a : Args) (p lp q : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (q + BitVec.ofNat 64 (32 * e)) = p + BitVec.ofNat 64 (8 * (a.slab * e)) ∧
    word d (q + BitVec.ofNat 64 (32 * e + 8)) = BitVec.ofNat 64 a.slab ∧
    word d (q + BitVec.ofNat 64 (32 * e + 16)) = lp + BitVec.ofNat 64 (32 * (e * 2 ^ a.bR)) ∧
    word d (q + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 (2 ^ a.bR)

section
variable [XHostV] [AllocModel]

/-- **What the cuts before `dispatch` keep**: `TQ0`, `n_lanes` and `split` at `G + 304`, `G + 208`, the codeword's
block and items at `G + 40`, `G + 96`, the codeword `cwT`. -/
structure XQ (SX : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop extends TQ0 SX m p d where
  n304 : fw m d.dmem 304 = BitVec.ofNat 64 (argsOf m).rw
  n208 : fw m d.dmem 208 = BitVec.ofNat 64 (argsOf m).split
  w40 : fw m d.dmem 40 = p
  w96 : fw m d.dmem 96 = BitVec.ofNat 64 (argsOf m).items
  cw : CwP m p d.dmem (argsOf m).cwT

/-- **`XQ` and the blocks' `Vec`** at `q`, `log_d - split` at `G + 56`. -/
structure XB (SX : Nat) (m : MachineData) (p q : BitVec 64) (d : MachineData) : Prop extends XQ SX m p d where
  w56 : fw m d.dmem 56 = BitVec.ofNat 64 (argsOf m).bR
  qb : Blk m.dmem d.dmem q (32 * (argsOf m).nbk)
  qp : Apart q (32 * (argsOf m).nbk) p (32768 * (argsOf m).items)
  qL : Apart q (32 * (argsOf m).nbk) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld)
  qR : (fw m d.dmem 112).toNat ≠ 0 → Apart q (32 * (argsOf m).nbk) (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat)

/-- **Past `len / slab`**: RAX the blocks, RCX `out.len()`. -/
structure Y435 (SX k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 435)
  xq : XQ SX m p st.data
  rsp : rspOf st.data = G m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (argsOf m).nbk
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 9223372036854775800
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (argsOf m).bR
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).slab
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2 ^ (argsOf m).bR)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **Back from the blocks' `__rust_alloc`**: the block at RAX = `q`. -/
structure C456 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 456)
  xb : XB SX m p q st.data
  rsp : rspOf st.data = G m
  rax : st.data.regs.get64 .rax = q
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).nbk
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).slab
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2 ^ (argsOf m).bR)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **The fill loop's head**, `i` pairs written. -/
structure H474 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 474)
  xb : XB SX m p q st.data
  w8 : fw m st.data.dmem 8 = BitVec.ofNat 64 (argsOf m).nbk
  el : ElAt (argsOf m) p (fw m st.data.dmem 176) q i st.data.dmem
  lt : i < (argsOf m).nbk
  rsp : rspOf st.data = G m
  rax : st.data.regs.get64 .rax = q + BitVec.ofNat 64 (32 * i + 24)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 i
  rdx : st.data.regs.get64 .rdx = p + BitVec.ofNat 64 (8 * ((argsOf m).slab * i))
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * (argsOf m).slab)
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).slab
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).bR
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2 ^ (argsOf m).bR)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).nbk
  rbx : st.data.regs.get64 .rbx = q
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen

/-- **Every pair written**, before the closure and `dispatch`. -/
structure E490 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 490)
  xb : XB SX m p q st.data
  w8 : fw m st.data.dmem 8 = BitVec.ofNat 64 (argsOf m).nbk
  el : ElAt (argsOf m) p (fw m st.data.dmem 176) q (argsOf m).nbk st.data.dmem
  rsp : rspOf st.data = G m
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (argsOf m).nbk
  rbx : st.data.regs.get64 .rbx = q
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **What the cuts after `dispatch` keep**: the frame, the leaves' block (`log_d` at `G + 184`, `leaf_words` at
`G + 272`), the codeword's block at `p` apart from it, the codeword `cwM`, the leaves `nodeW 0`, `G + 40`, `G + 96`. -/
structure XR (SX : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  fx : Fx2 SX m d
  lb : Blk m.dmem d.dmem (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld)
  ln : fw m d.dmem 184 = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  lw : fw m d.dmem 272 = reg m .r8
  db : Blk m.dmem d.dmem p (32768 * (argsOf m).items)
  aL : Apart p (32768 * (argsOf m).items) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld)
  cw : CwP m p d.dmem (argsOf m).cwM
  lv : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4,
    word d.dmem (fw m d.dmem 176 + BitVec.ofNat 64 (32 * t + 8 * j)) = (argsOf m).nodeW 0 t j
  w40 : fw m d.dmem 40 = p
  w96 : fw m d.dmem 96 = BitVec.ofNat 64 (argsOf m).items

/-- **`XR` and the rows' block** (`G + 112`, `G + 120`), apart from the codeword's and the leaves'. -/
structure XRr (SX : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop extends XR SX m p d where
  rbk : (fw m d.dmem 112).toNat ≠ 0 → Blk m.dmem d.dmem (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat)
  rp : (fw m d.dmem 112).toNat ≠ 0 → Apart (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat) p (32768 * (argsOf m).items)
  rl : (fw m d.dmem 112).toNat ≠ 0 →
    Apart (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld)

/-- **Back from `dispatch`**: the blocks' `Vec` at `q` (capacity at `G + 8`) next freed. -/
structure D507 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 507)
  xr : XRr SX m p st.data
  rsp : rspOf st.data = G m
  w8 : fw m st.data.dmem 8 = BitVec.ofNat 64 (argsOf m).nbk
  qb : Blk m.dmem st.data.dmem q (32 * (argsOf m).nbk)
  qp : Apart q (32 * (argsOf m).nbk) p (32768 * (argsOf m).items)
  qL : Apart q (32 * (argsOf m).nbk) (fw m st.data.dmem 176) (32 * 2 ^ (argsOf m).ld)
  qR : (fw m st.data.dmem 112).toNat ≠ 0 →
    Apart q (32 * (argsOf m).nbk) (fw m st.data.dmem 120) (8 * (fw m st.data.dmem 112).toNat)
  rbx : st.data.regs.get64 .rbx = q
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **Back from the blocks' `free`**: the rows' next. -/
structure F511 (SX k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 511)
  xr : XRr SX m p st.data
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **The rows freed**: the levels' `malloc` next. -/
structure F516 (SX k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 516)
  xr : XR SX m p st.data
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-! ## The steps -/

def XAOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, L421 SX k m st → Eventually stepX (Y435 SX k m (st.data.regs.get64 .r15)) st

def XBOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p st, Y435 SX k m p st → Eventually stepX (fun st' => ∃ q, C456 SX k m p q st') st

def XCOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p q st, C456 SX k m p q st → Eventually stepX (H474 SX k m p q 0) st

def XDOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p q i st, H474 SX k m p q i st →
    Eventually stepX (fun st' => H474 SX k m p q (i + 1) st' ∨ E490 SX k m p q st') st

def XEOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p q st, E490 SX k m p q st → Eventually stepX (D507 SX k m p q) st

def XFOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p q st, D507 SX k m p q st → Eventually stepX (F511 SX k m p) st

def XGOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p st, F511 SX k m p st → Eventually stepX (F516 SX k m p) st

def XHOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ p st, F516 SX k m p st → Eventually stepX (M538 SX k m 1) st

/-- The fill loop: from `i` pairs, to every pair written. -/
theorem loopX {SX k : Nat} (hd : XDOk SX k) {m : MachineData} (hpre : Pre SX m) {p q : BitVec 64} :
    ∀ c i st, (argsOf m).nbk - i = c → H474 SX k m p q i st → Eventually stepX (E490 SX k m p q) st := by
  intro c
  induction c with
  | zero => intro i st hc hH; exact absurd hH.lt (by omega)
  | succ c ih =>
    intro i st hc hH
    refine (hd m hpre p q i st hH).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (i + 1) s1 (by have := h1.lt; omega) h1
    · exact .done _ h1

/-- **`BlkOk` from the steps.** -/
theorem blk_of {SX k : Nat} (ha : XAOk SX k) (hb : XBOk SX k) (hc : XCOk SX k) (hd : XDOk SX k) (he : XEOk SX k)
    (hf : XFOk SX k) (hg : XGOk SX k) (hh : XHOk SX k) : BlkOk SX k :=
  fun m hpre st hL => (ha m hpre st hL).bind fun s1 h1 => (hb m hpre _ s1 h1).bind fun s2 ⟨q, h2⟩ =>
    (hc m hpre _ q s2 h2).bind fun s3 h3 => (loopX hd hpre _ 0 s3 rfl h3).bind fun s4 h4 =>
      (he m hpre _ q s4 h4).bind fun s5 h5 => (hf m hpre _ q s5 h5).bind fun s6 h6 =>
        (hg m hpre _ s6 h6).bind fun s7 h7 => hh m hpre _ s7 h7

end

end

end X86.Pilot.WhirCommit
