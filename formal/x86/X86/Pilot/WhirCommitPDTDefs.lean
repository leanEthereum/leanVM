module

public import X86.Pilot.WhirCommitPDTCwCol

/-!
# `commit_words`: the cuts of `top_layers`

`top_layers(data, slab, start, split)` with `g = split - start` (`Args.tg`): `run = max(CHUNK >> g, 64)` words,
`n_runs = ceil(slab / run)` (`Args.nr`), a `Vec` of `len / slab * n_runs` runs (`Args.rc`) at `q`, filled block by
block (`Args.blk` words each): a `Vec` of the block's `2^g` slabs' `chunks_mut(run)` at `sb` (`Slots`), then for each
run `u` and slab `s` the next chunk pushed (run `e = (b n_runs + u) 2^g + s` at `rOff e`, `rLen e` words: `RunsAt`);
then `New_call_26`'s dispatch over `ceil(len / 2^g)` tasks and the runs' `free`.

The cuts, each over `TB` (the frame, `MFix2`, the codeword's block at `p`, the constants `tT`, the runs' block `q`):
`V368` (back from the runs' `__rust_alloc`), `B626 b` (block `b`), `S636 b sb` (back from the slabs' `__rust_alloc`),
`F657 b sb i` (the slabs' fill loop), `N678 b sb u` (run `u`), `P686 b sb u s` (slab `s`), `Q718 b sb u` (run `u`
pushed), `V730 b` (back from the slabs' `free`), `X392` (every run pushed), `D413` (back from `dispatch`). `top_of`:
`TopOk` from the steps, the loops by their counts.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The numbers -/

/-- `g = split - log_inv_rate`. -/
def Args.tg (a : Args) : Nat := a.split - a.lir
/-- A run's words: `max(CHUNK >> g, 64)`. -/
def Args.run (a : Args) : Nat := max (16384 / 2 ^ a.tg) 64
/-- Runs per slab: `ceil(slab / run)`. -/
def Args.nr (a : Args) : Nat := (a.slab + a.run - 1) / a.run
/-- The blocks of layer `log_inv_rate`. -/
def Args.nb (a : Args) : Nat := a.cwLen / a.blk
/-- The runs: `len / slab * n_runs`. -/
def Args.rc (a : Args) : Nat := a.cwLen / a.slab * a.nr
/-- The words of a slab's first `u` runs. -/
def Args.tk (a : Args) (u : Nat) : Nat := min (u * a.run) a.slab
/-- Run `e = (b n_runs + u) 2^g + s`'s first word: block `b`, slab `s`, past `u` runs. -/
def Args.rOff (a : Args) (e : Nat) : Nat :=
  e / 2 ^ a.tg / a.nr * a.blk + e % 2 ^ a.tg * a.slab + a.tk (e / 2 ^ a.tg % a.nr)
/-- Run `e`'s words. -/
def Args.rLen (a : Args) (e : Nat) : Nat := a.tk (e / 2 ^ a.tg % a.nr + 1) - a.tk (e / 2 ^ a.tg % a.nr)

/-! ## Memory -/

/-- Runs `< n` at `q` (pointer into the codeword at `p`, length). -/
def RunsAt (a : Args) (p q : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (q + BitVec.ofNat 64 (16 * e)) = p + BitVec.ofNat 64 (8 * a.rOff e) ∧
    word d (q + BitVec.ofNat 64 (16 * e + 8)) = BitVec.ofNat 64 (a.rLen e)

/-- Slabs `< n` of block `b` at `sb` (`ChunksMut`: pointer, words left, `run`), slab `s` past `f s` runs. -/
def Slots (a : Args) (p sb : BitVec 64) (b n : Nat) (f : Nat → Nat) (d : DataMem) : Prop :=
  ∀ s < n, word d (sb + BitVec.ofNat 64 (24 * s)) = p + BitVec.ofNat 64 (8 * (b * a.blk + s * a.slab + a.tk (f s))) ∧
    word d (sb + BitVec.ofNat 64 (24 * s + 8)) = BitVec.ofNat 64 (a.slab - a.tk (f s)) ∧
    word d (sb + BitVec.ofNat 64 (24 * s + 16)) = BitVec.ofNat 64 a.run

/-- `top_layers`' constants `top_layers` stores before the runs' `n_runs` at `G + 72`, at `B0 m` (frame offset `+ 16`):
`log_d - split` (56), `g` (168), `run` (264), `n_runs` (320), `slab` (48), `split` (208), `n_lanes` (304, 200),
`log_inv_rate` (312). -/
def tT0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(72, BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).split)), (184, BitVec.ofNat 64 (argsOf m).tg),
    (280, BitVec.ofNat 64 (argsOf m).run), (336, BitVec.ofNat 64 (argsOf m).nr), (64, BitVec.ofNat 64 (argsOf m).slab),
    (224, BitVec.ofNat 64 (argsOf m).split), (320, BitVec.ofNat 64 (argsOf m).rw),
    (328, BitVec.ofNat 64 (argsOf m).lir), (216, BitVec.ofNat 64 (argsOf m).rw)]

/-- `top_layers`' constants: `tT0` and `n_runs` at `G + 72`. -/
def tT (m : MachineData) : List (Nat × BitVec 64) := tT0 m ++ [(88, BitVec.ofNat 64 (argsOf m).nr)]

/-- The block loop's frame words, at `B0 m`: the runs' `Vec` (16, 24), `2^g` (152), the block's words (248, 240) and
bytes (232), `24 2^g` (256), the slab's bytes (216), block `b`'s first word's address (80), the words left (160). -/
def tL (m : MachineData) (p q : BitVec 64) (b : Nat) : List (Nat × BitVec 64) :=
  [(32, BitVec.ofNat 64 (argsOf m).rc), (40, q), (168, BitVec.ofNat 64 (2 ^ (argsOf m).tg)),
    (264, BitVec.ofNat 64 (argsOf m).blk), (272, BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)),
    (256, BitVec.ofNat 64 (argsOf m).blk), (248, BitVec.ofNat 64 (8 * (argsOf m).blk)),
    (232, BitVec.ofNat 64 (8 * (argsOf m).slab)), (96, p + BitVec.ofNat 64 (8 * ((argsOf m).blk * b))),
    (176, BitVec.ofNat 64 ((argsOf m).cwLen - (argsOf m).blk * b))]

/-- A block's frame words, at `B0 m`: the slabs' capacity (224) and count (64), the saved R12, R15, RBP (96, 40, 88). -/
def tN (m : MachineData) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(240, BitVec.ofNat 64 (2 ^ (argsOf m).tg)), (80, BitVec.ofNat 64 (2 ^ (argsOf m).tg)),
    (112, BitVec.ofNat 64 (argsOf m).items), (56, p), (104, BitVec.ofNat 64 (argsOf m).cwLen)]

section
variable [XHostV] [AllocModel]

/-- **What every cut of `top_layers` keeps**: the frame, `MFix2`, `n_lanes` at `G + 200`, the codeword's block at
`p`, the constants. -/
structure TQ0 (SX : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  fx : Fx2 SX m d
  mf : MFix2 m d.dmem
  nl : fw m d.dmem 200 = BitVec.ofNat 64 (argsOf m).rw
  cb : CwB m d.dmem p

/-- `TQ0` and `top_layers`' constants, `split > log_inv_rate`. -/
structure TQ (SX : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop extends TQ0 SX m p d where
  tt : WordsAt d.dmem (B0 m) (tT m)
  sl : (argsOf m).lir < (argsOf m).split

/-- **`TQ` and the runs' block** at `q`: allocated in this run, apart from the codeword's, the leaves and the rows. -/
structure TB (SX : Nat) (m : MachineData) (p q : BitVec 64) (d : MachineData) : Prop extends TQ SX m p d where
  rc0 : 0 < (argsOf m).rc
  qb : Blk m.dmem d.dmem q (16 * (argsOf m).rc)
  qp : Apart q (16 * (argsOf m).rc) p (32768 * (argsOf m).items)
  qL : Apart q (16 * (argsOf m).rc) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld)
  qR : (fw m d.dmem 112).toNat ≠ 0 → Apart q (16 * (argsOf m).rc) (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat)

/-- The codeword's words at `p`. -/
def CwP (m : MachineData) (p : BitVec 64) (d : DataMem) (f : Nat → BitVec 64) : Prop :=
  ∀ w < (argsOf m).cwLen, word d (p + BitVec.ofNat 64 (8 * w)) = f w

/-- The slabs' block at `sb`: allocated in this run, apart from the codeword's, the runs', the leaves and the rows. -/
structure SB (m : MachineData) (p q sb : BitVec 64) (d : DataMem) : Prop where
  bk : Blk m.dmem d sb (24 * 2 ^ (argsOf m).tg)
  sp : Apart sb (24 * 2 ^ (argsOf m).tg) p (32768 * (argsOf m).items)
  sq : Apart sb (24 * 2 ^ (argsOf m).tg) q (16 * (argsOf m).rc)
  sL : Apart sb (24 * 2 ^ (argsOf m).tg) (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  sR : (fw m d 112).toNat ≠ 0 → Apart sb (24 * 2 ^ (argsOf m).tg) (fw m d 120) (8 * (fw m d 112).toNat)

/-- The registers every block-loop cut keeps: the codeword's block, the items, the codeword's length. -/
structure RK (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  r15 : d.regs.get64 .r15 = p
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).items
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen

/-- **Back from the runs' `__rust_alloc`**: the block at RAX = `q`. -/
structure V368 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 368)
  tb : TB SX m p q st.data
  rsp : rspOf st.data = G m
  cw : CwP m p st.data.dmem (argsOf m).cw0
  rk : RK m p st.data
  rax : st.data.regs.get64 .rax = q
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (argsOf m).rc
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- What the block loop's cuts share: `TB`, the codeword `cw0`, block `b`'s frame words, `len` runs pushed. -/
structure LB (SX : Nat) (m : MachineData) (p q : BitVec 64) (b len : Nat) (d : MachineData) : Prop where
  tb : TB SX m p q d
  rsp : rspOf d = G m
  cw : CwP m p d.dmem (argsOf m).cw0
  lt : b < (argsOf m).nb
  tl : WordsAt d.dmem (B0 m) (tL m p q b)
  ln : fw m d.dmem 32 = BitVec.ofNat 64 len
  runs : RunsAt (argsOf m) p q len d.dmem

/-- **Block `b`'s head** (`.LWhir_commit_words_41efdcb8_43`). -/
structure B626 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 626)
  lb : LB SX m p q b (b * (argsOf m).nr * 2 ^ (argsOf m).tg) st.data
  rk : RK m p st.data
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (2 ^ (argsOf m).tg)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 384307168202282325
  r8 : st.data.regs.get64 .r8 = q
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b * (argsOf m).nr * 2 ^ (argsOf m).tg)

/-- **Back from the slabs' `__rust_alloc`**: their block at RAX = `sb`. -/
structure S636 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 636)
  lb : LB SX m p q b (b * (argsOf m).nr * 2 ^ (argsOf m).tg) st.data
  rk : RK m p st.data
  sk : SB m p q sb st.data.dmem
  rax : st.data.regs.get64 .rax = sb
  rbx : st.data.regs.get64 .rbx = q
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (argsOf m).run
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b * (argsOf m).nr * 2 ^ (argsOf m).tg)

/-- **The slabs' fill loop at slab `i`** (`.LWhir_commit_words_41efdcb8_50`): slabs `< i` stored. -/
structure F657 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 657)
  lb : LB SX m p q b (b * (argsOf m).nr * 2 ^ (argsOf m).tg) st.data
  rk : RK m p st.data
  sk : SB m p q sb st.data.dmem
  lt : i < 2 ^ (argsOf m).tg
  w224 : fw m st.data.dmem 224 = BitVec.ofNat 64 (2 ^ (argsOf m).tg)
  sl : Slots (argsOf m) p sb b i (fun _ => 0) st.data.dmem
  rax : st.data.regs.get64 .rax = sb
  r8 : st.data.regs.get64 .r8 = q
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (argsOf m).run
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b * (argsOf m).nr * 2 ^ (argsOf m).tg)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 ((argsOf m).blk - i * (argsOf m).slab)
  r10 : st.data.regs.get64 .r10 = sb + BitVec.ofNat 64 (24 * i + 16)
  rcx : st.data.regs.get64 .rcx = p + BitVec.ofNat 64 (8 * (b * (argsOf m).blk + i * (argsOf m).slab))
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).slab
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (8 * (argsOf m).slab)

/-- What the run loop's cuts share: `LB`, the slabs, the block's frame words. -/
structure LN (SX : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (len : Nat)
    (d : MachineData) : Prop where
  lb : LB SX m p q b len d
  sk : SB m p q sb d.dmem
  tn : WordsAt d.dmem (B0 m) (tN m p)

/-- **Run `u`'s head** (`.LWhir_commit_words_41efdcb8_58`): every slab past `u` runs. -/
structure N678 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (u : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 678)
  ln : LN SX m p q b sb ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg) st.data
  lt : u < (argsOf m).nr
  sl : Slots (argsOf m) p sb b (2 ^ (argsOf m).tg) (fun _ => u) st.data.dmem
  rax : st.data.regs.get64 .rax = sb
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (2 ^ (argsOf m).tg)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 u
  r8 : st.data.regs.get64 .r8 = q
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg)

/-- **Slab `s` of run `u`** (`.LWhir_commit_words_41efdcb8_60`): slabs `< s` past `u + 1` runs. -/
structure P686 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (u s : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 686)
  ln : LN SX m p q b sb ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) st.data
  lt : u < (argsOf m).nr
  ls : s < 2 ^ (argsOf m).tg
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 u
  sl : Slots (argsOf m) p sb b (2 ^ (argsOf m).tg) (fun s' => if s' < s then u + 1 else u) st.data.dmem
  rax : st.data.regs.get64 .rax = sb
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)
  r8 : st.data.regs.get64 .r8 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * s)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) + 8)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s)

/-- **Run `u` pushed** (`.LWhir_commit_words_41efdcb8_57`). -/
structure Q718 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (sb : BitVec 64) (u : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 718)
  ln : LN SX m p q b sb ((b * (argsOf m).nr + u + 1) * 2 ^ (argsOf m).tg) st.data
  lt : u < (argsOf m).nr
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 u
  sl : Slots (argsOf m) p sb b (2 ^ (argsOf m).tg) (fun _ => u + 1) st.data.dmem
  rax : st.data.regs.get64 .rax = sb
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)
  r8 : st.data.regs.get64 .r8 = q
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((b * (argsOf m).nr + u + 1) * 2 ^ (argsOf m).tg)

/-- **Back from the slabs' `free`**: block `b`'s runs pushed. -/
structure V730 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 730)
  lb : LB SX m p q b ((b + 1) * (argsOf m).nr * 2 ^ (argsOf m).tg) st.data
  tn : WordsAt st.data.dmem (B0 m) (tN m p)
  rbx : st.data.regs.get64 .rbx = q
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((b + 1) * (argsOf m).nr * 2 ^ (argsOf m).tg)

/-- **Every run pushed** (`.LWhir_commit_words_41efdcb8_54`). -/
structure X392 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 392)
  tb : TB SX m p q st.data
  rsp : rspOf st.data = G m
  cw : CwP m p st.data.dmem (argsOf m).cw0
  runs : RunsAt (argsOf m) p q (argsOf m).rc st.data.dmem
  rk : RK m p st.data
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (argsOf m).rc
  r8 : st.data.regs.get64 .r8 = q
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (argsOf m).rc

/-- **Back from `dispatch`**: the codeword `cwT`. -/
structure D413 (SX k : Nat) (m : MachineData) (p q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 413)
  tb : TB SX m p q st.data
  rsp : rspOf st.data = G m
  cw : CwP m p st.data.dmem (argsOf m).cwT
  rk : RK m p st.data
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (argsOf m).rc
  r14 : st.data.regs.get64 .r14 = q
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-! ## The steps -/

def TopA (SX k : Nat) : Prop := ∀ m, Pre SX m → ∀ st, T328 SX k m st →
  Eventually stepX (fun st' => ∃ q, V368 SX k m (st.data.regs.get64 .r15) q st') st
def TopB (SX k : Nat) : Prop := ∀ m p q, Pre SX m → ∀ st, V368 SX k m p q st → Eventually stepX (B626 SX k m p q 0) st
def TopC (SX k : Nat) : Prop := ∀ m p q b, Pre SX m → ∀ st, B626 SX k m p q b st →
  Eventually stepX (fun st' => ∃ sb, S636 SX k m p q b sb st') st
def TopD (SX k : Nat) : Prop := ∀ m p q b sb, Pre SX m → ∀ st, S636 SX k m p q b sb st →
  Eventually stepX (F657 SX k m p q b sb 0) st
def TopE (SX k : Nat) : Prop := ∀ m p q b sb i, Pre SX m → ∀ st, F657 SX k m p q b sb i st →
  Eventually stepX (fun st' => F657 SX k m p q b sb (i + 1) st' ∨ N678 SX k m p q b sb 0 st') st
def TopF (SX k : Nat) : Prop := ∀ m p q b sb u, Pre SX m → ∀ st, N678 SX k m p q b sb u st →
  Eventually stepX (P686 SX k m p q b sb u 0) st
def TopG (SX k : Nat) : Prop := ∀ m p q b sb u s, Pre SX m → ∀ st, P686 SX k m p q b sb u s st →
  Eventually stepX (fun st' => P686 SX k m p q b sb u (s + 1) st' ∨ Q718 SX k m p q b sb u st') st
def TopH (SX k : Nat) : Prop := ∀ m p q b sb u, Pre SX m → ∀ st, Q718 SX k m p q b sb u st →
  Eventually stepX (fun st' => N678 SX k m p q b sb (u + 1) st' ∨ V730 SX k m p q b st') st
def TopI (SX k : Nat) : Prop := ∀ m p q b, Pre SX m → ∀ st, V730 SX k m p q b st →
  Eventually stepX (fun st' => B626 SX k m p q (b + 1) st' ∨ X392 SX k m p q st') st
def TopJ (SX k : Nat) : Prop := ∀ m p q, Pre SX m → ∀ st, X392 SX k m p q st → Eventually stepX (D413 SX k m p q) st
def TopK (SX k : Nat) : Prop := ∀ m p q, Pre SX m → ∀ st, D413 SX k m p q st → Eventually stepX (L421 SX k m) st

/-! ## The loops -/

section
variable {SX k : Nat} {m : MachineData} {p q : BitVec 64}

theorem loopE (he : TopE SX k) (hpre : Pre SX m) {b : Nat} {sb : BitVec 64} :
    ∀ n i st, 2 ^ (argsOf m).tg - i = n → F657 SX k m p q b sb i st →
      Eventually stepX (N678 SX k m p q b sb 0) st := by
  intro n
  induction n with
  | zero => intro i st hn h; exact absurd h.lt (by omega)
  | succ n ih =>
    intro i st hn h
    refine (he m p q b sb i hpre st h).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (i + 1) s1 (by omega) h1
    · exact .done _ h1

theorem loopG (hg : TopG SX k) (hpre : Pre SX m) {b : Nat} {sb : BitVec 64} {u : Nat} :
    ∀ n s st, 2 ^ (argsOf m).tg - s = n → P686 SX k m p q b sb u s st →
      Eventually stepX (Q718 SX k m p q b sb u) st := by
  intro n
  induction n with
  | zero => intro s st hn h; exact absurd h.ls (by omega)
  | succ n ih =>
    intro s st hn h
    refine (hg m p q b sb u s hpre st h).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (s + 1) s1 (by omega) h1
    · exact .done _ h1

theorem loopN (hf : TopF SX k) (hg : TopG SX k) (hh : TopH SX k) (hpre : Pre SX m) {b : Nat} {sb : BitVec 64} :
    ∀ n u st, (argsOf m).nr - u = n → N678 SX k m p q b sb u st →
      Eventually stepX (V730 SX k m p q b) st := by
  intro n
  induction n with
  | zero => intro u st hn h; exact absurd h.lt (by omega)
  | succ n ih =>
    intro u st hn h
    refine (hf m p q b sb u hpre st h).bind fun s1 h1 => ?_
    refine (loopG hg hpre _ 0 s1 rfl h1).bind fun s2 h2 => ?_
    refine (hh m p q b sb u hpre s2 h2).bind fun s3 h3 => ?_
    rcases h3 with h3 | h3
    · exact ih (u + 1) s3 (by omega) h3
    · exact .done _ h3

theorem loopB (hc : TopC SX k) (hd : TopD SX k) (he : TopE SX k) (hf : TopF SX k) (hg : TopG SX k)
    (hh : TopH SX k) (hi : TopI SX k) (hpre : Pre SX m) :
    ∀ n b st, (argsOf m).nb - b = n → B626 SX k m p q b st → Eventually stepX (X392 SX k m p q) st := by
  intro n
  induction n with
  | zero => intro b st hn h; exact absurd h.lb.lt (by omega)
  | succ n ih =>
    intro b st hn h
    refine (hc m p q b hpre st h).bind fun s1 ⟨sb, h1⟩ => ?_
    refine (hd m p q b sb hpre s1 h1).bind fun s2 h2 => ?_
    refine (loopE he hpre _ 0 s2 rfl h2).bind fun s3 h3 => ?_
    refine (loopN hf hg hh hpre _ 0 s3 rfl h3).bind fun s4 h4 => ?_
    refine (hi m p q b hpre s4 h4).bind fun s5 h5 => ?_
    rcases h5 with h5 | h5
    · exact ih (b + 1) s5 (by have := h5.lb.lt; omega) h5
    · exact .done _ h5

end

/-- **`TopOk` from the steps.** -/
theorem top_of {SX k : Nat} (ha : TopA SX k) (hb : TopB SX k) (hc : TopC SX k) (hd : TopD SX k)
    (he : TopE SX k) (hf : TopF SX k) (hg : TopG SX k) (hh : TopH SX k) (hi : TopI SX k) (hj : TopJ SX k)
    (hk : TopK SX k) : TopOk SX k :=
  fun m hpre st hT => (ha m hpre st hT).bind fun s1 ⟨q, h1⟩ =>
    (hb m _ q hpre s1 h1).bind fun s2 h2 =>
      (loopB hc hd he hf hg hh hi hpre _ 0 s2 rfl h2).bind fun s3 h3 =>
        (hj m _ q hpre s3 h3).bind fun s4 h4 => hk m _ q hpre s4 h4

end

end

end X86.Pilot.WhirCommit
