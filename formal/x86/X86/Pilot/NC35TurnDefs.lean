module

public import X86.Pilot.NC35Body

/-!
# `Terms::project`'s pool task (`New_call_35`): the `h` loop's turn, its cuts

One turn of the `h` loop (`NC35Body.HTurnOk`, 134 to 134 or 600) is cut at the block built (`B234`), `feed`'s prefix
done (`F262`: the equality with `last`, `end_run`, `last = Some(words)`), the patterns' loop head (`L284`, `.75`), its
exit (`A457`), the rings' loop head (`L471`, `.90`) and the turn's end (`A592`). The model's state at each cut:
`st0` the head's, `st1` after `feed`'s prefix, `pq p` after `p` patterns, `pr b` after every pattern and `b` rings;
`pr (rgN m)` is the next head's (`pr_all`). Frame offsets from `G m` (RSP).
-/

namespace X86.Pilot.NC35TurnDefs

open X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

section
variable [XHostV]

/-! ## The model's states inside a turn -/

/-- The head's state at block `h`. -/
def st0 (m : MachineData) (t h : Nat) : PSt := psAt m t (h - bS m t)

/-- The block equals `last`. -/
def sm (m : MachineData) (t h : Nat) : Bool := (st0 m t h).same (blk m t h)

/-- After `feed`'s prefix: unless the block equals `last`, `end_run` and `last = Some(words)`. -/
def st1 (m : MachineData) (t h : Nat) : PSt :=
  if sm m t h then st0 m t h else { (st0 m t h).endRuns m with last := some (blk m t h) }

/-- `q` after the first `p` patterns' turns. -/
def qP (m : MachineData) (t h p : Nat) : Nat → BitVec 64 :=
  (List.range p).foldl (qStep m t h (blk m t h) (sm m t h)) (st1 m t h).q

/-- The state after `p` patterns. -/
def pq (m : MachineData) (t h p : Nat) : PSt := { st1 m t h with q := qP m t h p }

/-- The state after every pattern and `b` rings. -/
def pr (m : MachineData) (t h b : Nat) : PSt :=
  { st1 m t h with
    q := qP m t h (paN m)
    run := fun r => if r < b ∧ r < rgN m then rStep m h (blk m t h) r ((st1 m t h).run r) else (st1 m t h).run r }

/-- **The turn's state is the next head's.** -/
theorem pr_all {m : MachineData} {t h : Nat} (hh : bS m t ≤ h) : pr m t h (rgN m) = psAt m t (h + 1 - bS m t) := by
  have e : h + 1 - bS m t = (h - bS m t) + 1 := by omega
  have e2 : bS m t + (h - bS m t) = h := by omega
  rw [e]
  show _ = PSt.feed m t (bS m t + (h - bS m t)) (blk m t (bS m t + (h - bS m t))) (psAt m t (h - bS m t))
  rw [e2]
  unfold pr qP st1 sm st0 PSt.feed
  simp only [and_self]

/-- After the prefix, `last` is the block. -/
theorem st1_last {m : MachineData} {t h : Nat} {l : Nat → BitVec 64} (hl : (st1 m t h).last = some l) :
    ∀ x < 64, l x = blk m t h x := by
  intro x hx
  unfold st1 at hl
  cases hs : sm m t h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hl
    rw [← hl]
  · simp only [hs, ↓reduceIte] at hl
    unfold sm PSt.same at hs
    rw [hl] at hs
    exact beq_iff_eq.mp (List.all_eq_true.mp hs x (List.mem_range.mpr hx))

theorem pr_last {m : MachineData} {t h b : Nat} : (pr m t h b).last = (st1 m t h).last := rfl

/-! ## The constant vectors `transpose_bits` keeps in YMM4 to YMM7 -/

/-- Four 64-bit lanes, zero above. -/
def v4 (a b c d : BitVec 64) : BitVec 512 := ((d ++ c) ++ (b ++ a)).zeroExtend 512

def vc4 : BitVec 512 := v4 0x0109010900080008#64 0x030B030B020A020A#64 0x0109010900080008#64 0x030B030B020A020A#64
def vc5 : BitVec 512 := v4 0x050D050D040C040C#64 0x070F070F060E060E#64 0x050D050D040C040C#64 0x070F070F060E060E#64
def vc6 : BitVec 512 := v4 0x0000000400000000#64 0x0000000500000001#64 0x0000000600000002#64 0x0000000700000003#64
def vc7 : BitVec 512 := v4 0x8040201008040201#64 0x8040201008040201#64 0x8040201008040201#64 0x8040201008040201#64

/-- YMM4 to YMM7 hold `transpose_bits`' constants (`vbroadcasti128`, `vpmovsxbd`, `vpbroadcastq` of `k4L` to `k7L`),
R11 `G + 192`. -/
structure VK (m : MachineData) (st : MachineState) : Prop where
  v4 : st.data.zmms.get512 .mm4 = vc4
  v5 : st.data.zmms.get512 .mm5 = vc5
  v6 : st.data.zmms.get512 .mm6 = vc6
  v7 : st.data.zmms.get512 .mm7 = vc7
  r11 : st.data.regs.get64 .r11 = G m + BitVec.ofNat 64 192

end

/-! ## The cuts -/

section
variable [XHostV] [AllocModel]

/-- What every cut of the turn keeps: `Body`, the block `h` in range, R12 `h`, `last`'s tag in the `Projection` zero. -/
structure Tk (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  bd : Body m t d0 A st
  lo : bS m t ≤ h
  hi : h < bE m t
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  w592 : fwd m st.data.dmem 592 = 0

/-- **The block built** (234): `words` (frame 1184) the block's, R8's copy at 256 (its bit 0 whether a block was fed),
the head's state. -/
structure B234 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 234)
  tk : Tk m t h d0 A st
  w256 : BinOp.apply .and .W8 (wordN st.data.dmem (G m + BitVec.ofNat 64 256) 1) (BitVec.ofNat 64 1) =
    if bS m t < h then 1 else 0
  w168 : fwd m st.data.dmem 168 = BitVec.ofNat 64 (if bS m t < h then 1 else 0)
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  ps : PsMem m t st.data.dmem A (st0 m t h)
  last : ∀ l, (st0 m t h).last = some l → ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = l x

/-- What every cut after `feed`'s prefix keeps: the equality's flag at 44, frame 168 one, `words` and `last` (600)
the block. -/
structure Fd (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  tk : Tk m t h d0 A st
  b44 : st.data.dmem.get? (G m + BitVec.ofNat 64 44) = some (if sm m t h then 1 else 0)
  w168 : fwd m st.data.dmem 168 = 1
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  wl : ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = blk m t h x

/-- **`feed`'s prefix done** (262). -/
structure F262 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  fd : Fd m t h d0 A st
  ps : PsMem m t st.data.dmem A (pq m t h 0)

/-- **The patterns' loop head** (284) at pattern `p`: RBX its address, RAX `p`, R10 the patterns' end (also at 384),
R14 `h - 1` (also at 376), `h - start` at 392, `h` at 176. -/
structure L284 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 284)
  fd : Fd m t h d0 A st
  vk : VK m st
  lt : p < paN m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 p
  rbx : st.data.regs.get64 .rbx = pat m p
  r10 : st.data.regs.get64 .r10 = pat m (paN m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1
  w384 : fwd m st.data.dmem 384 = pat m (paN m)
  w392 : fwd m st.data.dmem 392 = BitVec.ofNat 64 (h - bS m t)
  w376 : fwd m st.data.dmem 376 = BitVec.ofNat 64 h - 1
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 h
  ps : PsMem m t st.data.dmem A (pq m t h p)

/-- **The patterns done** (457). -/
structure A457 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 457)
  fd : Fd m t h d0 A st
  vk : VK m st
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 h
  ps : PsMem m t st.data.dmem A (pr m t h 0)

/-- **The rings' loop head** (471) at ring `b`: RBX `b`, R8 the rings' count (also at 96), R9 the rings (also at
128), RDI the runs, RSI the rings' count. -/
structure L471 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 471)
  fd : Fd m t h d0 A st
  vk : VK m st
  lt : b < rgN m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b
  r8 : st.data.regs.get64 .r8 = ew m (tmP m) 64
  r9 : st.data.regs.get64 .r9 = rgP m
  rdi : st.data.regs.get64 .rdi = A.rp
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 64
  w96 : fwd m st.data.dmem 96 = ew m (tmP m) 64
  w128 : fwd m st.data.dmem 128 = rgP m
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 h
  ps : PsMem m t st.data.dmem A (pr m t h b)

/-- **The turn's end** (592): RDI the runs, RSI the rings' count, the state after `feed`. -/
structure A592 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 592)
  fd : Fd m t h d0 A st
  rdi : st.data.regs.get64 .rdi = A.rp
  rsi : st.data.regs.get64 .rsi = ew m (tmP m) 64
  ps : PsMem m t st.data.dmem A (pr m t h (rgN m))

/-! ## The turn's parts -/

/-- `sequences.block` (134 to 234). -/
def BlkOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, At134 k m t h d0 A st → Eventually (stepX) (B234 k m t h d0 A) st

/-- `feed`'s prefix (234 to 262): the equality with `last`, `end_run` and `memcpy` unless equal. -/
def PfxOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, B234 k m t h d0 A st → Eventually (stepX) (F262 k m t h d0 A) st

/-- Into the patterns' loop (262 to 284, or 457 without patterns). -/
def PatInOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, F262 k m t h d0 A st →
    Eventually (stepX) (fun st' => L284 k m t h d0 A 0 st' ∨ A457 k m t h d0 A st') st

/-- A pattern's turn (284 to 284 or 457): `active`, the copy or `dot_block`. -/
def PatTurnOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A p st, L284 k m t h d0 A p st →
    Eventually (stepX) (fun st' => L284 k m t h d0 A (p + 1) st' ∨ A457 k m t h d0 A st') st

/-- Into the rings' loop (457 to 471, or 592 without rings). -/
def RingInOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, A457 k m t h d0 A st →
    Eventually (stepX) (fun st' => L471 k m t h d0 A 0 st' ∨ A592 k m t h d0 A st') st

/-- A ring's turn (471 to 471 or 592): the mass, the transpose and `fold` if the run had none. -/
def RingTurnOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A b st, L471 k m t h d0 A b st →
    Eventually (stepX) (fun st' => L471 k m t h d0 A (b + 1) st' ∨ A592 k m t h d0 A st') st

/-- The turn's end (592 to 134 or 600). -/
def TailOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, A592 k m t h d0 A st →
    Eventually (stepX) (fun st' => At134 k m t (h + 1) d0 A st' ∨ At600 k m t d0 A st') st

end

end

end X86.Pilot.NC35TurnDefs
