module

public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTWF
public import X86.Pilot.NC35FinRingKit

/-!
# `Terms::project`'s pool task (`New_call_35`): the fold's cuts and values

The fold (`ring.fold(words)`, 537 to 567) cut at its outer loop's head (542, `L542 i`: the words of the first `i`
output elements stored at frame 1696) and past its last turn (562, `L562`). A turn's word as the walk builds it
(`foldF`) is `foldW`'s (`foldF_eval`, `foldW_eq`): the table index is the column byte times 16 (`idx_val`, `load1`).
-/

namespace X86.Pilot.NC35TurnRingTFD

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTM X86.Pilot.NC35TurnRingTW X86.Pilot.NC35TurnRingTWF
open X86.Pilot.FieldDot (xs)
open X86.Pilot.NC35FinRingKit (InWin)

@[expose] public section

/-- The table index of a byte: `16` times its value. -/
theorem idx_val (x : BitVec 64) :
    (BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 x) (BitVec.ofNat 64 4)).toNat = 16 * (x.toNat % 256) := by
  have h4 : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, UnOp.apply, low, ext, h4, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Width.bits, Nat.reducePow]
  omega

/-- A one-byte load is the byte. -/
theorem load1 [Labels] (E : Env) (r o : Nat) :
    (E.load r o 1).toNat = (VecBytes.memByte E.mem0 (E.base r + BitVec.ofNat 64 o)).toNat := by
  unfold Env.load VecBytes.memByte
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, VecBytes.intOfBytes, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]
  generalize (E.mem0.get? (E.base r + BitVec.ofNat 64 o)).getD 0 = g
  have e : Nat.ofBytes [g] = g.toNat := by
    show Nat.ofBytes [] * 256 + g.toNat = g.toNat
    simp [Nat.ofBytes]
  rw [e, Nat.mod_eq_of_lt (by have := UInt8.toNat_lt g; omega)]
  rfl

theorem bsum_lt8 (f : Nat → Bool) : ∀ n, bsum f n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have := bsum_lt8 f n
    unfold bsum
    rw [Nat.pow_succ]
    split <;> omega

theorem colByte_lt (w : Nat → BitVec 64) (n j : Nat) : colByte w n j < 256 := bsum_lt8 _ 8

/-- **A turn's word** as the walk builds it, the `XOR` of the tables' entries at the column bytes. -/
theorem foldF_eval [Labels] {E : Env} {d : DataMem} {tb : BitVec 64} {w : Nat → BitVec 64} {i c : Nat}
    (hb : ∀ j < 8, (E.load 0 (4800 + 64 * j + i) 1).toNat = colByte w i j)
    (ht : ∀ j < 8, ∀ x < 256, E.load 1 (4096 * j + 8 * c + 16 * x) 8 =
      word d (tb + BitVec.ofNat 64 (4096 * j + 16 * x + 8 * c))) :
    ∀ n ≤ 8, (foldF i c n).eval E = xs n fun j => word d (tb + BitVec.ofNat 64 (4096 * j + 16 * colByte w i j + 8 * c))
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := foldF_eval hb ht n (by omega)
    have hx : ((idxS (4800 + 64 * n + i)).eval E).toNat = 16 * colByte w i n := by
      rw [show (idxS (4800 + 64 * n + i)).eval E = BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32
        (E.load 0 (4800 + 64 * n + i) 1)) (BitVec.ofNat 64 4) from rfl, idx_val, hb n (by omega),
        Nat.mod_eq_of_lt (colByte_lt w i n)]
    show BinOp.apply .xor .W64 ((foldF i c n).eval E)
      (E.load 1 (4096 * n + 8 * c + ((idxS (4800 + 64 * n + i)).eval E).toNat) 8) = _
    rw [ih, hx, ht n (by omega) _ (colByte_lt w i n)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

/-- `foldW`'s word `2 i + c`. -/
theorem foldW_eq (d : DataMem) (tb : BitVec 64) (w : Nat → BitVec 64) {i c : Nat} (hc : c < 2) :
    foldW d tb w (2 * i + c) = xs 8 fun j => word d (tb + BitVec.ofNat 64 (4096 * j + 16 * colByte w i j + 8 * c)) := by
  unfold foldW
  rw [show (2 * i + c) / 2 = i by omega, show (2 * i + c) % 2 = c by omega]

variable [AllocModel]

/-- A column byte through a change of frame windows below it. -/
theorem col_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (InWin m lim)) (hl : ∀ w ∈ lim, w.2 ≤ 4768) {j n : Nat} (hj : j < 8) (hn : n < 64) :
    VecBytes.memByte d' (G m + BitVec.ofNat 64 (4768 + 64 * j + n)) =
      VecBytes.memByte d (G m + BitVec.ofNat 64 (4768 + 64 * j + n)) := by
  have e := g_add hpre (o := 4768 + 64 * j + n) (by omega_only [hj, hn])
  unfold VecBytes.memByte
  rw [hf _ fun hx => ?_]
  rcases hx.2 with ⟨w, hw', _, c, _⟩ | c
  · have := hl w hw'
    rw [e] at c
    omega_only [c, this]
  · rw [e] at c; omega_only [c]

variable [XHostV]

/-- **The fold's outer loop head** (542) at turn `i`: RAX the tables, RCX column byte `i`, RDX `16 i`; the words of
the first `i` elements at frame 1696. -/
structure L542 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 542)
  rg : Rg m t h d0 A b st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 h
  r13 : st.data.regs.get64 .r13 = runA A b
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)
  col : ∀ j < 8, ∀ n < 64, (VecBytes.memByte st.data.dmem (G m + BitVec.ofNat 64 (4768 + 64 * j + n))).toNat =
    colByte (blk m t h) n j
  lt : i < 64
  rax : st.data.regs.get64 .rax = tbP m b
  rcx : st.data.regs.get64 .rcx = G m + BitVec.ofNat 64 (4768 + i)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (16 * i)
  done : ∀ i' < i, ∀ c < 2, fwd m st.data.dmem (1696 + 16 * i' + 8 * c) =
    foldW m.dmem (tbP m b) (blk m t h) (2 * i' + c)

/-- **Past the fold's last turn** (562): the fold's 128 words at frame 1696. -/
structure L562 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 562)
  rg : Rg m t h d0 A b st
  r13 : st.data.regs.get64 .r13 = runA A b
  nz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)
  untag : ((pr m t h b).run b).tag = false
  ps : PsMem m t st.data.dmem A (prm m t h b)
  done : ∀ i' < 64, ∀ c < 2, fwd m st.data.dmem (1696 + 16 * i' + 8 * c) =
    foldW m.dmem (tbP m b) (blk m t h) (2 * i' + c)

end

end X86.Pilot.NC35TurnRingTFD
