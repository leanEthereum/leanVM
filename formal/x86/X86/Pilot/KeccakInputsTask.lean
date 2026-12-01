module

public import X86.Pilot.KeccakInputsWalks
public import X86.Pilot.LanesOfCells
public import X86.Pilot.Memcpy
public import X86.Spec.Frame
public import X86.Sym.ByteChain
public import X86.Sym.Gf2
public meta import X86.Code.F.New_call_8c44fde2
public meta import X86.Sym

/-!
# Pilot: `layout::build`'s keccak input task

The pool task of `parallel::map_collect(keccak_rows.len(), |i| ...)` in `layout::build`
(`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`) over its range `s..e`: row `i`'s `pc` and `fp`, the
instruction `KeccakOp::of(&program.prog[pc])` (tag 5), its 13 input cells `op.cell(fp, c)` read by `Mem::word` (a page
of `2^16` cells, or the unwritten cell past the pages), then `state_of_cells(op.in_odd, ...)` (`lanes_of_cells`, between
two `memcpy`s) into slot `i`. The walks are `X86.Pilot.KeccakInputsWalks`; the table of `KECCAK_CELLS` is read as known
literals (its padding zero).
-/

namespace X86.Pilot.KeccakInputsTask

open X86.Sym X86.Code.F.New_call_8c44fde2 X86.Pilot.KeccakInputsWalks

@[expose] public section

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def rowsOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def lenOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def progOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def memOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def outOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
def pPtr (m : MachineData) : BitVec 64 := word m.dmem (progOf m + BitVec.ofNat 64 8)
def pLen (m : MachineData) : BitVec 64 := word m.dmem (progOf m + BitVec.ofNat 64 16)
def mPtr (m : MachineData) : BitVec 64 := word m.dmem (memOf m + BitVec.ofNat 64 8)
def mLen (m : MachineData) : BitVec 64 := word m.dmem (memOf m + BitVec.ofNat 64 16)
/-- Row `i` (116 bytes a row). -/
def rowA (m : MachineData) (i : Nat) : BitVec 64 := rowsOf m + BitVec.ofNat 64 (116 * i)
def pcOf (m : MachineData) (i : Nat) : Nat := (wordN m.dmem (rowA m i) 4).toNat
def fpOf (m : MachineData) (i : Nat) : BitVec 64 := wordN m.dmem (rowA m i + BitVec.ofNat 64 4) 4
/-- The instruction at `pc` (40 bytes an instruction). -/
def insA (m : MachineData) (i : Nat) : BitVec 64 := pPtr m + BitVec.ofNat 64 (40 * pcOf m i)
def byteAt (d : DataMem) (a : BitVec 64) : Nat := ((d.get? a).getD 0).toNat
/-- `op.in_odd`. -/
def oddOf (m : MachineData) (i : Nat) : Nat := byteAt m.dmem (insA m i + BitVec.ofNat 64 2)
/-- `op.offsets[k]`. -/
def opW (m : MachineData) (i k : Nat) : BitVec 64 := wordN m.dmem (insA m i + BitVec.ofNat 64 (4 + 4 * k)) 4
/-- `op.cell(fp, c)`, 32-bit wrapping. -/
def cellA (m : MachineData) (i c : Nat) : Nat := ((fpOf m i).toNat + kcOff c + (opW m i (kcIdx c)).toNat) % 2 ^ 32
def pageA (m : MachineData) (p : Nat) : BitVec 64 := mPtr m + BitVec.ofNat 64 (24 * p)

section
variable [XHostV]

/-- The unwritten cell. -/
def zAddr : BitVec 64 := (Labels.label zL).toBitVec
def tAddr : BitVec 64 := (Labels.label tL).toBitVec

/-- Where `Mem::word` reads cell `c` of item `i`: its page's cell, or the unwritten cell past the pages. -/
def srcOf (m : MachineData) (i c : Nat) : BitVec 64 :=
  if cellA m i c / 2 ^ 16 < (mLen m).toNat then
    word m.dmem (pageA m (cellA m i c / 2 ^ 16) + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * (cellA m i c % 2 ^ 16))
  else zAddr

/-- Lane `l` of item `i`'s state: the limb `CELL_LANES[in_odd]` places it in, else zero. -/
def laneOut (m : MachineData) (i l : Nat) : BitVec 64 :=
  match LanesOfCells.laneSrc (oddOf m i == 1) l with
  | some o => word m.dmem (srcOf m i (o / 16) + BitVec.ofNat 64 (o % 16))
  | none => 0

/-- The frame, from memcpy's red zone to the return address. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 584
def outR (m : MachineData) : BitVec 64 := outOf m + BitVec.ofNat 64 (200 * sOf m)
def outN (m : MachineData) : Nat := 200 * (eOf m - sOf m)

/-- A page `Mem::word` reads: its header, and the cell's offset within it. -/
structure PageOk (m : MachineData) (p w : Nat) : Prop where
  hMap : Mapped m.dmem (pageA m p) 24
  hNw : NoWrap (pageA m p) 24
  hK : Apart (pageA m p) 24 (G m) 592
  hO : Apart (pageA m p) 24 (outR m) (outN m)
  wLt : w < (word m.dmem (pageA m p + BitVec.ofNat 64 16)).toNat

/-- Cell `c` of item `i`: its page when it has one; the 16 bytes read. -/
structure CellOk (m : MachineData) (i c : Nat) : Prop where
  pg : cellA m i c / 2 ^ 16 < (mLen m).toNat → PageOk m (cellA m i c / 2 ^ 16) (cellA m i c % 2 ^ 16)
  sMap : Mapped m.dmem (srcOf m i c) 16
  sNw : NoWrap (srcOf m i c) 16
  sK : Apart (srcOf m i c) 16 (G m) 592
  sO : Apart (srcOf m i c) 16 (outR m) (outN m)

/-- Item `i`: its row and instruction readable and apart, `pc` in the program, a KECCAK instruction (tag 5), `in_odd` a
Boolean, its cells. -/
structure ItemOk (m : MachineData) (i : Nat) : Prop where
  rMap : Mapped m.dmem (rowA m i) 8
  rNw : NoWrap (rowA m i) 8
  rK : Apart (rowA m i) 8 (G m) 592
  rO : Apart (rowA m i) 8 (outR m) (outN m)
  rP : Apart (rowA m i) 8 (progOf m) 24
  rM : Apart (rowA m i) 8 (memOf m) 24
  pcLt : pcOf m i < (pLen m).toNat
  iMap : Mapped m.dmem (insA m i) 40
  iNw : NoWrap (insA m i) 40
  iK : Apart (insA m i) 40 (G m) 592
  iO : Apart (insA m i) 40 (outR m) (outN m)
  iP : Apart (insA m i) 40 (progOf m) 24
  iM : Apart (insA m i) 40 (memOf m) 24
  iR : Apart (insA m i) 40 (rowA m i) 8
  tag : byteAt m.dmem (insA m i) = 5
  odd : oddOf m i < 2
  cells : ∀ c < 13, CellOk m i c

/-- The precondition: the frame (its 584 bytes and the return address) data memory, aligned as at a call, DF clear; the
closure, the program's and memory's headers, `KECCAK_CELLS`' table, `lanes_of_cells`' table and the range's slots
readable, not wrapping, apart from the frame and the slots; the unwritten cell below `2^32` (the binary moves its
address as a 32-bit immediate); the range within the rows; each item `ItemOk`. -/
structure Pre (m : MachineData) : Prop where
  kLo : 584 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 592
  kNw : NoWrap (G m) 592
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  cK : Apart (clOf m) 40 (G m) 592
  eL : sOf m < eOf m → eOf m ≤ (lenOf m).toNat
  pMap : Mapped m.dmem (progOf m) 24
  pNw : NoWrap (progOf m) 24
  pK : Apart (progOf m) 24 (G m) 592
  pO : Apart (progOf m) 24 (outR m) (outN m)
  pM : Apart (progOf m) 24 (memOf m) 24
  mMap : Mapped m.dmem (memOf m) 24
  mNw : NoWrap (memOf m) 24
  mK : Apart (memOf m) 24 (G m) 592
  mO : Apart (memOf m) 24 (outR m) (outN m)
  tAt : BytesAt m.dmem tAddr tBytes
  tNw : NoWrap tAddr 208
  tK : Apart tAddr 208 (G m) 592
  tO : Apart tAddr 208 (outR m) (outN m)
  lAt : BytesAt m.dmem LanesOfCells.lab LanesOfCells.cellBytes
  lNw : NoWrap LanesOfCells.lab 832
  lK : Apart LanesOfCells.lab 832 (G m) 592
  lO : Apart LanesOfCells.lab 832 (outR m) (outN m)
  zLo : zAddr.toNat < 2 ^ 32
  oMap : Mapped m.dmem (outR m) (outN m)
  oNw : NoWrap (outR m) (outN m)
  oK : Apart (outR m) (outN m) (G m) 592
  items : ∀ i, sOf m ≤ i → i < eOf m → ItemOk m i

/-- The postcondition: slot `i` of the range holds item `i`'s state; nothing else written but the slots and the frame;
the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ l < 25,
    word m'.dmem (outOf m + BitVec.ofNat 64 (200 * i + 8 * l)) = laneOut m i l) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outR m) (outN m) p ∨ InRange (G m) 584 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The loop bound the binary keeps, `max(len, s)`. -/
def maxB (m : MachineData) : BitVec 64 :=
  if (lenOf m).toNat < sOf m ∨ lenOf m = m.regs.get64 .rsi then m.regs.get64 .rsi else lenOf m

def svR : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- What every point of the loop keeps in memory, items `s..i` done. -/
structure Fix (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  out : word d (G m + BitVec.ofNat 64 48) = outOf m
  mem : word d (G m + BitVec.ofNat 64 56) = memOf m
  mx : word d (G m + BitVec.ofNat 64 64) = maxB m
  e : word d (G m + BitVec.ofNat 64 72) = m.regs.get64 .rdx
  sv : ∀ k < 6, word d (G m + BitVec.ofNat 64 (536 + 8 * k)) = m.regs.get64 (svR.getD k .rbx)
  ret : word d (G m + BitVec.ofNat 64 584) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem d (fun p => InRange (outR m) (200 * (i - sOf m)) p ∨ InRange (G m) 584 p)
  done : ∀ j, sOf m ≤ j → j < i → ∀ l < 25,
    word d (outOf m + BitVec.ofNat 64 (200 * j + 8 * l)) = laneOut m j l
  kept : Kept m.dmem d

/-- At the outer head: item `i` next. -/
structure OHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  r11 : st.data.regs.get64 .r11 = rowsOf m
  rbx : st.data.regs.get64 .rbx = progOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  df : st.data.df = m.df
  fix : Fix m i st.data.dmem

omit [XHostV] in
theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 584 = rspOf m := BitVec.sub_add_cancel _ _

theorem g_nat {m : MachineData} (hpre : Pre m) : (G m).toNat + 584 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold G
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The return address, 584 above the frame's base. -/
theorem ret_at {d : MachineData} {R : List (BitVec 64 × Nat)} {S : SState} {st : MachineState} {m : MachineData}
    (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st.data) (hr : R[0]? = some (G m, 592))
    (hmap : Mapped d.dmem (G m) 592) (hret : word d.dmem (G m + BitVec.ofNat 64 584) = word m.dmem (rspOf m))
    (hsp : S.reg .rsp = some (.ptr 0 592))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 584 8).eval (Env.ofMachine d R (fun _ => 0) 0))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · rw [hpc, show (Sym.load 0 584 8).eval (Env.ofMachine d R (fun _ => 0) 0) =
      (Env.ofMachine d R (fun _ => 0) 0).load 0 584 8 from rfl, load_eq hr hmap (by decide), hret]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    refine (eval_ptr (env := Env.ofMachine d R (fun _ => 0) 0) (sz := 592) hr 592).trans ?_
    rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHostV] in
/-- The bytes of a word whose value is known (`DaDigestModel.byte_of_word`). -/
theorem byte_of_word {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) {i : Nat} (hi : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).getD 0 = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [word_eq hm] at h
  have hv := congrArg BitVec.toNat h
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at hv
  simp only [List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat] at hv
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul] <;> omega

omit [XHostV] in
/-- Two mapped narrow loads with the same bytes. -/
theorem wordN_of_bytes {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (hm : Mapped d a n) (hm' : Mapped d' a' n)
    (h : ∀ j < n, (d'.get? (a' + BitVec.ofNat 64 j)).getD 0 = (d.get? (a + BitVec.ofNat 64 j)).getD 0) :
    wordN d' a' n = wordN d a n := by
  have g : ∀ (e : DataMem) (b : BitVec 64), Mapped e b n →
      ∀ j < n, e.get? (b + BitVec.ofNat 64 j) = some ((e.get? (b + BitVec.ofNat 64 j)).getD 0) := fun e b hb j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb j hj)
    rw [hy]
    rfl
  unfold wordN
  rw [loadInt_of_get? _ _ n _ (g d' a' hm'), loadInt_of_get? _ _ n _ (g d a hm),
    List.map_congr_left fun j hj => h j (List.mem_range.mp hj)]

/-- Data the loop reads keeps its bytes: apart from the frame and the slots. -/
theorem keep_of {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (outR m) (200 * (i - sOf m)) p ∨ InRange (G m) 584 p))
    {a : BitVec 64} {n : Nat} (hK : Apart a n (G m) 592) (hO : Apart a n (outR m) (outN m)) (ha : NoWrap a n) :
    ∀ j < n, d.get? (a + BitVec.ofNat 64 j) = m.dmem.get? (a + BitVec.ofNat 64 j) := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  unfold NoWrap at k0 o0 ha
  unfold Apart at hK hO
  have hN : 200 * (i - sOf m) ≤ outN m := by unfold outN; omega
  intro j hj
  exact hf _ fun h => by rcases h with h | h <;> revert h <;> range_omega

/-- At the cell loop's head: item `i`'s cells `0..c` gathered. -/
structure IHead (k : Nat) (m : MachineData) (i c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  ge : sOf m ≤ i
  lt : i < eOf m
  c13 : c < 13
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (8 + 16 * c)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rax : st.data.regs.get64 .rax = fpOf m i
  rcx : st.data.regs.get64 .rcx = mPtr m
  rdx : st.data.regs.get64 .rdx = mLen m
  r11 : st.data.regs.get64 .r11 = rowsOf m
  rbx : st.data.regs.get64 .rbx = progOf m
  r14 : low .W8 (st.data.regs.get64 .r14) = low .W8 (BitVec.ofNat 64 (oddOf m i))
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (i + 1)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  df : st.data.df = m.df
  ops : ∀ q < 7, wordN st.data.dmem (G m + BitVec.ofNat 64 (84 + 4 * q)) 4 = opW m i q
  buf : ∀ c' < c, word st.data.dmem (G m + BitVec.ofNat 64 (328 + 16 * c')) = word m.dmem (srcOf m i c') ∧
    word st.data.dmem (G m + BitVec.ofNat 64 (336 + 16 * c')) = word m.dmem (srcOf m i c' + BitVec.ofNat 64 8)
  fix : Fix m i st.data.dmem

/-- The outer walk's environment: the frame, item `i`'s row, the program's header, the instruction, memory's header. -/
abbrev EO (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(G m, 592), (rowA m i, 8), (progOf m, 24), (insA m i, 40), (memOf m, 24)] (fun _ => 0) 0

/-- Bytes of the frame's free areas: memcpy's zone and call slot below the stored words, the locals past them. -/
def Free (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (G m + BitVec.ofNat 64 80) 456 p ∨ InRange (G m) 48 p

theorem free_hi {m : MachineData} (hpre : Pre m) {a n : Nat} (h1 : 80 ≤ a) (h2 : a + n ≤ 536) {p : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 a) n p) : Free m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact .inl (by revert h; range_omega)

theorem free_lo {m : MachineData} (hpre : Pre m) {a n : Nat} (h2 : a + n ≤ 48) {p : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 a) n p) : Free m p := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact .inr (by revert h; range_omega)

/-- A write in the frame's free areas keeps the loop's memory facts. -/
theorem fix_step {m : MachineData} (hpre : Pre m) {i : Nat} (hie : i ≤ eOf m) {d d' : DataMem} (hF : Fix m i d)
    {R : BitVec 64 → Prop} (hR : ∀ p, R p → Free m p) (hf : SameOutside d d' R) (hk : Kept d d') : Fix m i d' := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at k0 o0
  unfold Apart at oK
  have hw : ∀ o, ((48 ≤ o ∧ o + 8 ≤ 80) ∨ 536 ≤ o) → o + 8 ≤ 592 →
      word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun j hj hRp => by
      rcases hR _ hRp with h | h <;> revert h <;> range_omega
  refine ⟨by rw [hw 48 (by omega) (by omega)]; exact hF.out, by rw [hw 56 (by omega) (by omega)]; exact hF.mem,
    by rw [hw 64 (by omega) (by omega)]; exact hF.mx, by rw [hw 72 (by omega) (by omega)]; exact hF.e,
    fun j hj => by rw [hw _ (by omega) (by omega)]; exact hF.sv j hj,
    by rw [hw 584 (by omega) (by omega)]; exact hF.ret, (hF.frame.trans hf).mono fun p h => ?_,
    fun j h1 h2 l hl => ?_, hF.kept.trans hk⟩
  · rcases h with h | h
    · exact h
    · rcases hR _ h with h | h
      · exact .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by omega))
      · exact .inr (h.mono (by omega))
  · have e1 := hF.done j h1 h2 l hl
    have hN : 200 * (j - sOf m) + 8 * l + 8 ≤ outN m := by unfold outN; omega
    rw [hf.word fun t ht hRp => by
      rw [show outOf m + BitVec.ofNat 64 (200 * j + 8 * l) = outR m + BitVec.ofNat 64 (200 * (j - sOf m) + 8 * l) by
        unfold outR; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at hRp
      rcases hR _ hRp with h | h <;> revert h <;> range_omega]
    exact e1

/-- Past the page test, cell `c`'s page exists. -/
structure At57 (k : Nat) (m : MachineData) (i c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 57)
  hd : IHead k m i c ⟨st.data, Host.addrOf (k + 47)⟩
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (cellA m i c)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (cellA m i c / 2 ^ 16)
  pg : cellA m i c / 2 ^ 16 < (mLen m).toNat

/-- Cell `c`'s 16 bytes at R9. -/
structure At65 (k : Nat) (m : MachineData) (i c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  hd : IHead k m i c ⟨st.data, Host.addrOf (k + 47)⟩
  r9 : st.data.regs.get64 .r9 = srcOf m i c

def headR : List Reg64 := [.rdi, .rsi, .rax, .rcx, .rdx, .r11, .rbx, .r14, .r15, .rsp]

/-- The head's facts carry to a state with the same memory and the head's registers. -/
theorem ihead_of {k : Nat} {m : MachineData} {i c : Nat} {st : MachineState} (hH : IHead k m i c st) {d : MachineData}
    (hr : ∀ q ∈ headR, d.regs.get64 q = st.data.regs.get64 q) (hd : d.dmem = st.data.dmem) (hdf : d.df = st.data.df) :
    IHead k m i c ⟨d, Host.addrOf (k + 47)⟩ := by
  have hsp : rspOf d = rspOf st.data := hr .rsp (by simp [headR])
  refine ⟨rfl, hH.ge, hH.lt, hH.c13, (hr .rdi (by simp [headR])).trans hH.rdi, (hr .rsi (by simp [headR])).trans hH.rsi,
    (hr .rax (by simp [headR])).trans hH.rax, (hr .rcx (by simp [headR])).trans hH.rcx,
    (hr .rdx (by simp [headR])).trans hH.rdx, (hr .r11 (by simp [headR])).trans hH.r11,
    (hr .rbx (by simp [headR])).trans hH.rbx, by rw [hr .r14 (by simp [headR])]; exact hH.r14,
    (hr .r15 (by simp [headR])).trans hH.r15, hsp.trans hH.rsp, hdf.trans hH.df, ?_, ?_, ?_⟩
  · show ∀ q < 7, wordN d.dmem _ 4 = _
    rw [hd]; exact hH.ops
  · show ∀ c' < c, word d.dmem _ = _ ∧ word d.dmem _ = _
    rw [hd]; exact hH.buf
  · show Fix m i d.dmem
    rw [hd]; exact hH.fix

omit [XHostV] in
/-- The binary's 32-bit cell address. -/
theorem r8_val {m : MachineData} {i c : Nat} {x y : BitVec 64} (hx : x = opW m i (kcIdx c)) (hy : y = fpOf m i) :
    BinOp.apply .add .W32 x (BinOp.apply .add .W32 y (BitVec.ofNat 64 (kcOff c))) = BitVec.ofNat 64 (cellA m i c) := by
  subst hx hy
  simp only [BinOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, cellA]
  omega

omit [XHostV] in
theorem shr_val (a : Nat) (ha : a < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (a / 2 ^ 16) := by
  simp only [BinOp.apply, show shiftCount .W32 (BitVec.ofNat 64 16) = 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth]
  rw [show ∀ (x : BitVec 32) (s : Nat), x.ushiftRight s = x >>> s from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Width.bits, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem kcIdx_le (c : Nat) : kcIdx c ≤ 6 := by
  unfold kcIdx
  by_cases h1 : c < 4 <;> by_cases h2 : c < 8 <;> by_cases h3 : c = 8 <;> simp [h1, h2, h3] <;> omega

omit [XHostV] in
theorem cellA_lt (m : MachineData) (i c : Nat) : cellA m i c < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHostV] in
/-- The binary's offset of cell `w` in its page, `(w + 2w) << 3` at 32 bits. -/
theorem shl3 (x : BitVec 64) (hx : x.toNat < 65536) :
    (BinOp.apply .shl .W32 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 3)).toNat = 24 * x.toNat := by
  simp only [BinOp.apply, show shiftCount .W32 (BitVec.ofNat 64 3) = 3 from rfl, low, ext,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  omega

/-- At `memcpy`'s entry: the 13 cells gathered at `G + 328`, copied to `G + 120`. -/
structure AtM1 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 81)
  ge : sOf m ≤ i
  lt : i < eOf m
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 120
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 328
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 208
  rsp : rspOf st.data = G m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = outOf m + BitVec.ofNat 64 (200 * i)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 328
  rbx : st.data.regs.get64 .rbx = rowsOf m
  rbp : st.data.regs.get64 .rbp = progOf m
  r14 : low .W8 (st.data.regs.get64 .r14) = low .W8 (BitVec.ofNat 64 (oddOf m i))
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (i + 1)
  df : st.data.df = m.df
  buf : ∀ c < 13, word st.data.dmem (G m + BitVec.ofNat 64 (328 + 16 * c)) = word m.dmem (srcOf m i c) ∧
    word st.data.dmem (G m + BitVec.ofNat 64 (336 + 16 * c)) = word m.dmem (srcOf m i c + BitVec.ofNat 64 8)
  fix : Fix m i st.data.dmem

/-- A walk's writes within the frame's free areas, as `Match.sameOutside_within` states them. -/
theorem within_free {m : MachineData} (hpre : Pre m) {R : List (BitVec 64 × Nat)} (hR0 : R[0]? = some (G m, 592))
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun p => p.1 == 0 && (decide (p.2.2 ≤ 48) ||
      (decide (80 ≤ p.2.1) && decide (p.2.2 ≤ 536)))) = true) (a : BitVec 64)
    (h : ∃ p ∈ lim, ∃ b sz, R[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    Free m a := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  have hl := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨h0, hl⟩ := hl
  rw [h0, hR0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rcases hl with hl | ⟨hl1, hl2⟩
  · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)

/-- The tail's registers: the slot, the gathered cells, the rows and the program, `in_odd`, the next item. -/
structure TR (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  r12 : d.regs.get64 .r12 = outOf m + BitVec.ofNat 64 (200 * i)
  r13 : d.regs.get64 .r13 = G m + BitVec.ofNat 64 328
  rbx : d.regs.get64 .rbx = rowsOf m
  rbp : d.regs.get64 .rbp = progOf m
  r14 : low .W8 (d.regs.get64 .r14) = low .W8 (BitVec.ofNat 64 (oddOf m i))
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (i + 1)
  df : d.df = m.df

omit [XHostV] in
/-- The callee-saved registers carry the tail's facts through a call. -/
theorem TR.saved {m : MachineData} {i : Nat} {d d' : MachineData} (h : TR m i d) (hs : Saved d d') : TR m i d' :=
  ⟨h.ge, h.lt, (hs.1 .r12 rfl).trans h.r12, (hs.1 .r13 rfl).trans h.r13, (hs.1 .rbx rfl).trans h.rbx,
    (hs.1 .rbp rfl).trans h.rbp, by rw [hs.1 .r14 rfl]; exact h.r14, (hs.1 .r15 rfl).trans h.r15, hs.2.2.trans h.df⟩

/-- Back from the first `memcpy`: the cells at `G + 120`. -/
structure AfterM1 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  tr : TR m i st.data
  cw : ∀ c < 13, word st.data.dmem (G m + BitVec.ofNat 64 (120 + 16 * c)) = word m.dmem (srcOf m i c) ∧
    word st.data.dmem (G m + BitVec.ofNat 64 (128 + 16 * c)) = word m.dmem (srcOf m i c + BitVec.ofNat 64 8)
  fix : Fix m i st.data.dmem

theorem al40 {m : MachineData} (hpre : Pre m) : (G m + BitVec.ofNat 64 40).toNat % 16 = 8 := by
  have hg := g_nat hpre
  have := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem toNat_G_add {m : MachineData} (k0 : (G m).toNat + 592 ≤ 2 ^ 64) {a : Nat} (ha : a < 592) :
    (G m + BitVec.ofNat 64 a).toNat = (G m).toNat + a := toNat_add_ofNat _ _ (by omega)

/-- Two parts of the frame apart. -/
theorem apG {m : MachineData} (hpre : Pre m) {a na b nb : Nat} (h : a + na ≤ b ∨ b + nb ≤ a) (ha : a + na ≤ 592)
    (hb : b + nb ≤ 592) (hna : 0 < na) (hnb : 0 < nb) : Apart (G m + BitVec.ofNat 64 a) na (G m + BitVec.ofNat 64 b) nb := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  unfold Apart
  rw [toNat_G_add k0 (by omega), toNat_G_add k0 (by omega)]
  omega

/-- **The first `memcpy`**: the gathered cells to `G + 120`. -/
theorem m1Step (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    {i : Nat} (st : MachineState) (hA : AtM1 k m i st) :
    Eventually (stepX) (fun st' => AfterM1 k m i st') st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Labels.label "memcpy" := hA.pc
  subst hpc
  have hfx := hA.fix
  have hkp := hfx.kept
  have hkG : Mapped d.dmem (G m) 592 := hpre.kMap.of_kept hkp
  have hle : i ≤ eOf m := Nat.le_of_lt hA.lt
  have hzone : Memcpy.zone d = G m + BitVec.ofNat 64 0 := by
    unfold Memcpy.zone
    rw [show rspOf d = _ from hA.rsp, BitVec.add_sub_cancel, BitVec.add_zero]
  have hdst : Memcpy.dst d = G m + BitVec.ofNat 64 120 := hA.rdi
  have hsrc : Memcpy.src d = G m + BitVec.ofNat 64 328 := hA.rsi
  have hlen : Memcpy.len d = 208 := by unfold Memcpy.len; rw [show reg d .rdx = _ from hA.rdx]; rfl
  have hpreC : Memcpy.Pre d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hkG.shift (by decide)
    · rw [hdst, hlen]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hsrc, hlen]; exact hkG.shift (by decide)
    · rw [hsrc, hlen]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hsrc, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hzone]; exact hkG.shift (by decide)
    · rw [hzone]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hzone, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsrc, hzone, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [show rspOf d = _ from hA.rsp]; exact al40 hpre
    · rw [hA.df]; exact hpre.df
  refine Eventually.mono (hmc d hpreC) fun st' ⟨hpc', hsp', hb, _, hfr, hsv⟩ => ?_
  rw [hdst, hsrc, hlen] at hb
  rw [hdst, hlen, hzone] at hfr
  have hmS : Mapped d.dmem (G m + BitVec.ofNat 64 328) 208 := hkG.shift (by decide)
  have hmD : Mapped st'.data.dmem (G m + BitVec.ofNat 64 120) 208 := (hkG.of_kept hsv.2.1).shift (by decide)
  refine ⟨hpc'.trans hA.ret, hsp'.trans (by rw [show rspOf d = _ from hA.rsp, BitVec.add_assoc]; rfl),
    TR.saved ⟨hA.ge, hA.lt, hA.r12, hA.r13, hA.rbx, hA.rbp, hA.r14, hA.r15, hA.df⟩ hsv, fun c hc => ?_,
    fix_step hpre hle hfx (fun p h => ?_) hfr hsv.2.1⟩
  · have e1 := word_of_bytesOf hb hmS hmD (o := 16 * c) (by omega)
    have e2 := word_of_bytesOf hb hmS hmD (o := 16 * c + 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e1 e2
    rw [show 120 + 16 * c = 120 + 16 * c from rfl, e1, show 128 + 16 * c = 120 + (16 * c + 8) by omega, e2,
      show 328 + 16 * c = 328 + 16 * c from rfl, show 328 + (16 * c + 8) = 336 + 16 * c by omega]
    exact hA.buf c hc
  · rcases h with h | h
    · exact free_hi hpre (by decide) (by decide) h
    · exact free_lo hpre (by decide) h

omit [XHostV] in
theorem lsrc_ok : ([false, true].all fun b => (List.range 25).all fun l =>
    (LanesOfCells.laneSrc b l).all (fun o => o % 8 == 0 && decide (o + 8 ≤ 208))) = true := by decide +kernel

omit [XHostV] in
theorem lsrc {b : Bool} {l o : Nat} (hl : l < 25) (h : LanesOfCells.laneSrc b l = some o) : o % 8 = 0 ∧ o + 8 ≤ 208 := by
  have k := lsrc_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at k
  have k' : (LanesOfCells.laneSrc b l).all (fun o => o % 8 == 0 && decide (o + 8 ≤ 208)) = true := by
    cases b; exact k.1 l hl; exact k.2 l hl
  rw [h] at k'
  simpa using k'

/-- After `lanes_of_cells`: item `i`'s state at `G + 328`. -/
structure AfterL (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  tr : TR m i st.data
  ln : ∀ l < 25, word st.data.dmem (G m + BitVec.ofNat 64 (328 + 8 * l)) = laneOut m i l
  fix : Fix m i st.data.dmem

/-- Back from the second `memcpy`: item `i` in its slot. -/
structure AfterM2 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 89)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  tr : TR m i st.data
  fix : Fix m (i + 1) st.data.dmem

omit [XHostV] in
theorem slot_eq {m : MachineData} {i : Nat} (h : sOf m ≤ i) :
    outR m + BitVec.ofNat 64 (200 * (i - sOf m)) = outOf m + BitVec.ofNat 64 (200 * i) := by
  unfold outR
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- Slot `i` written from `G + 328`, nothing else but the frame's free areas: items `s..i+1` done. -/
theorem fix_next {m : MachineData} (hpre : Pre m) {i : Nat} (hge : sOf m ≤ i) (hlt : i < eOf m) {d d' : DataMem}
    (hF : Fix m i d) (hln : ∀ l < 25, word d (G m + BitVec.ofNat 64 (328 + 8 * l)) = laneOut m i l)
    (hb : bytesOf d' (outOf m + BitVec.ofNat 64 (200 * i)) 200 = bytesOf d (G m + BitVec.ofNat 64 328) 200)
    (hmS : Mapped d (G m + BitVec.ofNat 64 328) 200) (hmD : Mapped d' (outOf m + BitVec.ofNat 64 (200 * i)) 200)
    (hfr : SameOutside d d' (fun p => InRange (outOf m + BitVec.ofNat 64 (200 * i)) 200 p ∨ InRange (G m) 40 p))
    (hk : Kept d d') : Fix m (i + 1) d' := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at k0 o0
  unfold Apart at oK
  have hse := slot_eq hge
  have hN : 200 * (i - sOf m) + 200 ≤ outN m := by unfold outN; omega
  have hw : ∀ o, 40 ≤ o → o + 8 ≤ 592 → word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hfr.word fun j hj => by rw [← hse]; rintro (h | h) <;> revert h <;> range_omega
  refine ⟨by rw [hw 48 (by omega) (by omega)]; exact hF.out, by rw [hw 56 (by omega) (by omega)]; exact hF.mem,
    by rw [hw 64 (by omega) (by omega)]; exact hF.mx, by rw [hw 72 (by omega) (by omega)]; exact hF.e,
    fun j hj => by rw [hw _ (by omega) (by omega)]; exact hF.sv j hj,
    by rw [hw 584 (by omega) (by omega)]; exact hF.ret, (hF.frame.trans hfr).mono fun p h => ?_,
    fun j h1 h2 l hl => ?_, hF.kept.trans hk⟩
  · rcases h with (h | h) | (h | h)
    · exact .inl (h.mono (by omega))
    · exact .inr h
    · rw [← hse] at h
      exact .inl (h.widen (by omega) (hpre.oNw.mono (by unfold outN; omega)) (by omega))
    · exact .inr (h.mono (by omega))
  · rcases Nat.lt_or_ge j i with hj | hj
    · rw [hfr.word fun t ht => by
        rw [← hse, show outOf m + BitVec.ofNat 64 (200 * j + 8 * l) =
          outR m + BitVec.ofNat 64 (200 * (j - sOf m) + 8 * l) by
            unfold outR; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]
        rintro (h | h) <;> revert h <;> range_omega]
      exact hF.done j h1 hj l hl
    · obtain rfl : j = i := by omega
      have e := word_of_bytesOf hb hmS hmD (o := 8 * l) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e
      rw [e]
      exact hln l hl

/-- The loop's points, each with its measure: item `i` and its phase. -/
def Ph (k : Nat) (m : MachineData) (i n : Nat) (st : MachineState) : Prop :=
  (n = (eOf m - i) * 64 + 63 ∧ OHead k m i st) ∨
  (∃ c, c < 13 ∧ n = (eOf m - i) * 64 + 62 - 3 * c ∧ IHead k m i c st) ∨
  (∃ c, c < 13 ∧ n = (eOf m - i) * 64 + 61 - 3 * c ∧ At57 k m i c st) ∨
  (∃ c, c < 13 ∧ n = (eOf m - i) * 64 + 60 - 3 * c ∧ At65 k m i c st) ∨
  (n = (eOf m - i) * 64 + 22 ∧ AtM1 k m i st) ∨
  (n = (eOf m - i) * 64 + 21 ∧ AfterM1 k m i st) ∨
  (n = (eOf m - i) * 64 + 20 ∧ AfterL k m i st) ∨
  (n = (eOf m - i) * 64 + 19 ∧ AfterM2 k m i st)

end

end

end X86.Pilot.KeccakInputsTask
