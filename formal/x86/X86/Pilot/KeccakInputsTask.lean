module

public import X86.Pilot.KeccakInputsWalks
public import X86.Pilot.LanesOfCells
public import X86.Pilot.Memcpy
public import X86.Spec.Frame
public import X86.Sym.ByteChain
public import X86.Sym.Gf2
public meta import X86.Code.F.New_call_19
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

open X86.Sym X86.Code.F.New_call_19 X86.Pilot.KeccakInputsWalks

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
variable [Host]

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

omit [Host] in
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

/-- **The entry**: an empty range returns; else the outer head at `s`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have hg := g_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(G m, 592), (clOf m, 40)] (fun _ => 0) 0
  have hcK := hpre.cK.symm
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hcK])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 584).trans (g_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hsi1⟩, h111⟩, hbx1⟩, hsp1⟩, hw48⟩, hw56⟩, hw72⟩, hw64⟩,
    hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hww1⟩, hr1⟩ := hok
  have hz : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hz _ hc.1).mp rfl
    have hf : SameOutside m.dmem st'.data.dmem (InRange (G m + BitVec.ofNat 64 72) (584 - 72)) :=
      hm'.sameOutside_range hwf hww0 (r := 0) (sz := 592) (lo := 72) (hi := 584) rfl
        (by unfold NoWrap; omega) (by decide)
    have hret : word m.dmem (G m + BitVec.ofNat 64 584) = word m.dmem (rspOf m) := by rw [g_add]
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl hpre.kMap hret hsp0 hpc'
    refine ⟨hpcR, hspR, fun i h1 h2 => absurd h2 (by omega),
      hf.mono fun p h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by omega)),
      hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
  · have hlt : sOf m < eOf m := by
      have := hz _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 48) (584 - 48)) :=
      hm1.sameOutside_range hwf hww1 (r := 0) (sz := 592) (lo := 48) (hi := 584) rfl
        (by unfold NoWrap; omega) (by decide)
    have hw : ∀ o, o + 8 ≤ 592 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wE.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (by rw [hr1]; rfl) rfl ho
    refine ⟨hpc1, Nat.le_refl _, hlt, ?_, (hm1.regs .r11 _ h111).trans (hl1 0 (by decide) |>.trans
      (by rw [BitVec.add_zero]; rfl)), (hm1.regs .rbx _ hbx1).trans (hl1 16 (by decide)),
      (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 48), hm1.df, ?_⟩
    · rw [hm1.regs .rsi _ hsi1]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
    · refine ⟨by rw [hw 48 (by decide), hw48]; exact hl1 32 (by decide),
        by rw [hw 56 (by decide), hw56]; exact hl1 24 (by decide), ?_, by rw [hw 72 (by decide), hw72]; rfl,
        fun j hj => ?_, by rw [hf.word (a := G m + BitVec.ofNat 64 584) fun i hi => by range_omega, g_add],
        hf.mono fun p h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega)) (by omega)),
        fun j h1 h2 => absurd h2 (by omega), hm1.kept hwf⟩
      · rw [hw 64 (by decide), hw64]
        show (if ((SBool.cmp .ult .W64 (.load 1 8 8) (.reg .rsi)).or (SBool.cmp .eq .W64 (.load 1 8 8)
          (.reg .rsi))).eval E then m.regs.get64 .rsi else E.load 1 8 8) = _
        simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, show (Sym.load 1 8 8).eval E = lenOf m from
          hl1 8 (by decide), show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq, hl1 8 (by decide)]
        rfl
      · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hw 536 (by decide), hs0]; rfl
        · rw [hw 544 (by decide), hs1]; rfl
        · rw [hw 552 (by decide), hs2]; rfl
        · rw [hw 560 (by decide), hs3]; rfl
        · rw [hw 568 (by decide), hs4]; rfl
        · rw [hw 576 (by decide), hs5]; rfl

omit [Host] in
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

omit [Host] in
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

/-- **Item `i`'s instruction**: its row and instruction read, the traps refuted; the cell loop's head at cell 0. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : OHead k m i st) : Eventually (step1 Host.exe) (fun st' => IHead k m i 0 st') st := by
  have hit := hpre.items i hH.ge hH.lt
  have hfx := hH.fix
  have hle : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have kr := keep_of hpre hle hfx.frame hit.rK hit.rO hit.rNw
  have kpr := keep_of hpre hle hfx.frame hpre.pK hpre.pO hpre.pNw
  have ki := keep_of hpre hle hfx.frame hit.iK hit.iO hit.iNw
  have kmh := keep_of hpre hle hfx.frame hpre.mK hpre.mO hpre.mNw
  have hkp := hfx.kept
  let E := EO m st.data i
  have a1 := hit.rK.symm; have a2 := hpre.pK.symm; have a3 := hit.iK.symm; have a4 := hpre.mK.symm
  have a5 := hit.rP; have a6 := hit.iR.symm; have a7 := hit.rM; have a8 := hit.iP.symm; have a9 := hpre.pM
  have a10 := hit.iM
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkp, hpre.kNw⟩, ⟨hit.rMap.of_kept hkp, hit.rNw⟩,
    ⟨hpre.pMap.of_kept hkp, hpre.pNw⟩, ⟨hit.iMap.of_kept hkp, hit.iNw⟩, ⟨hpre.mMap.of_kept hkp, hpre.mNw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])
  have hrow : ∀ o n, o + n ≤ 8 → E.load 1 o n = wordN m.dmem (rowA m i + BitVec.ofNat 64 o) n := fun o n h => by
    rw [load_eqN (r := 1) rfl (hit.rMap.of_kept hkp) h]
    exact wordN_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kr _ (by omega)
  have hpw : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = word m.dmem (progOf m + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq (r := 2) rfl (hpre.pMap.of_kept hkp) h]
    exact word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kpr _ (by omega)
  have hmw : ∀ o, o + 8 ≤ 24 → E.load 4 o 8 = word m.dmem (memOf m + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq (r := 4) rfl (hpre.mMap.of_kept hkp) h]
    exact word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kmh _ (by omega)
  have hib : ∀ o, o < 40 → (Sym.load 3 o 1).eval E = BitVec.ofNat 64 (byteAt m.dmem (insA m i + BitVec.ofNat 64 o)) :=
    fun o h => by rw [eval_load1 (r := 3) rfl o, ki o h]; rfl
  have hiw : ∀ o, o + 8 ≤ 40 → E.load 3 o 8 = word m.dmem (insA m i + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq (r := 3) rfl (hit.iMap.of_kept hkp) h]
    exact word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ki _ (by omega)
  have hpc : (E.load 1 0 4).toNat = pcOf m i := by rw [hrow 0 4 (by decide), BitVec.add_zero]; rfl
  have hm : Match E SO st.data := by
    have h0 : Match E (init [592, 8, 24, 40, 24] [(.rsp, .ptr 0 48), (.rbx, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm,
        hH.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi)
        (BitVec.ofNat 64 116)) = _
      rw [Env.base_eq (b := rowA m i) (n := 8) rfl, hH.r11, hH.rsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [rowA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · show BinOp.apply .add .W64 (E.load 2 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 0 4)
        (BinOp.apply .mul .W64 (E.load 1 0 4) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := insA m i) (n := 40) rfl, hpw 8 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [insA, pPtr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits, hpc]
      omega
    · show E.load 0 56 8 = _
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkp) (by decide), hfx.mem, Env.base_eq (b := memOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hax⟩, hcx⟩, hdx⟩, hdi⟩, hsi⟩, h11⟩, hbx⟩, h14⟩, h15⟩, hsp⟩, q0⟩, q1⟩, q2⟩, q3⟩,
    hww⟩, hr⟩ := hok
  have hlt := hpre.eL (by have := hH.ge; have := hH.lt; omega)
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun _ ⟨_, hc2, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (E.load 0 64 8) = true := hc0.1
    rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkp) (by decide), hfx.mx, hH.rsi] at h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    have hmx : maxB m = lenOf m := by
      have hn : ¬((lenOf m).toNat < sOf m ∨ lenOf m = m.regs.get64 .rsi) := by
        rintro (h' | h')
        · have := hH.ge; have := hH.lt; omega
        · exact absurd (congrArg BitVec.toNat h') (by
            show ¬((lenOf m).toNat = sOf m); have := hH.ge; have := hH.lt; omega)
      unfold maxB
      simp only [hn, ↓reduceIte]
    rw [hmx] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have := hH.lt
    omega
  · exfalso
    have h : ((SBool.cmp .ult .W64 (.load 2 16 8) (.load 1 0 4)).or (SBool.cmp .eq .W64 (.load 2 16 8)
      (.load 1 0 4))).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [show (Sym.load 2 16 8).eval E = pLen m from hpw 16 (by decide)] at h
    have hp' := hit.pcLt
    rcases h with h | h
    · rw [show (Sym.load 1 0 4).eval E = E.load 1 0 4 from rfl, hpc] at h; omega
    · have := congrArg BitVec.toNat h
      rw [show (Sym.load 1 0 4).eval E = E.load 1 0 4 from rfl, hpc] at this; omega
  · exfalso
    have h : (SBool.not (SBool.cmp .eq .W8 (.load 3 0 1) (.lit 5))).eval E = true := hc2.1
    simp only [SBool.eval, CmpOp.apply] at h
    rw [hib 0 (by decide), BitVec.add_zero, hit.tag, show (Sym.lit 5).eval E = BitVec.ofNat 64 5 from rfl] at h
    exact absurd h (by decide)
  · have hd : SameOutside st.data.dmem st'.data.dmem (InRange (G m + BitVec.ofNat 64 84) (119 - 84)) :=
      hm'.sameOutside_range hwf hww (r := 0) (sz := 592) (lo := 84) (hi := 119) rfl
        (hpre.kNw.mono (by decide)) (by decide)
    have hw : ∀ o, o + 8 ≤ 592 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wO.S3.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
    have hq : ∀ h < 4, word st'.data.dmem (G m + BitVec.ofNat 64 (84 + 8 * h)) =
        word m.dmem (insA m i + BitVec.ofNat 64 (4 + 8 * h)) := by
      intro h hh
      rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hw 84 (by decide), q0]; exact hiw 4 (by decide)
      · rw [hw 92 (by decide), q1]; exact hiw 12 (by decide)
      · rw [hw 100 (by decide), q2]; exact hiw 20 (by decide)
      · rw [hw 108 (by decide), q3]; exact hiw 28 (by decide)
    have hkG : Mapped st'.data.dmem (G m) 592 := (hpre.kMap.of_kept hkp).of_kept (hm'.kept hwf)
    have hb : ∀ x < 32, (st'.data.dmem.get? (G m + BitVec.ofNat 64 (84 + x))).getD 0 =
        (m.dmem.get? (insA m i + BitVec.ofNat 64 (4 + x))).getD 0 := by
      intro x hx
      have e1 := byte_of_word (hkG.shift (o := 84 + 8 * (x / 8)) (n' := 8) (by omega)) (hq (x / 8) (by omega))
        (i := x % 8) (Nat.mod_lt _ (by decide))
      have e2 := byte_of_word (hit.iMap.shift (o := 4 + 8 * (x / 8)) (n' := 8) (by omega)) rfl
        (i := x % 8) (Nat.mod_lt _ (by decide))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 84 + 8 * (x / 8) + x % 8 = 84 + x by omega] at e1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 + 8 * (x / 8) + x % 8 = 4 + x by omega] at e2
      rw [e1, e2]
    refine ⟨hpc', hH.ge, hH.lt, by decide, (hm'.regs .rdi _ hdi).trans rfl, (hm'.regs .rsi _ hsi).trans hH.rsi,
      ?_, ?_, ?_, (hm'.regs .r11 _ h11).trans hH.r11, (hm'.regs .rbx _ hbx).trans
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 48),
      hm'.df.trans hH.df, fun q hq7 => ?_, fun c' h => absurd h (by omega),
      fix_step hpre hle hfx (fun p h => free_hi hpre (by decide) (by decide) h) hd (hm'.kept hwf)⟩
    · rw [hm'.regs .rax _ hax, show (Sym.load 1 4 4).eval E = E.load 1 4 4 from rfl, hrow 4 4 (by decide)]; rfl
    · rw [hm'.regs .rcx _ hcx, show (Sym.load 4 8 8).eval E = E.load 4 8 8 from rfl, hmw 8 (by decide)]; rfl
    · rw [hm'.regs .rdx _ hdx, show (Sym.load 4 16 8).eval E = E.load 4 16 8 from rfl, hmw 16 (by decide)]; rfl
    · rw [hm'.regs .r14 _ h14]
      show low .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .r14) (UnOp.apply .trunc .W8
        ((Sym.load 3 2 1).eval E))) = _
      simp only [BinOp.apply, Gf2.low8_replaceLow, UnOp.apply]
      rw [hib 2 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [low, ext, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat, oddOf]
      omega
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi, ← BitVec.ofNat_add]
    · refine wordN_of_bytes (hit.iMap.shift (by omega)) (hkG.shift (by omega)) fun j hj => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 84 + 4 * q + j = 84 + (4 * q + j) by omega, show 4 + 4 * q + j = 4 + (4 * q + j) by omega]
      exact hb _ (by omega)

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

omit [Host] in
/-- The binary's 32-bit cell address. -/
theorem r8_val {m : MachineData} {i c : Nat} {x y : BitVec 64} (hx : x = opW m i (kcIdx c)) (hy : y = fpOf m i) :
    BinOp.apply .add .W32 x (BinOp.apply .add .W32 y (BitVec.ofNat 64 (kcOff c))) = BitVec.ofNat 64 (cellA m i c) := by
  subst hx hy
  simp only [BinOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, cellA]
  omega

omit [Host] in
theorem shr_val (a : Nat) (ha : a < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (a / 2 ^ 16) := by
  simp only [BinOp.apply, show shiftCount .W32 (BitVec.ofNat 64 16) = 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth]
  rw [show ∀ (x : BitVec 32) (s : Nat), x.ushiftRight s = x >>> s from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Width.bits, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem kcIdx_le (c : Nat) : kcIdx c ≤ 6 := by
  unfold kcIdx
  by_cases h1 : c < 4 <;> by_cases h2 : c < 8 <;> by_cases h3 : c = 8 <;> simp [h1, h2, h3] <;> omega

omit [Host] in
theorem cellA_lt (m : MachineData) (i c : Nat) : cellA m i c < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- **Cell `c`'s address and page test**: past the pages, the unwritten cell at R9; else the page's header next. -/
theorem stepA {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c : Nat} (st : MachineState)
    (hH : IHead k m i c st) : Eventually (step1 Host.exe) (fun st' => At57 k m i c st' ∨ At65 k m i c st') st := by
  have hfx := hH.fix
  have hle : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hkp := hfx.kept
  have kt := keep_of hpre hle hfx.frame hpre.tK hpre.tO hpre.tNw
  have htm : Mapped m.dmem tAddr 208 := fun j hj => by
    rw [hpre.tAt j (by rw [tBytes_length]; exact hj)]; rfl
  let E := Env.ofMachine st.data [(G m, 592), (tAddr, 208)] (fun _ => 0) 0
  have htK := hpre.tK.symm
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkp, hpre.kNw⟩, ⟨htm.of_kept hkp, hpre.tNw⟩, trivial⟩
    (by simp [E, htK])
  have hm : Match E (SA c) st.data := by
    have h0 : Match E (init [592, 208] [(.rsp, .ptr 0 48), (.rdi, .lit (8 + 16 * c))] [(tL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, hH.rdi, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
    refine (h0.withAlias ?_).withKnownTable (r := 1) ?_ tKnown_ok
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (8 + 16 * c)) (BinOp.apply .sub .W64 tAddr (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := tAddr) (n := 208) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have := hH.c13
      have t0 := hpre.tNw
      unfold NoWrap at t0
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · rw [Env.base_eq (b := tAddr) (n := 208) rfl]
      exact fun j hj => (kt j (by rw [tBytes_length] at hj; exact hj)).trans (hpre.tAt j hj)
  have hld : E.load 0 (84 + 4 * kcIdx c) 4 = opW m i (kcIdx c) := by
    have := kcIdx_le c
    rw [load_eqN (r := 0) rfl (hpre.kMap.of_kept hkp) (by omega)]
    exact hH.ops _ (by omega)
  have h8 : (r8S c).eval E = BitVec.ofNat 64 (cellA m i c) := by
    simp only [r8S, eval_mkBin]
    exact r8_val hld hH.rax
  have h10 : (r10S c).eval E = BitVec.ofNat 64 (cellA m i c / 2 ^ 16) := by
    simp only [r10S, eval_mkBin, h8]
    exact shr_val _ (cellA_lt m i c)
  have hz : ∀ b : Bool, (zC c).eval E = b → (b = true ↔ ¬cellA m i c / 2 ^ 16 < (mLen m).toNat) := by
    intro b hb
    simp only [zC, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, h10] at hb
    rw [← hb, show (Sym.reg .rdx).eval E = mLen m from hH.rdx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cellA m i c / 2 ^ 16 < 2 ^ 64 by have := cellA_lt m i c; omega)]
    simp
  have hok := a_ok c hH.c13
  unfold aOk at hok
  split at hok
  next l1 l2 hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hc1⟩, hc2⟩, h91⟩, h82⟩, h102⟩, ⟨⟨⟨⟨⟨hdi1, hsp1⟩, hk1⟩, hcs1⟩, hm1⟩,
      ⟨⟨⟨⟨hdi2, hsp2⟩, hk2⟩, hcs2⟩, hm2⟩⟩⟩ := hok
    have hrr : ∀ (l : Leaf) (st' : MachineState), Match E l.S st'.data → l.S.reg .rdi = some (.lit (8 + 16 * c)) →
        l.S.reg .rsp = some (.ptr 0 48) → (kept6.all fun q => l.S.reg q == some (.reg q)) = true →
        ∀ q ∈ headR, st'.data.regs.get64 q = st.data.regs.get64 q := by
      intro l st' hm' hdi hsp hk q hq
      simp only [headR, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hk' := fun q (h : q ∈ kept6) => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q h))
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm'.regs .rdi _ hdi, hH.rdi]; rfl
      · exact hk' .rsi (by simp [kept6])
      · exact hk' .rax (by simp [kept6])
      · exact hk' .rcx (by simp [kept6])
      · exact hk' .rdx (by simp [kept6])
      · exact hk' .r11 (by simp [kept6])
      · exact hk' .rbx (by simp [kept6])
      · exact hk' .r14 (by simp [kept6])
      · exact hk' .r15 (by simp [kept6])
      · exact (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 48).trans hH.rsp.symm)
    refine walk_then hp hlf hwf ⟨by simp only [hs1]; trivial, by simp only [hs2]; trivial, trivial⟩ hH.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
    · rw [hc1] at hc
      have hn := (hz _ hc.1).mp rfl
      simp only [hs1, Stop.Ok] at hpc'
      refine ⟨hpc', ihead_of hH (hrr _ st' hm' hdi1 hsp1 hk1) (Match.dmem_eq hm' hwf hm1) hm'.df, ?_⟩
      rw [hm'.regs .r9 _ h91]
      show UnOp.apply .trunc .W32 zAddr = _
      simp only [srcOf, hn, ↓reduceIte, UnOp.apply]
      apply BitVec.eq_of_toNat_eq
      have := hpre.zLo
      simp only [low, ext, BitVec.toNat_setWidth, Width.bits]
      omega
    · rw [hc2] at hc
      have hn : cellA m i c / 2 ^ 16 < (mLen m).toNat := by
        have := hz _ hc.1
        simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
        exact this
      simp only [hs2, Stop.Ok] at hpc'
      exact ⟨hpc', ihead_of hH (hrr _ st' hm' hdi2 hsp2 hk2) (Match.dmem_eq hm' hwf hm2) hm'.df,
        (hm'.regs .r8 _ h82).trans h8, (hm'.regs .r10 _ h102).trans h10, hn⟩
  next => exact absurd hok Bool.false_ne_true

omit [Host] in
/-- The binary's offset of cell `w` in its page, `(w + 2w) << 3` at 32 bits. -/
theorem shl3 (x : BitVec 64) (hx : x.toNat < 65536) :
    (BinOp.apply .shl .W32 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 3)).toNat = 24 * x.toNat := by
  simp only [BinOp.apply, show shiftCount .W32 (BitVec.ofNat 64 3) = 3 from rfl, low, ext,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  omega

/-- **The page's header**: the offset's bound check, the cell's address in its page. -/
theorem stepB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c : Nat} (st : MachineState)
    (hA : At57 k m i c st) : Eventually (step1 Host.exe) (fun st' => At65 k m i c st') st := by
  have hH := hA.hd
  have hfx := hH.fix
  have hle : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hkp := hfx.kept
  have hcl := (hpre.items i hH.ge hH.lt).cells c hH.c13
  have hpg := hcl.pg hA.pg
  have kh := keep_of hpre hle hfx.frame hpg.hK hpg.hO hpg.hNw
  let E := Env.ofMachine st.data [(G m, 592), (pageA m (cellA m i c / 2 ^ 16), 24)] (fun _ => 0) 0
  have hK := hpg.hK.symm
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkp, hpre.kNw⟩, ⟨hpg.hMap.of_kept hkp, hpg.hNw⟩, trivial⟩
    (by simp [E, hK])
  have hhw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (pageA m (cellA m i c / 2 ^ 16) + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq (r := 1) rfl (hpg.hMap.of_kept hkp) h]
    exact word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kh _ (by omega)
  have hm : Match E SB st.data := by
    have h0 : Match E (init [592, 24] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := pageA m (cellA m i c / 2 ^ 16)) (n := 24) rfl, hH.rcx, hA.r10]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    have := cellA_lt m i c
    simp only [pageA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  have hw : (wS.eval E).toNat = cellA m i c % 2 ^ 16 := by
    show (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .r8)).toNat = _
    rw [hA.r8]
    have := cellA_lt m i c
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hsp0, h91⟩, hk1⟩, hdi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨hpc', ihead_of hH ?_ (Match.dmem_eq hm' hwf hm1) hm'.df, ?_⟩, trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 wS (.load 1 16 8))).eval E = true := hc0.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [hw, show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, hhw 16 (by decide)] at h
    exact h hpg.wLt
  · intro q hq
    simp only [headR, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hk' := fun q (h : q ∈ kept6) => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 q h))
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm'.regs .rdi _ hdi1
    · exact hk' .rsi (by simp [kept6])
    · exact hk' .rax (by simp [kept6])
    · exact hk' .rcx (by simp [kept6])
    · exact hk' .rdx (by simp [kept6])
    · exact hk' .r11 (by simp [kept6])
    · exact hk' .rbx (by simp [kept6])
    · exact hk' .r14 (by simp [kept6])
    · exact hk' .r15 (by simp [kept6])
    · exact (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 48).trans hH.rsp.symm)
  · rw [hm'.regs .r9 _ h91]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (wS.eval E)
      (BinOp.apply .mul .W64 (wS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
    rw [hhw 8 (by decide)]
    have h3 := shl3 (wS.eval E) (by rw [hw]; omega)
    rw [hw] at h3
    simp only [srcOf, hA.pg, ↓reduceIte]
    generalize BinOp.apply .shl .W32 _ _ = y at h3
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h3]
    simp only [Width.bits]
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

/-- **Cell `c` stored** at `G + 328 + 16 c`; then the next cell, or after the last the first `memcpy`. -/
theorem stepC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c : Nat} (st : MachineState)
    (hA : At65 k m i c st) : Eventually (step1 Host.exe)
      (fun st' => (c + 1 < 13 ∧ IHead k m i (c + 1) st') ∨ (c = 12 ∧ AtM1 k m i st')) st := by
  have hH := hA.hd
  have hfx := hH.fix
  have hle : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hkp := hfx.kept
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hcl := (hpre.items i hH.ge hH.lt).cells c hH.c13
  have kc := keep_of hpre hle hfx.frame hcl.sK hcl.sO hcl.sNw
  let E := Env.ofMachine st.data [(G m, 592), (srcOf m i c, 16)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec
  have hK := hcl.sK.symm
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkp, hpre.kNw⟩, ⟨hcl.sMap.of_kept hkp, hcl.sNw⟩, trivial⟩
    (by simp [E, hK])
  have hcw : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (srcOf m i c + BitVec.ofNat 64 o) := fun o h => by
    rw [load_eq (r := 1) rfl (hcl.sMap.of_kept hkp) h]
    exact word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kc _ (by omega)
  have hm : Match E (SC c) st.data := by
    have h0 : Match E (init [592, 16] [(.rsp, .ptr 0 48), (.rdi, .lit (8 + 16 * c))]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, hH.rdi, trivial⟩ trivial trivial
        trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := srcOf m i c) (n := 16) rfl]
    exact hA.r9.trans (BitVec.add_zero _).symm
  have hok := c_ok c hH.c13
  unfold cOk at hok
  split at hok
  next l hlf =>
    have hw : ∀ (st' : MachineState), Match E l.S st'.data → l.S.regions = [592, 16] →
        ∀ o, o + 8 ≤ 592 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym l.S.mem 0 o 8).eval E :=
      fun st' hm' hr o ho => hm'.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
    by_cases hc : c < 12
    · simp only [hc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hdi⟩, hsp⟩, hk6⟩, hcs⟩, hb0⟩, hb8⟩, hww⟩, hr⟩ := hok
      refine walk_then hp hlf hwf ⟨by simp only [hs]; trivial, trivial⟩ hA.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ⟨by omega, ?_⟩), trivial⟩
      simp only [hs, Stop.Ok] at hpc'
      have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m + BitVec.ofNat 64 (328 + 16 * c))
          (344 + 16 * c - (328 + 16 * c))) :=
        hm'.sameOutside_range hwf hww (r := 0) (sz := 592) (lo := 328 + 16 * c) (hi := 344 + 16 * c) rfl
          (hpre.kNw.mono (by omega)) (by simp)
      have hk' := fun q (h : q ∈ kept6) => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk6 q h))
      refine ⟨hpc', hH.ge, hH.lt, by omega, (hm'.regs .rdi _ hdi).trans (by show BitVec.ofNat 64 (24 + 16 * c) = _; congr 1; omega),
        (hk' .rsi (by simp [kept6])).trans hH.rsi, (hk' .rax (by simp [kept6])).trans hH.rax,
        (hk' .rcx (by simp [kept6])).trans hH.rcx, (hk' .rdx (by simp [kept6])).trans hH.rdx,
        (hk' .r11 (by simp [kept6])).trans hH.r11, (hk' .rbx (by simp [kept6])).trans hH.rbx,
        by rw [hk' .r14 (by simp [kept6])]; exact hH.r14, (hk' .r15 (by simp [kept6])).trans hH.r15,
        (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 48).trans hH.rsp.symm |>.trans hH.rsp), hm'.df.trans hH.df,
        fun q hq => (hf.wordN fun j hj => by range_omega).trans (hH.ops q hq), fun c' hc' => ?_,
        fix_step hpre hle hfx (fun p h => free_hi hpre (by omega) (by omega) h) hf (hm'.kept hwf)⟩
      rcases Nat.lt_or_ge c' c with h | h
      · rw [hf.word (a := G m + BitVec.ofNat 64 (328 + 16 * c')) fun j hj => by range_omega,
          hf.word (a := G m + BitVec.ofNat 64 (336 + 16 * c')) fun j hj => by range_omega]
        exact hH.buf c' h
      · obtain rfl : c' = c := by omega
        rw [hw st' hm' hr _ (by omega), hb0, hw st' hm' hr _ (by omega), hb8,
          show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, hcw 0 (by decide), BitVec.add_zero]
        exact ⟨rfl, hcw 8 (by decide)⟩
    · have hc12 : c = 12 := by have := hH.c13; omega
      subst hc12
      simp only [show ¬(12 < 12) from by decide, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hdi⟩, hsi⟩, hdx⟩, hsp⟩, h12⟩, h13⟩, hbx⟩, hbp⟩, h14⟩, h15⟩, hb0⟩, hb8⟩, hww⟩,
        hr⟩ := hok
      refine walk_then hp hlf hwf ⟨by simp only [hs]; rfl, trivial⟩ hA.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ⟨rfl, ?_⟩), trivial⟩
      simp only [hs, Stop.Ok] at hpc'
      have hf := hm'.sameOutside_within hwf hww
      have hfree := within_free hpre (R := [(G m, 592), (srcOf m i 12, 16)]) rfl (lim := [(0, 40, 48), (0, 520, 536)])
        (by decide)
      refine ⟨hpc'.1, hpc'.2, hH.ge, hH.lt, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 120),
        (hm'.regs .rsi _ hsi).trans (eval_ptr rfl 328), (hm'.regs .rdx _ hdx).trans rfl,
        (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 40), ?_, (hm'.regs .r13 _ h13).trans (eval_ptr rfl 328),
        (hm'.regs .rbx _ hbx).trans hH.r11, (hm'.regs .rbp _ hbp).trans hH.rbx,
        by rw [hm'.regs .r14 _ h14]; exact hH.r14, (hm'.regs .r15 _ h15).trans hH.r15, hm'.df.trans hH.df,
        fun c' hc' => ?_, fix_step hpre hle hfx hfree hf (hm'.kept hwf)⟩
      · rw [hm'.regs .r12 _ h12]
        show BinOp.apply .add .W64 (E.load 0 48 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi)
          (BitVec.ofNat 64 200)) = _
        rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkp) (by decide), hfx.out, hH.rsi]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]
      · rcases Nat.lt_or_ge c' 12 with h | h
        · have hnf : ∀ o, o + 8 ≤ 520 → 48 ≤ o → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
              word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => hf.word fun j hj hq => by
            obtain ⟨p, hp, b, sz, hb, q1, q2⟩ := hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;>
              simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
              obtain ⟨rfl, -⟩ := hb <;> dsimp only at q1 q2 <;>
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at q1 q2 <;> omega
          rw [hnf _ (by omega) (by omega), hnf _ (by omega) (by omega)]
          exact hH.buf c' h
        · obtain rfl : c' = 12 := by omega
          rw [hw st' hm' hr _ (by omega), hb0, hw st' hm' hr _ (by omega), hb8,
            show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, hcw 0 (by decide), BitVec.add_zero]
          exact ⟨rfl, hcw 8 (by decide)⟩
  next => exact absurd hok Bool.false_ne_true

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

omit [Host] in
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

omit [Host] in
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
    Eventually (step1 Host.exe) (fun st' => AfterM1 k m i st') st := by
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

omit [Host] in
theorem lsrc_ok : ([false, true].all fun b => (List.range 25).all fun l =>
    (LanesOfCells.laneSrc b l).all (fun o => o % 8 == 0 && decide (o + 8 ≤ 208))) = true := by decide +kernel

omit [Host] in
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

/-- **`lanes_of_cells`** of the cells at `G + 120` into `G + 328`. -/
theorem lStep {k : Nat} (hp : Placed code k) (hlc : Spec (Labels.label lcL) LanesOfCells.Pre LanesOfCells.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hA : AfterM1 k m i st) :
    Eventually (step1 Host.exe) (fun st' => AfterL k m i st') st := by
  have hfx := hA.fix
  have hkp := hfx.kept
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hkG : Mapped st.data.dmem (G m) 592 := hpre.kMap.of_kept hkp
  have hle : i ≤ eOf m := Nat.le_of_lt hA.tr.lt
  let E := Env.ofMachine st.data [(G m, 592)] (fun _ => 0) (Host.addrOf (k + 85)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkG, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
  have hok := wD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hcs⟩, hww⟩, hr⟩ := hok
  have hodd := (hpre.items i hA.tr.ge hA.tr.lt).odd
  refine walk_then hp wD hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (48 - 40)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 592) (lo := 40) (hi := 48) rfl (hpre.kNw.mono (by decide)) (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 328 := (hm1.regs .rdi _ hdi).trans hA.tr.r13
  have hdx1 : st1.data.regs.get64 .rdx = G m + BitVec.ofNat 64 120 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 120)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hsi1 : (st1.data.regs.get64 .rsi).toNat = oddOf m i := by
    rw [hm1.regs .rsi _ hsi]
    show (ext .W32 ((low .W8 (st.data.regs.get64 .r14)).zeroExtend 32)).toNat = _
    rw [hA.tr.r14]
    simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have kl := keep_of hpre hle hfx.frame hpre.lK hpre.lO hpre.lNw
  have hlab : BytesAt st1.data.dmem LanesOfCells.lab LanesOfCells.cellBytes := fun j hj => by
    have hj' : j < 832 := by rw [LanesOfCells.cellBytes_length] at hj; exact hj
    rw [hf1 _ (by
      have l0 := hpre.lNw; have lK := hpre.lK; unfold NoWrap at l0; unfold Apart at lK; range_omega), kl j hj']
    exact hpre.lAt j hj
  have hpreL : LanesOfCells.Pre st1.data := by
    refine ⟨by rw [hsi1]; exact hodd, ?_, ?_, ?_, ?_, ?_, ?_, hlab, hpre.lNw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped _ (st1.data.regs.get64 .rdi) 200; rw [hdi1]; exact (hkG.of_kept hk1).shift (by decide)
    · show NoWrap (st1.data.regs.get64 .rdi) 200; rw [hdi1]; exact hpre.kNw.shift (by decide) (by decide)
    · show Mapped _ (st1.data.regs.get64 .rdx) 208; rw [hdx1]; exact (hkG.of_kept hk1).shift (by decide)
    · show NoWrap (st1.data.regs.get64 .rdx) 208; rw [hdx1]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hsp1]; exact (hkG.of_kept hk1).shift (by decide)
    · rw [hsp1]; exact hpre.kNw.shift (by decide) (by decide)
    · show Apart (st1.data.regs.get64 .rdi) 200 (st1.data.regs.get64 .rdx) 208
      rw [hdi1, hdx1]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · show Apart (st1.data.regs.get64 .rdi) 200 _ 8
      rw [hdi1, hsp1]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · show Apart (st1.data.regs.get64 .rdi) 200 _ 832
      rw [hdi1]; exact (Apart.part hpre.lK hpre.lNw hpre.kNw (o := 328) (m := 200) (by decide) (by decide) (by decide)).symm
    · show Apart (st1.data.regs.get64 .rdx) 208 _ 8
      rw [hdx1, hsp1]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · show Apart (st1.data.regs.get64 .rdx) 208 _ 832
      rw [hdx1]; exact (Apart.part hpre.lK hpre.lNw hpre.kNw (o := 120) (m := 208) (by decide) (by decide) (by decide)).symm
    · rw [hsp1]; exact (Apart.part hpre.lK hpre.lNw hpre.kNw (o := 40) (m := 8) (by decide) (by decide) (by decide)).symm
  have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := hm1.calleeSaved hcs
  have htr1 : TR m i st1.data := ⟨hA.tr.ge, hA.tr.lt, (hcs1 .r12 rfl).trans hA.tr.r12, (hcs1 .r13 rfl).trans hA.tr.r13,
    (hcs1 .rbx rfl).trans hA.tr.rbx, (hcs1 .rbp rfl).trans hA.tr.rbp, by rw [hcs1 .r14 rfl]; exact hA.tr.r14,
    (hcs1 .r15 rfl).trans hA.tr.r15, hm1.df.trans hA.tr.df⟩
  have hfx1 := fix_step hpre hle hfx (fun p h => free_lo hpre (by decide) h) hf1 hk1
  refine call_leaf hpc1 hlc hpreL fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfr, hsv⟩ := hQ
  have hoe : LanesOfCells.outOf st1.data = G m + BitVec.ofNat 64 328 := hdi1
  have hce : LanesOfCells.cellsOf st1.data = G m + BitVec.ofNat 64 120 := hdx1
  have hod : LanesOfCells.oddOf st1.data = (oddOf m i == 1) := by
    unfold LanesOfCells.oddOf; rw [hsi1]
  rw [hoe] at hfr
  refine ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), htr1.saved hsv, fun l hl => ?_,
    fix_step hpre hle hfx1 (fun p h => free_hi hpre (by decide) (by decide) h) hfr hsv.2.1⟩
  have e := hout l hl
  rw [hoe, hce, hod, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  rw [e]
  unfold laneOut
  split
  · rename_i o ho
    simp only [ho]
    obtain ⟨h8, h208⟩ := lsrc hl ho
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hf1.word (a := G m + BitVec.ofNat 64 (120 + o)) fun j hj => by
      range_omega]
    have hc := hA.cw (o / 16) (by omega)
    rcases (show o % 16 = 0 ∨ o % 16 = 8 by omega) with h | h
    · rw [show 120 + o = 120 + 16 * (o / 16) by omega, hc.1, h, BitVec.add_zero]
    · rw [show 120 + o = 128 + 16 * (o / 16) by omega, hc.2, h]
  · rename_i ho
    simp only [ho]

/-- Back from the second `memcpy`: item `i` in its slot. -/
structure AfterM2 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 89)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 48
  tr : TR m i st.data
  fix : Fix m (i + 1) st.data.dmem

omit [Host] in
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

/-- **The second `memcpy`**: item `i`'s state into its slot. -/
theorem mStep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hA : AfterL k m i st) :
    Eventually (step1 Host.exe) (fun st' => AfterM2 k m i st') st := by
  have hfx := hA.fix
  have hkp := hfx.kept
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hkG : Mapped st.data.dmem (G m) 592 := hpre.kMap.of_kept hkp
  have hge := hA.tr.ge
  have hle : i ≤ eOf m := Nat.le_of_lt hA.tr.lt
  have hN : 200 * (i - sOf m) + 200 ≤ outN m := by have := hA.tr.lt; unfold outN; omega
  let E := Env.ofMachine st.data [(G m, 592)] (fun _ => 0) (Host.addrOf (k + 89)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkG, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hcs⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (48 - 40)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 592) (lo := 40) (hi := 48) rfl (hpre.kNw.mono (by decide)) (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfx1 := fix_step hpre hle hfx (fun p h => free_lo hpre (by decide) h) hf1 hk1
  have hln1 : ∀ l < 25, word st1.data.dmem (G m + BitVec.ofNat 64 (328 + 8 * l)) = laneOut m i l := fun l hl => by
    rw [hf1.word (a := G m + BitVec.ofNat 64 (328 + 8 * l)) fun j hj => by range_omega]; exact hA.ln l hl
  have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := hm1.calleeSaved hcs
  have htr1 : TR m i st1.data := ⟨hge, hA.tr.lt, (hcs1 .r12 rfl).trans hA.tr.r12, (hcs1 .r13 rfl).trans hA.tr.r13,
    (hcs1 .rbx rfl).trans hA.tr.rbx, (hcs1 .rbp rfl).trans hA.tr.rbp, by rw [hcs1 .r14 rfl]; exact hA.tr.r14,
    (hcs1 .r15 rfl).trans hA.tr.r15, hm1.df.trans hA.tr.df⟩
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hdst : Memcpy.dst st1.data = outOf m + BitVec.ofNat 64 (200 * i) := (hm1.regs .rdi _ hdi).trans hA.tr.r12
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 328 := (hm1.regs .rsi _ hsi).trans hA.tr.r13
  have hlen : Memcpy.len st1.data = 200 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hzone : Memcpy.zone st1.data = G m + BitVec.ofNat 64 0 := by
    unfold Memcpy.zone; rw [hsp1, BitVec.add_sub_cancel, BitVec.add_zero]
  have hse := slot_eq hge
  have hkG1 : Mapped st1.data.dmem (G m) 592 := hkG.of_kept hk1
  have hmO : Mapped st1.data.dmem (outOf m + BitVec.ofNat 64 (200 * i)) 200 := by
    rw [← hse]; exact ((hpre.oMap.of_kept hkp).of_kept hk1).shift (by omega)
  have hnO : NoWrap (outOf m + BitVec.ofNat 64 (200 * i)) 200 := by
    rw [← hse]; exact hpre.oNw.shift (by omega) (by omega)
  have hpreC : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hmO
    · rw [hdst, hlen]; exact hnO
    · rw [hsrc, hlen]; exact hkG1.shift (by decide)
    · rw [hsrc, hlen]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hsrc, hlen, ← hse]
      exact hpre.oK.shift hpre.oNw hpre.kNw (by omega) (by decide) (by decide) (by decide)
    · rw [hzone]; exact hkG1.shift (by decide)
    · rw [hzone]; exact hpre.kNw.shift (by decide) (by decide)
    · rw [hdst, hzone, hlen, ← hse]
      exact hpre.oK.shift hpre.oNw hpre.kNw (by omega) (by decide) (by decide) (by decide)
    · rw [hsrc, hzone, hlen]; exact apG hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1]; exact al40 hpre
    · rw [htr1.df]; exact hpre.df
  refine call_leaf hpc1 hmc hpreC fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hb, _, hfr, hsv⟩ := hQ
  rw [hdst, hsrc, hlen] at hb
  rw [hdst, hlen, hzone, BitVec.add_zero] at hfr
  exact ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), htr1.saved hsv,
    fix_next hpre hge hA.tr.lt hfx1 hln1 hb (hkG1.shift (by decide)) (hmO.of_kept hsv.2.1) hfr hsv.2.1⟩

/-- **The next item**, or the return past the range's end. -/
theorem fStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : AfterM2 k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ OHead k m (i + 1) st') st := by
  have hfx := hA.fix
  have hkp := hfx.kept
  have hkG : Mapped st.data.dmem (G m) 592 := hpre.kMap.of_kept hkp
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hlt := hA.tr.lt
  let E := Env.ofMachine st.data [(G m, 592)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hkG, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi0, h110⟩, hbx0⟩, hsp0⟩, hm0⟩, hsp1⟩, hbx1⟩, h121⟩, h131⟩, h141⟩, h151⟩, hbp1⟩, hm1⟩ := hok
  have hlw : ∀ o, o + 8 ≤ 592 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h =>
    load_eq (r := 0) rfl hkG h
  have hcnd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r15) (.load 0 72 8))).eval E = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [hlw 72 (by decide), hfx.e, show (Sym.reg .r15).eval E = _ from hA.tr.r15] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      exact h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h'))
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
  refine walk_then hp wF hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcnd _ hc.1).mp rfl
    exact ⟨hpc', by have := hA.tr.ge; omega, by omega, (hm'.regs .rsi _ hsi0).trans hA.tr.r15,
      (hm'.regs .r11 _ h110).trans hA.tr.rbx, (hm'.regs .rbx _ hbx0).trans hA.tr.rbp,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 48), hm'.df.trans hA.tr.df, by rw [Match.dmem_eq hm' hwf hm0]; exact hfx⟩
  · have hn : i + 1 = eOf m := by
      have := hcnd _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl hkG hfx.ret hsp1 hpc'
    refine ⟨hpcR, hspR, fun j h1 h2 l hl => by rw [hd]; exact hfx.done j h1 (by omega) l hl, ?_, ?_⟩
    · rw [hd]
      have hf := hfx.frame
      rw [hn] at hf
      exact hf
    · refine ⟨fun r hr => ?_, hd ▸ hfx.kept, hm'.df.trans (hA.tr.df)⟩
      have hsv : ∀ q < 6, ∀ x, Sym.load 0 (536 + 8 * q) 8 = x → wF.S1.reg (svR.getD q .rbx) = some x →
          st'.data.regs.get64 (svR.getD q .rbx) = m.regs.get64 (svR.getD q .rbx) := fun q hq x hx h => by
        rw [hm'.regs _ _ h, ← hx, hlw _ (by omega)]
        exact hfx.sv q hq
      cases r <;> simp [calleeSaved] at hr
      · exact hsv 0 (by decide) _ rfl hbx1
      · exact hsv 5 (by decide) _ rfl hbp1
      · exact hsv 1 (by decide) _ rfl h121
      · exact hsv 2 (by decide) _ rfl h131
      · exact hsv 3 (by decide) _ rfl h141
      · exact hsv 4 (by decide) _ rfl h151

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

/-- **A step of the loop**: each point to the next, or the return. -/
theorem ph_step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hlc : Spec (Labels.label lcL) LanesOfCells.Pre LanesOfCells.Post) {m : MachineData} (hpre : Pre m) (n : Nat)
    (st : MachineState) (h : ∃ i, Ph k m i n st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ ∃ n' < n, ∃ i, Ph k m i n' st') st := by
  obtain ⟨i, h⟩ := h
  rcases h with ⟨hn, hH⟩ | ⟨c, hc, hn, hH⟩ | ⟨c, hc, hn, hH⟩ | ⟨c, hc, hn, hH⟩ | ⟨hn, hH⟩ | ⟨hn, hH⟩ | ⟨hn, hH⟩ |
    ⟨hn, hH⟩
  · have := hH.lt
    exact Eventually.mono (outer hp hpre st hH) fun st' h' =>
      .inr ⟨_, by omega, i, .inr (.inl ⟨0, by decide, rfl, h'⟩)⟩
  · have := hH.lt
    exact Eventually.mono (stepA hp hpre st hH) fun st' h' => h'.elim
      (fun h' => .inr ⟨_, by omega, i, .inr (.inr (.inl ⟨c, hc, rfl, h'⟩))⟩)
      (fun h' => .inr ⟨_, by omega, i, .inr (.inr (.inr (.inl ⟨c, hc, rfl, h'⟩)))⟩)
  · have := hH.hd.lt
    exact Eventually.mono (stepB hp hpre st hH) fun st' h' =>
      .inr ⟨_, by omega, i, .inr (.inr (.inr (.inl ⟨c, hc, rfl, h'⟩)))⟩
  · have := hH.hd.lt
    exact Eventually.mono (stepC hp hpre st hH) fun st' h' => h'.elim
      (fun ⟨hc', h'⟩ => .inr ⟨_, by omega, i, .inr (.inl ⟨c + 1, hc', rfl, h'⟩)⟩)
      (fun ⟨hc', h'⟩ => .inr ⟨_, by omega, i, .inr (.inr (.inr (.inr (.inl ⟨rfl, h'⟩))))⟩)
  · have := hH.lt
    exact Eventually.mono (m1Step hmc hpre st hH) fun st' h' =>
      .inr ⟨_, by omega, i, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h'⟩)))))⟩
  · have := hH.tr.lt
    exact Eventually.mono (lStep hp hlc hpre st hH) fun st' h' =>
      .inr ⟨_, by omega, i, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h'⟩))))))⟩
  · have := hH.tr.lt
    exact Eventually.mono (mStep hp hmc hpre st hH) fun st' h' =>
      .inr ⟨_, by omega, i, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h'⟩))))))⟩
  · have := hH.tr.lt
    exact Eventually.mono (fStep hp hpre st hH) fun st' h' => h'.elim .inl
      (fun h' => .inr ⟨_, by omega, i + 1, .inl ⟨rfl, h'⟩⟩)

/-- **The contract**: placed anywhere, the task writes each item's keccak input state into its slot. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hlc : Spec (Labels.label lcL) LanesOfCells.Pre LanesOfCells.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  exact Eventually.bind (entry hp hpre) fun st h => h.elim (fun hr => .done _ hr) fun hO =>
    Sym.loop (Q := Ret m) (fun n st => ∃ i, Ph k m i n st) (ph_step hp hmc hlc hpre) ⟨sOf m, .inl ⟨rfl, hO⟩⟩

end

end

end X86.Pilot.KeccakInputsTask
