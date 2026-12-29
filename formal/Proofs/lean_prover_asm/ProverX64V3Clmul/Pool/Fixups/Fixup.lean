module

public import ProverX64V3Clmul.Pool.Fixups.FixArms
public import ProverX64V3Clmul.Pool.Fixups.Probe

/-!
# A fixup (x86-64)

`fix_spec`: from a fixup's head (`L12`, directive `94`), R8 at fixup `i` of a segment whose output
holds its fixups and overlay (`SegAt`), the machine adds the fixup's delta to its count
(`FixPost`, `rmw32`) and goes on to the next fixup, or to the segment's end (`L33`, `284`) after
the last; or it panics.

The run: the head (`wFix`: the cell, its hash and `h2`), the probe (`probe_spec`, the cell's bucket
`RawTable.find`), the dispatch (`wDisp`: the delta to the frame, the jump through the table to the
arm of the fixup's table), the arm (`arm24_spec`, `armSet_spec`, `armK_spec`) and the count
(`cnt_step`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop bucketAt FixupAt RawTableAt CountAt SegFixupsAt
  SegFixupsReads JTEntryAt fixupsJT fixupsArm addrOf rmw32 get?_rmw32 rowSize countOff FieldOk)
open ProverAsm.Model.Segments (RawTable Over Segment Fixup foldHash h2)

@[expose] public section

/-- Code offset of the frame's word holding table `tb`'s chunks' buffer (`Set`'s is in R9). -/
def cpOff (tb : Nat) : Nat := [112, 120, 0, 128, 136, 104].getD tb 0

/-- The directive of the arm of table `tb` (`fixupsArm tb`'s label). -/
def armIdx (tb : Nat) : Nat := [147, 231, 193, 208, 170, 256].getD tb 0

/-- What a segment's fixups read, from a run from `m`, in memory `d`: the output `o` holds the
segment's fixups and overlay (`SegFixupsAt`), none of those bytes the last address and all outside
the frame; the jump table, not wrapping and outside the frame; the counts mapped, not the last address, outside the frame and apart
from those reads; the frame's
words of the chunks' buffers and of the fixups' end. -/
structure SegAt [Kraken.Labels] (m : MachineData) (d : DataMem) (o : BitVec 64) (s : Segment)
    (fp ctrl : BitVec 64) (t : RawTable Over) (cp : Nat → BitVec 64) (nch : Nat → Nat)
    (addr : Nat → BitVec 64) (l : List (BitVec 64 × Nat)) : Prop where
  seg : SegFixupsAt d o s fp ctrl t cp nch addr l
  reads : ∀ p, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch p →
    p.toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m p
  jt : ∀ i < 6, JTEntryAt d i
  jtNw : NoWrap (addrOf fixupsJT) 24
  jtA : ∀ q < 24, ¬ InFrame m (addrOf fixupsJT + BitVec.ofNat 64 q)
  counts : ∀ i < s.fixups.size, Mapped d (addr i) 4 ∧
    ∀ q < 4, (addr i + BitVec.ofNat 64 q).toNat + 1 < 2 ^ 64 ∧
      ¬ InFrame m (addr i + BitVec.ofNat 64 q)
  slots : ∀ tb < 6, tb ≠ 2 → WordAt d (fr m (cpOff tb + 8)) 8 (cp tb).toNat
  fend : WordAt d (fr m 152) 8 (fp + BitVec.ofNat 64 (12 * s.fixups.size)).toNat
  apart : ∀ p, (SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch p ∨
    InRange (addrOf fixupsJT) 24 p) → ∀ j < s.fixups.size, ¬ InRange (addr j) 4 p

/-- The bytes that a segment's fixups use are among those a run may use: what they read (`SegFixupsReads`, the jump table), and
the `n` counts, read and written. -/
structure SegIn [Kraken.Labels] (Rd Wr : BitVec 64 → Prop) (o fp ctrl : BitVec 64) (n mask : Nat)
    (cp : Nat → BitVec 64) (nch : Nat → Nat) (addr : Nat → BitVec 64) : Prop where
  rd : ∀ p, (SegFixupsReads o fp ctrl n mask cp nch p ∨ InRange (addrOf fixupsJT) 24 p) → Rd p
  rw : ∀ i < n, ∀ q < 4, Rd (addr i + BitVec.ofNat 64 q) ∧ Wr (addr i + BitVec.ofNat 64 q)

end

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- The fixup's bytes: mapped, not wrapping, apart from the frame. -/
theorem fixup_region [Kraken.Labels] {m : MachineData} {d : DataMem} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (h : SegAt m d o s fp ctrl t cp nch addr l) (hnf : NoWrap (stackBelow m 208) 216) {i : Nat}
    (hi : i < s.fixups.size) :
    Mapped d (fp + BitVec.ofNat 64 (12 * i)) 10 ∧ NoWrap (fp + BitVec.ofNat 64 (12 * i)) 10 ∧
      Apart (stackBelow m 208) 216 (fp + BitVec.ofNat 64 (12 * i)) 10 := by
  have hr : ∀ q < 10, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch
      (fp + BitVec.ofNat 64 (12 * i) + BitVec.ofNat 64 q) := fun q hq ↦
    .inr (.inr (.inr (.inl ⟨i, hi, inRange_self_add hq (by decide)⟩)))
  have hf := h.seg.fixup i hi
  refine ⟨fun q hq ↦ ?_, noWrap_of_low fun q hq ↦ (h.reads _ (hr q hq)).1,
    apart_of_bytes hnf (by decide) (by decide) fun q hq ↦ (h.reads _ (hr q hq)).2⟩
  -- The row, the cell, the place and the table are words of the fixup.
  rcases (by omega : q < 4 ∨ (4 ≤ q ∧ q < 8) ∨ q = 8 ∨ q = 9) with hq | ⟨hq1, hq2⟩ | rfl | rfl
  · exact hf.row.1 q hq
  · have := hf.cell.1 (q - 4) (by omega)
    rwa [ProverAsm.Runtime.add_ofNat_ofNat _ (show 4 + (q - 4) = q by omega)] at this
  · have := hf.field.1 0 (by decide)
    rwa [ProverAsm.Runtime.add_ofNat_ofNat _ (show 8 + 0 = 8 from rfl)] at this
  · have := hf.table.1 0 (by decide)
    rwa [ProverAsm.Runtime.add_ofNat_ofNat _ (show 9 + 0 = 9 from rfl)] at this

/-- **A fixup's head** (`L12`): from fixup `i`'s address in R8 and `Fold`'s constant in RBX, at
the probe's first group (`L13`) with the cell's probe's facts (`ProbeAt`), RDI the cell's hash, R14
zero, memory, `fixKeep` and R8 kept. -/
theorem fix_head (hp : Placed code k) {m : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 94)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    (h : SegAt m st.data.dmem o s fp ctrl t cp nch addr l)
    (hSI : SegIn Rd Wr o fp ctrl s.fixups.size t.mask cp nch addr) {i : Nat} (hi : i < s.fixups.size)
    (hrbx : reg st.data .rbx = foldC) (hrbp : reg st.data .rbp = ctrl)
    (hr10 : reg st.data .r10 = BitVec.ofNat 64 t.mask)
    (hr8 : reg st.data .r8 = fp + BitVec.ofNat 64 (12 * i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 102) ∧
      FSame m st.data st'.data ∧ (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ProbeAt m t ctrl s.fixups[i].cell st'.data ∧
      reg st'.data .rdi = BitVec.ofNat 64 (foldHash s.fixups[i].cell) ∧
      reg st'.data .r14 = 0#64 ∧ reg st'.data .r8 = reg st.data .r8 ∧
      ∀ r ∈ fixKeep, reg st'.data r = reg st.data r)) st := by
  set p := fp + BitVec.ofNat 64 (12 * i) with hpdef
  set f := s.fixups[i] with hfdef
  have hfx : FixupAt st.data.dmem p f := h.seg.fixup i hi
  obtain ⟨hpm, hpnw, hpap⟩ := fixup_region h hnf hi
  let env := fenv m st.data [(p, 10)] [1]
  have hwf : env.WFRo := fenv_wf hf hnf (by simpa using ⟨hpm, hpnw, hpap⟩) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hfr fun q hq ↦
    hSI.rd _ (.inl (.inr (.inr (.inr (.inl ⟨i, hi, inRange_self_add hq (by decide)⟩)))))
  have hb1 : env.base 1 = p := fenv_base (r := 0) rfl
  have hm : Match env fixS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩
      ⟨fenv_rsp hrsp, fenv_ptr (r := 0) rfl (by show reg st.data .r8 = _; simp [hr8, hpdef]),
        trivial⟩ trivial trivial trivial
  have hcellLt : f.cell < 2 ^ 32 := by have := wordAt_lt hfx.cell; omega
  have hcell : env.load 1 4 4 = BitVec.ofNat 64 f.cell :=
    load_eval (by rw [hb1]; exact hfx.cell)
  have hok := wFix_ok
  rw [wFix] at hok
  refine walk_good hp wFix (by simpa [Shaped] using hok) hwf hpc hm hf hnf hfr hin (fun _ h ↦ .inl h)
    fun lf _ hg st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  change Match env lf.S st1.data at hm1
  simp only [fixGood, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hstop, hlok⟩, hrdx⟩, hrdi⟩, hr14⟩, hr8'⟩, hmm1⟩ := hg
  rw [hstop] at hpc1
  obtain ⟨hrsp1, hf1, hout1, hfr1, hk1, hdf1⟩ := leaf_std hwf hm1 hnf hf (by decide) hlok
  have hsame : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ by
    by_cases hq : InFrame m q
    · have hq' := hq
      unfold InFrame InRange at hq'
      have := hfr1 _ hq' (.inr (Nat.zero_le _))
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at this
    · exact hout1 q hq
  have hkeep : ∀ r ∈ fixKeep, reg st1.data r = reg st.data r := hk1
  -- The probe's facts.
  have hagR : ∀ q, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q _ ↦ hsame q
  have hseg1 := h.seg.of_agree hagR
  -- the fixup's cell is in the overlay, so the overlay is allocated
  have hm0 : 0 < t.mask := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.seg.cell i hi)
    obtain ⟨n, -, j, hj, hb, -⟩ := h.seg.rep.reach _ v hv
    have hle := t.probeAt_le (foldHash s.fixups[i].cell) n
    exact h.seg.table.mask_pos (j := t.probeAt (foldHash s.fixups[i].cell) n + j) (by omega)
      (by rw [hb]; exact ProverAsm.Model.Segments.RawTable.h2_lt _)
  refine .done _ (.inr ⟨hpc1, ⟨fun q _ ↦ hsame q, fun j _ _ ↦ hsame _, hrsp1, hf1, hdf1⟩, hsame,
    ⟨hrsp1, hf1, hnf, (hkeep .rbp (by simp [fixKeep])).trans hrbp,
      (hkeep .r10 (by simp [fixKeep])).trans hr10, (hm1.regs .rdx _ hrdx).trans hcell,
      h2At_of_lanes hrbx hcell hcellLt (hm1.vregs .mm1 _ hmm1),
      hseg1.table.ctrlBytes hm0,
      fun j hj ↦ h.reads _ (.inr (.inr (.inr (.inr (.inl ⟨hm0, j, hj, rfl⟩))))),
      hseg1.table.emptyCtrl, hseg1.table.key, fun j hj hf q hq ↦ h.reads _ (.inr (.inr (.inr (.inr
        (.inr (.inl ⟨hseg1.table.mask_pos hj hf, _, Nat.and_le_right,
          .inl (inRange_self_add hq (by decide))⟩)))))),
      by have := wordAt_lt h.seg.table.mask; omega, hcellLt⟩,
    (hm1.regs .rdi _ hrdi).trans (eval_hashS hrbx hcell hcellLt), hm1.regs .r14 _ hr14,
    (hm1.regs .r8 _ hr8').trans (by
      show env.base 1 + BitVec.ofInt 64 0 = _
      rw [hb1, hr8]; exact BitVec.add_zero _), hkeep⟩)

omit [Host] in
/-- **The jump table's target** is the arm of the fixup's table. -/
theorem eval_jtTarget [Kraken.Labels] {env : Env} {tb : Nat}
    (hb3 : env.base 3 = addrOf fixupsJT) (htb : tblSym.eval env = BitVec.ofNat 64 tb)
    (htb6 : tb < 6) (hjt : JTEntryAt env.mem0 tb) : jtTarget.eval env = addrOf (fixupsArm tb) := by
  obtain ⟨v, hv, he⟩ := hjt
  have hload : env.load 3 (0 + 4 * tb) 4 = BitVec.ofNat 64 v :=
    load_eval (by rw [hb3, Nat.zero_add]; exact hv)
  have hoff : (BinOp.apply .mul .W64 (tblSym.eval env) (BitVec.ofNat 64 4)).toNat = 4 * tb := by
    rw [htb]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hlow : low .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  change addrOf fixupsJT + ext .W64 ((low .W32 (env.load 3 (0 + (BinOp.apply .mul .W64
    (tblSym.eval env) (BitVec.ofNat 64 4)).toNat) 4)).signExtend 64) = _
  rw [hoff, hload, hlow, ext_W64, BitVec.add_comm]
  exact he

/-- An arm's label is at its directive. -/
theorem arm_label (hp : Placed code k) {tb : Nat} (htb : tb < 6) :
    Kraken.Labels.label! (fixupsArm tb) = Host.addrOf (k + armIdx tb) := by
  refine hp.label ?_
  rcases (by omega : tb = 0 ∨ tb = 1 ∨ tb = 2 ∨ tb = 3 ∨ tb = 4 ∨ tb = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A fixup's dispatch** (`L18`): from the probe's hit at bucket `I`, the delta to the frame's
`u32` at region offset `20`, and the jump through the table to the arm of the fixup's table, there
`AtArm`. -/
theorem fix_disp (hp : Placed code k) {m st0 : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (h : SegAt m st0.dmem o s fp ctrl t cp nch addr l) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) (hSI : SegIn Rd Wr o fp ctrl s.fixups.size t.mask cp nch addr)
    {i : Nat} (hi : i < s.fixups.size) {I : Nat} (hI : I ≤ t.mask)
    (hj : ∃ j < t.mask + 16, (t.ctrl j).toNat < 0x80 ∧ I = j &&& t.mask) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 133)) (hs : FSame m st0 st.data)
    (hmem : ∀ q, st.data.dmem.get? q = st0.dmem.get? q)
    (hregs : ∀ r ∈ dispKeep, reg st.data r = reg st0 r) (hr9 : reg st.data .r9 = reg st0 .r9)
    (hr8 : reg st.data .r8 = fp + BitVec.ofNat 64 (12 * i))
    (h08 : reg st0 .r8 = fp + BitVec.ofNat 64 (12 * i)) (hrbp : reg st.data .rbp = ctrl)
    (hr11 : reg st.data .r11 = 0 - BitVec.ofNat 64 (48 * I)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + armIdx s.fixups[i].table) ∧
        AtArm m st0 s.fixups[i] ((t.val I).delta % 2 ^ 32) st'.data)) st := by
  set p := fp + BitVec.ofNat 64 (12 * i) with hpdef
  set f := s.fixups[i] with hfdef
  have hseg := h.seg.of_agree (d' := st.data.dmem) fun q _ ↦ hmem q
  have hfx : FixupAt st.data.dmem p f := hseg.fixup i hi
  obtain ⟨hpm, hpnw, hpap⟩ := fixup_region h hnf hi
  have hpm' : Mapped st.data.dmem p 10 := fun q hq ↦ by rw [hmem]; exact hpm q hq
  -- The delta's word.
  obtain ⟨j, hjl, hjf, hIj⟩ := hj
  have hmpos : 0 < t.mask := hseg.table.mask_pos hjl hjf
  have hdw : WordAt st.data.dmem (bucketAt ctrl I + 44#64) 4 ((t.val I).delta % 2 ^ 32) := by
    rw [hIj]; exact hseg.table.delta j hjl hjf
  have hdr : ∀ q < 4, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch
      (bucketAt ctrl I + 44#64 + BitVec.ofNat 64 q) := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inl ⟨hmpos, I, hI,
      .inr (inRange_self_add hq (by decide))⟩)))))
  -- The jump table.
  have hjt : ∀ j < 6, JTEntryAt st.data.dmem j := fun j hj ↦ by
    obtain ⟨v, hv, he⟩ := h.jt j hj
    refine ⟨v, hv.of_agree fun q _ ↦ hmem _, he⟩
  have hjm : Mapped st.data.dmem (addrOf fixupsJT) 24 := fun q hq ↦ by
    obtain ⟨v, hv, -⟩ := hjt (q / 4) (by omega)
    have := hv.1 (q % 4) (Nat.mod_lt _ (by decide))
    rwa [ProverAsm.Runtime.add_ofNat_ofNat _ (show 4 * (q / 4) + q % 4 = q by omega)] at this
  let env := fenv m st.data [(bucketAt ctrl I + 44#64, 4), (p, 10), (addrOf fixupsJT, 24)]
    [1, 2, 3]
  have hwf : env.WFRo := fenv_wf hs.frame hnf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hdw.1, noWrap_of_low fun q hq ↦ (h.reads _ (hdr q hq)).1,
        apart_of_bytes hnf (by decide) (by decide) fun q hq ↦ (h.reads _ (hdr q hq)).2⟩,
        ⟨hpm', hpnw, hpap⟩, ⟨hjm, h.jtNw,
        apart_of_bytes hnf (by decide) (by decide) h.jtA⟩⟩)
    (.inr fun r h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have hin : EnvIn Rd Wr env := fenv_in hfr (fun x hx q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hSI.rd _ (.inl (hdr q hq))
      · exact hSI.rd _ (.inl (.inr (.inr (.inr (.inl ⟨i, hi, inRange_self_add hq (by decide)⟩)))))
      · exact hSI.rd _ (.inr (inRange_self_add hq (by decide))))
    fun r h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hb1 : env.base 1 = bucketAt ctrl I + 44#64 := fenv_base (r := 0) rfl
  have hb2 : env.base 2 = p := fenv_base (r := 1) rfl
  have hb3 : env.base 3 = addrOf fixupsJT := fenv_base (r := 2) rfl
  have htabLt : f.table < 6 := hfx.tableLt
  have htab : env.load 2 9 1 = BitVec.ofNat 64 f.table := load_eval (by rw [hb2]; exact hfx.table)
  have htbl : tblSym.eval env = BitVec.ofNat 64 f.table := eval_zext8 htab (by omega)
  have hm : Match env dispS st.data :=
    match_ofMachine_ro (ro := [1, 2, 3]) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨fenv_rsp hs.rsp, fenv_ptr (r := 1) rfl (by
        show reg st.data .r8 = _
        rw [hr8, hpdef]
        exact (BitVec.add_zero _).symm), trivial⟩
      ⟨hb3, trivial⟩
      ⟨by
        show (tblSym.eval env).toNat < 6
        rw [htbl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htabLt, trivial⟩
      ⟨by
        show (mkAdd64 (.reg .rbp) (.reg .r11)).eval env = env.base 1 + _
        rw [eval_mkAdd64]
        show reg st.data .rbp + reg st.data .r11 = _
        rw [hrbp, hr11, hb1]
        exact delta_alias ctrl I, trivial⟩
  have hok := wDisp_ok
  rw [wDisp] at hok
  refine walk_good hp wDisp (by simpa [Shaped] using hok) hwf hpc hm hs.frame hnf hfr hin
    (fun _ h ↦ .inl h) fun lf _ hg st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  change Match env lf.S st1.data at hm1
  simp only [dispGood, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hlok⟩, hrdx⟩, hrdi⟩, hr14⟩, hr15⟩, hr8'⟩, hmem1⟩ := hg
  rw [hstop] at hpc1
  obtain ⟨hrsp1, hf1, hout1, hfr1, hk1, hdf1⟩ := leaf_std hwf hm1 hnf hs.frame (by decide) hlok
  -- The pc: the arm.
  have hpc' : st1.pc = Host.addrOf (k + armIdx f.table) := by
    have h1 : st1.pc = Int64.ofBitVec (jtTarget.eval env) := hpc1
    rw [h1, eval_jtTarget hb3 htbl htabLt (hjt _ htabLt), addrOf, Int64.ofBitVec_toBitVec]
    exact arm_label hp htabLt
  have hrow : env.load 2 0 4 = BitVec.ofNat 64 f.row := load0_eval (by rw [hb2]; exact hfx.row)
  have hrowLt : f.row < 2 ^ 32 := by have := wordAt_lt hfx.row; omega
  have hfield : env.load 2 8 1 = BitVec.ofNat 64 f.field := load_eval (by rw [hb2]; exact hfx.field)
  have hfieldLt : f.field < 256 := by have := wordAt_lt hfx.field; omega
  have hδ : env.load 1 0 4 = BitVec.ofNat 64 ((t.val I).delta % 2 ^ 32) :=
    load0_eval (by rw [hb1]; exact hdw)
  refine .done _ (.inr ⟨hpc', ⟨⟨fun q hq ↦ (hout1 q hq).trans (hs.out q hq),
    fun j hj1 hj2 ↦ (hfr1 j hj2 (.inr (by omega))).trans (hs.hi j hj1 hj2), hrsp1, hf1,
    hdf1.trans hs.df⟩, fun r hr ↦ (hk1 r hr).trans (hregs r hr), (hm1.regs .rdx _ hrdx).trans hr9,
    (hm1.regs .r8 _ hr8').trans ?_, (hm1.regs .rdi _ hrdi).trans (eval_zext8 hfield hfieldLt),
    (hm1.regs .r14 _ hr14).trans (eval_shr14 hrow hrowLt), (hm1.regs .r15 _ hr15).trans hrow,
    wordAt_of_write hm1 (r := 0) rfl (by decide) (fun q hq ↦ by
      rw [hmem1]; interval_cases q <;> rfl) (show (Sym.load 1 0 4).eval env = _ from hδ) (Nat.mod_lt _ (by decide)) (by decide),
    hrowLt⟩⟩)
  show env.base 2 + BitVec.ofInt 64 0 = _
  rw [hb2, h08]
  exact BitVec.add_zero _

/-- **A fixup's arm**: from the arm of its table, at the count's update with its count's address
(`CountAt`). -/
theorem fix_arm (hp : Placed code k) {m st0 : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (h : SegAt m st0.dmem o s fp ctrl t cp nch addr l) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m) (hSI : SegIn Rd Wr o fp ctrl s.fixups.size t.mask cp nch addr)
    (hr9 : reg st0 .r9 = cp 2) {i : Nat} (hi : i < s.fixups.size) {δ : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + armIdx s.fixups[i].table))
    (ha : AtArm m st0 s.fixups[i] δ st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
      AtCnt m st0 (addr i) δ st'.data)) st := by
  have hs := ha.same
  obtain ⟨hc, hfo, dp, len, hdp, hlen, -, haddr⟩ := h.seg.count i hi
  have htb := (h.seg.fixup i hi).tableLt
  have hrd : ∀ p, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch p →
      p.toNat + 1 < 2 ^ 64 ∧ ¬ InFrame m p := h.reads
  have hrd' : ∀ p, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch p → Rd p := fun p hp ↦ hSI.rd p (.inl hp)
  generalize s.fixups[i] = f at *
  -- The chunk's entry: read, so outside the frame and as at the head.
  have hent : ∀ q < 16, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch
      (entAddr (cp f.table) (f.row / 2 ^ 14) + BitVec.ofNat 64 q) := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr ⟨f.table, htb, _, hc, inRange_self_add hq (by decide)⟩)))))
  have hag : ∀ q < 16, st.data.dmem.get? (entAddr (cp f.table) (f.row / 2 ^ 14) +
      BitVec.ofNat 64 q) = st0.dmem.get? (entAddr (cp f.table) (f.row / 2 ^ 14) +
      BitVec.ofNat 64 q) := fun q hq ↦ hs.out _ (hrd _ (hent q hq)).2
  have hdp' : WordAt st.data.dmem (entAddr (cp f.table) (f.row / 2 ^ 14)) 8 dp :=
    hdp.of_agree fun q hq ↦ hag q (by omega)
  have hlen' : WordAt st.data.dmem (entAddr (cp f.table) (f.row / 2 ^ 14) + 8#64) 8 len := by
    have hx : 24 * (f.row / 2 ^ 14) + 8 + 8 = 24 * (f.row / 2 ^ 14) + 16 := by omega
    rw [entAddr, ProverAsm.Runtime.add_ofNat_ofNat _ hx]
    refine hlen.of_agree fun q hq ↦ ?_
    have := hag (8 + q) (by omega)
    rw [entAddr, ProverAsm.Runtime.add_ofNat_ofNat _ (show 24 * (f.row / 2 ^ 14) + 8 + (8 + q) =
      24 * (f.row / 2 ^ 14) + 16 + q by omega)] at this
    rwa [ProverAsm.Runtime.add_ofNat_ofNat (cp f.table) rfl]
  have hreg : Mapped st.data.dmem (entAddr (cp f.table) (f.row / 2 ^ 14)) 16 ∧
      NoWrap (entAddr (cp f.table) (f.row / 2 ^ 14)) 16 ∧
      Apart (stackBelow m 208) 216 (entAddr (cp f.table) (f.row / 2 ^ 14)) 16 := by
    refine ⟨fun q hq ↦ ?_, noWrap_of_low fun q hq ↦ (hrd _ (hent q hq)).1,
      apart_of_bytes hnf (by decide) (by decide) fun q hq ↦ (hrd _ (hent q hq)).2⟩
    rcases Nat.lt_or_ge q 8 with hq8 | hq8
    · exact hdp'.1 q hq8
    · have := hlen'.1 (q - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (q - 8) = q by omega] at this
  have hentR : ∀ q < 16, Rd (entAddr (cp f.table) (f.row / 2 ^ 14) + BitVec.ofNat 64 q) := fun q hq ↦ hrd' _ (hent q hq)
  -- The frame's word of the chunks' buffer.
  have hslot : ∀ tb < 6, tb ≠ 2 → WordAt st.data.dmem (fr m (cpOff tb + 8)) 8 (cp tb).toNat :=
    fun tb htb6 htb2 ↦ (h.slots tb htb6 htb2).of_agree fun q hq ↦ by
      have hc8 : 64 ≤ cpOff tb + 8 ∧ cpOff tb + 8 + 8 ≤ 216 := by
        rcases (by omega : tb = 0 ∨ tb = 1 ∨ tb = 2 ∨ tb = 3 ∨ tb = 4 ∨ tb = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [cpOff]
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact hs.hi _ (by omega) (by omega)
  have hfo' := hfo
  simp only [FieldOk] at hfo'
  -- The count's address, by the table.
  have hcnt : ∀ {a : BitVec 64}, a = addr i →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
        AtCnt m st0 a δ st'.data)) st →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
        AtCnt m st0 (addr i) δ st'.data)) st := fun he hx ↦ he ▸ hx
  have h24 : f.table ≠ 2 → f.table ≠ 5 →
      addr i = BitVec.ofNat 64 (dp + 24 * (f.row % 2 ^ 14) + (8 + 4 * f.field)) := fun h2 h5 ↦ by
    rw [haddr, rowSize, countOff, ite_eq_right h2, ite_eq_right h5, ite_eq_right h2,
      ite_eq_right h5]
  rcases (by omega : f.table = 0 ∨ f.table = 1 ∨ f.table = 2 ∨ f.table = 3 ∨ f.table = 4 ∨
    f.table = 5) with htb' | htb' | htb' | htb' | htb' | htb'
  · rw [htb'] at hpc hreg hentR hdp' hfo'
    simp only [armIdx] at hpc
    exact hcnt (h24 (by omega) (by omega)).symm
      (arm24_spec hp wArm0 (by have := wArm0_ok; rwa [wArm0] at this) hpc hnf hfr ha
        (hslot 0 (by decide) (by decide)) hreg hentR hdp' (by simpa using hfo'))
  · rw [htb'] at hpc hreg hentR hdp' hfo'
    simp only [armIdx] at hpc
    exact hcnt (h24 (by omega) (by omega)).symm
      (arm24_spec hp wArm1 (by have := wArm1_ok; rwa [wArm1] at this) hpc hnf hfr ha
        (hslot 1 (by decide) (by decide)) hreg hentR hdp' (by simpa using hfo'))
  · rw [htb'] at hpc hreg hentR hdp'
    simp only [armIdx] at hpc
    refine hcnt ?_ (armSet_spec hp hpc hnf hfr ha hr9 hreg hentR hdp')
    rw [haddr, htb']
    simp only [rowSize, countOff, ite_true]
  · rw [htb'] at hpc hreg hentR hdp' hfo'
    simp only [armIdx] at hpc
    exact hcnt (h24 (by omega) (by omega)).symm
      (arm24_spec hp wArm3 (by have := wArm3_ok; rwa [wArm3] at this) hpc hnf hfr ha
        (hslot 3 (by decide) (by decide)) hreg hentR hdp' (by simpa using hfo'))
  · rw [htb'] at hpc hreg hentR hdp' hfo'
    simp only [armIdx] at hpc
    exact hcnt (h24 (by omega) (by omega)).symm
      (arm24_spec hp wArm4 (by have := wArm4_ok; rwa [wArm4] at this) hpc hnf hfr ha
        (hslot 4 (by decide) (by decide)) hreg hentR hdp' (by simpa using hfo'))
  · rw [htb'] at hpc hreg hentR hdp'
    simp only [armIdx] at hpc
    refine hcnt ?_ (armK_spec hp hpc hnf hfr ha (hslot 5 (by decide) (by decide)) hreg hentR hdp')
    rw [haddr, htb']
    simp only [rowSize, countOff]
    rfl

/-- The delta fixup `i` of `s` adds: its cell's overlay entry's, as a `u32`. -/
@[expose] def deltaOf (s : Segment) (i : Nat) (hi : i < s.fixups.size) : Nat :=
  ((s.overlay s.fixups[i].cell).map (·.delta)).getD 0 % 2 ^ 32

/-- **A fixup**: from its head (`L12`) with R8 at fixup `i`, its delta added to its count
(`FixPost`), then the next fixup's head, or the segment's end (`L33`) after the last; or a
panic. -/
theorem fix_spec (hp : Placed code k) {m : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 94)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    (h : SegAt m st.data.dmem o s fp ctrl t cp nch addr l)
    (hSI : SegIn Rd Wr o fp ctrl s.fixups.size t.mask cp nch addr) {i : Nat} (hi : i < s.fixups.size)
    (hrbx : reg st.data .rbx = foldC) (hrbp : reg st.data .rbp = ctrl)
    (hr10 : reg st.data .r10 = BitVec.ofNat 64 t.mask) (hr9 : reg st.data .r9 = cp 2)
    (hr8 : reg st.data .r8 = fp + BitVec.ofNat 64 (12 * i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨
      (FixPost m st.data (addr i) (deltaOf s i hi) st'.data ∧
        st'.pc = if i + 1 = s.fixups.size then Host.addrOf (k + 284)
          else Host.addrOf (k + 94))) st := by
  -- The cell's bucket.
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.seg.cell i hi)
  obtain ⟨I, hfind, -, hval⟩ :=
    ProverAsm.Model.Segments.RawTable.find_of_mem h.seg.rep hv
  have hI : I ≤ t.mask := by
    have := ProverAsm.Model.Segments.RawTable.probe_some t _ _ _ _ I Nat.and_le_right hfind
    obtain ⟨p, -, j, -, -, rfl⟩ := this
    exact Nat.and_le_right
  have hm0 : 0 < t.mask := by
    obtain ⟨j, hj, hf, -⟩ := find_full hfind
    exact h.seg.table.mask_pos hj hf
  have hδ : (t.val I).delta % 2 ^ 32 = deltaOf s i hi := by
    simp [deltaOf, hv, hval]
  -- The count's word.
  obtain ⟨ham, haA⟩ := h.counts i hi
  have haw : NoWrap (addr i) 4 := noWrap_of_low fun q hq ↦ (haA q hq).1
  have hap : Apart (stackBelow m 208) 216 (addr i) 4 :=
    apart_of_bytes hnf (by decide) (by decide) fun q hq ↦ (haA q hq).2
  refine Eventually.bindR (fix_head hp hpc hrsp hf hnf hfr h hSI hi hrbx hrbp hr10 hr8)
    fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hs1, hmem1, hA1, hrdi1, hr141, hr81, hk1⟩
  · exact .done _ (.inl h1)
  refine Eventually.bindR (probe_spec hp hpc1 hA1 hfr
    ⟨fun j hj ↦ hSI.rd _ (.inl (.inr (.inr (.inr (.inr (.inl ⟨hm0, j, hj, rfl⟩)))))),
      fun I hI q hq ↦ hSI.rd _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hm0, I, hI,
        .inl (inRange_self_add hq (by decide))⟩)))))))⟩ hrdi1 hr141 hfind) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hps, hr112⟩
  · exact .done _ (.inl h2)
  obtain ⟨hd2, hrsp2, hk2, -, hdf2⟩ := hps
  have hmem2 : ∀ q, st2.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ by rw [hd2, hmem1]
  have hs2 : FSame m st.data st2.data :=
    ⟨fun q _ ↦ hmem2 q, fun j _ _ ↦ hmem2 _, hrsp2.trans hs1.rsp, fun q hq ↦ by
      rw [hmem2]; exact hf q hq, hdf2.trans hs1.df⟩
  have hreg2 : ∀ r ∈ fixKeep, reg st2.data r = reg st.data r := fun r hr ↦
    (hk2 r (by
      simp only [fixKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [probeKept])).trans
      (hk1 r hr)
  have hr82 : reg st2.data .r8 = reg st.data .r8 := (hk2 .r8 (by simp [probeKept])).trans hr81
  refine Eventually.bindR (fix_disp hp h hnf hfr hSI hi hI (find_full hfind) hpc2 hs2 hmem2
    (fun r hr ↦ hreg2 r (by
      simp only [dispKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fixKeep]))
    (hreg2 .r9 (by simp [fixKeep])) (hr82.trans hr8) hr8
    ((hreg2 .rbp (by simp [fixKeep])).trans hrbp) hr112) fun st3 h3 ↦ ?_
  rcases h3 with h3 | ⟨hpc3, hA3⟩
  · exact .done _ (.inl h3)
  refine Eventually.bindR (fix_arm hp h hnf hfr hSI hr9 hi hpc3 hA3) fun st4 h4 ↦ ?_
  rcases h4 with h4 | ⟨hpc4, hC4⟩
  · exact .done _ (.inl h4)
  refine (cnt_step hp hnf hfr hpc4 (hSI.rw i hi) hC4 h.fend ham haw hap).monoR fun st5 ⟨hP, hpc5⟩ ↦ .inr ⟨?_, ?_⟩
  · rw [← hδ]; exact hP
  · rw [hpc5, hr8]
    have hlow := h.seg.fpLow
    congr 1
    apply propext
    rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · intro he
      rw [← he, show 12 * (i + 1) = 12 * i + 12 by omega]

omit [Host] in
/-- **A segment's reads survive its fixups**: after a fixup of the segment (`FixPost`), the segment's
facts hold of the new memory. -/
theorem SegAt.after_fix [Kraken.Labels] {m st0 st : MachineData} {o : BitVec 64} {s : Segment}
    {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (h : SegAt m st0.dmem o s fp ctrl t cp nch addr l) {j : Nat} (hj : j < s.fixups.size)
    {δ : Nat} (hP : FixPost m st0 (addr j) δ st) :
    SegAt m st.dmem o s fp ctrl t cp nch addr l := by
  -- Outside the frame and the count, memory is as before.
  have hag : ∀ p, ¬ InFrame m p → ¬ InRange (addr j) 4 p → st.dmem.get? p = st0.dmem.get? p :=
    fun p hf ha ↦ by rw [hP.out p hf, get?_rmw32, ite_eq_right ha]
  have hjt : ∀ p, InRange (addrOf fixupsJT) 24 p → st.dmem.get? p = st0.dmem.get? p := fun p hp ↦
    hag p (by
      have := h.jtA (p - addrOf fixupsJT).toNat hp
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact this) (h.apart p (.inr hp) j hj)
  have hfr : ∀ o', 64 ≤ o' → ∀ n v, o' + n ≤ 216 → WordAt st0.dmem (fr m o') n v →
      WordAt st.dmem (fr m o') n v := fun o' ho n v hn hw ↦ hw.of_agree fun q hq ↦ by
    rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
    exact hP.hi _ (by omega) (by omega)
  refine ⟨h.seg.of_agree fun p hp ↦ hag p (h.reads p hp).2 (h.apart p (.inl hp) j hj), h.reads,
    fun i hi ↦ ?_, h.jtNw, h.jtA, fun i hi ↦ ⟨fun q hq ↦ ?_, (h.counts i hi).2⟩, fun tb htb h2 ↦ ?_,
    hfr 152 (by decide) 8 _ (by decide) h.fend, h.apart⟩
  · obtain ⟨v, hv, he⟩ := h.jt i hi
    exact ⟨v, hv.of_agree fun q hq ↦ hjt _ (by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact inRange_self_add (by omega) (by decide)), he⟩
  · have hn := ((h.counts i hi).2 q hq).2
    rw [hP.out _ hn, get?_rmw32]
    split
    · rfl
    · exact (h.counts i hi).1 q hq
  · refine hfr _ ?_ 8 _ ?_ (h.slots tb htb h2) <;>
      rcases (by omega : tb = 0 ∨ tb = 1 ∨ tb = 2 ∨ tb = 3 ∨ tb = 4 ∨ tb = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [cpOff]

end

end ProverX64V3Clmul.Pool.Fixups
