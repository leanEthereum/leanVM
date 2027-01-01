module

public import NativeRustcVmX64.Layout.ColumnKappas.Exec
public import NativeRustcVmX64.Layout.Common
public import NativeVm.Math.Layout
public import Bridge.Elf.X64.Spec.Mem

/-!
# `column_kappas` on x86-64

**`columnKappas_spec`**: the function fills a `[usize; COLUMN_COUNT]` in its frame and copies it out. Column `c`'s
log-size comes from its source `srcOf c` (`colSym`): the first 71 columns are stored one by one (`start`), the `KECCAK`
table's, all of its height, eight at a time (`loop`), then `memcpy` copies the array (`finish`).
-/

namespace NativeRustcVmX64.Layout.ColumnKappas

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnKappas NativeVm.Model
open NativeVm.Math.Layout (kapF columnKappas_getD columnKappas_size')
open NativeRustcVm (wordOf wordsOf WordAt WordsAt)
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVm.Layout (kappasBytes natWords columnCountW srcOf srcNat kapF_eq srcOf_le kapF_keccak)

public section

/-- The output's address, the heights' and the frame's. -/
private abbrev out (m : MachineData) := reg m .rdi
private abbrev ht (m : MachineData) := reg m .rcx
private abbrev fb (m : MachineData) := stackBelow m F
/-- The six heights. -/
private abbrev hs (m : MachineData) := natsOf m (ht m) nTables
/-- Column `c`'s log-size. -/
private abbrev w (m : MachineData) (c : Nat) := (kapF (reg m .rsi).toNat (reg m .rdx).toNat (hs m) c).toUInt64
/-- The body, RSP at byte `o` of the frame: nothing but the output and the frame is written. -/
private abbrev bdy (m : MachineData) (o : Nat) (d : MachineData) :=
  Bd m F F slots (NativeRustcVm.InRange (out m) kappasBytes) o d

/-- The first `n` columns are in the frame. -/
private def Filled (m d : MachineData) (n : Nat) : Prop :=
  ∀ c < n, WordAt d.dmem (off (fb m) (16 + 8 * c)) (w m c)

private theorem tail_value (m : MachineData) {c : Nat} (hc : 71 ≤ c) :
    w m c = ((hs m).getD 5 0).toUInt64 :=
  congrArg Nat.toUInt64 (kapF_keccak _ _ _ hc)

private theorem ht_keep [Labels] {m d : MachineData} {o : Nat} (h : ColumnKappasPre m) (hb : bdy m o d)
    {t : Nat} (hT : t < 6) : wordOf d.dmem (off (ht m) (8 * t)) = wordOf m.dmem (off (ht m) (8 * t)) := by
  obtain ⟨hst, hro, _, hrh, hoh, hap, _, _⟩ := h
  rw [nTables_eq_six] at hrh hoh hap
  apply NativeRustcVm.wordOf_congr
  intro i hi
  have hR : NativeRustcVm.InRange (ht m) 48 (off (off (ht m) (8 * t)) i) := by
    rw [off_off]
    exact inRange_off_self (by omega) (by have := hrh.2; omega)
  exact hb.same _ fun hq ↦ hq.elim
    (fun hx ↦ not_inRange_of_apart hap hro.2 hrh.2 hx hR)
    (fun hx ↦ not_inRange_of_apart hoh hrh.2 (frame_noWrap hst le_rfl) hR
      (inRange_mono' hx (Nat.le_add_right F 8)))

variable [Host] {k : Nat} {m : MachineData}

private theorem height_load {d : MachineData} (h : ColumnKappasPre m) (hb : bdy m 8 d) {t : Nat}
    (hT : t < 6) : let E := frameEnv m d F [(ht m, 48)] (fun _ ↦ 0) 0
    E.load 1 (8 * t) 8 = ((hs m).getD t 0).toUInt64.toBitVec := by
  dsimp only
  rw [Arrays.load8_eq, show hs m = natsOf m (ht m) 6 by unfold hs; rw [nTables_eq_six], natsOf_getD m _ hT]
  change (wordOf d.dmem (off (ht m) (8 * t))).toBitVec = _
  rw [ht_keep h hb hT]
  exact congrArg UInt64.toBitVec (UInt64.toNat_inj.mp (by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt _)]))

private theorem fill_value {d : MachineData} (h : ColumnKappasPre m) (hb : bdy m 8 d)
    (hm : reg d .r12 = reg m .rsi) (hl : reg d .r15 = reg m .rdx) : ∀ s ≤ 8,
    UInt64.ofBitVec ((colSym s).eval (frameEnv m d F [(ht m, 48)] (fun _ ↦ 0) 0)) =
      (srcNat (reg m .rsi).toNat (reg m .rdx).toNat (hs m) s).toUInt64 := by
  intro s hS
  interval_cases s
  · simp only [colSym, srcNat, Sym.eval, Env.ofMachine_regs]
    rw [show d.regs.get64 .r12 = reg m .rsi from hm]
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofBitVec, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (BitVec.isLt _)])
  · simp only [colSym, srcNat, Sym.eval, Env.ofMachine_regs]
    rw [show d.regs.get64 .r15 = reg m .rdx from hl]
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofBitVec, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (BitVec.isLt _)])
  · simp only [colSym, srcNat, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [height_load h hb (t := 5) (by decide)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofBitVec, BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
      Nat.toUInt64, UInt64.toNat_ofNat']
    have hq : (hs m).getD 5 0 + 6 < 2 ^ 64 := h.2.2.2.2.2.2.1
    rw [Nat.mod_eq_of_lt (show 6 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (show (hs m).getD 5 0 < 2 ^ 64 by omega)]
    rw [UInt64.toNat_ofNat', Nat.add_comm]
  all_goals
    simp only [colSym, srcNat, Sym.eval]
    rw [height_load h hb (by decide), UInt64.ofBitVec_toBitVec]

omit [Host] in
private theorem filled_copy {d d' : MachineData} (h : Filled m d lit% columnCountW)
    (hc : NativeRustcX64.BytesAt d'.dmem (out m) (NativeRustcX64.bytesOf d.dmem (off (fb m) 16) lit% kappasBytes)) :
    WordsAt d'.dmem (out m) (natWords (columnKappas (reg m .rsi).toNat (reg m .rdx).toNat (hs m))) := by
  unfold natWords
  rw [NativeRustcVm.wordsAt_iff]
  intro c hc'
  have hsz := columnKappas_size' (reg m .rsi).toNat (reg m .rdx).toNat (hs m)
  have hc'': c < lit% columnCountW := by simpa [hsz] using hc'
  have hca : c < (columnKappas (reg m .rsi).toNat (reg m .rdx).toNat (hs m)).size := by omega
  have he := columnKappas_getD (reg m .rsi).toNat (reg m .rdx).toNat (hs m) hc''
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hca, Option.getD_some] at he
  rw [List.getElem_map, Array.getElem_toList, he]
  intro i hi
  have hi' : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
  have hc0 := hc (8 * c + i) (by simp [NativeRustcX64.bytesOf]; omega)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hc0
  have hw := h c hc'' i hi
  change d.dmem.get? (off (fb m) (16 + 8 * c) + BitVec.ofNat 64 i) = _ at hw
  rw [off_add] at hw
  rw [show off (fb m) 16 + BitVec.ofNat 64 (8 * c + i) = off (fb m) (16 + 8 * c + i) by
    simp only [off_add, Nat.add_assoc], hw, Option.getD_some] at hc0
  change d'.dmem.get? (out m + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i) = _
  rwa [NativeRustcVm.addr_add_add]

omit [Host] in
/-- **A block that writes RAX to the `n` columns from `a`** fills them. -/
private theorem filled_step [Labels] {m : MachineData} (hst : StackOk m F) {d d' : MachineData}
    {sy : SState} (hwf : (frameEnv m d F [] (fun _ ↦ 0) 0).WF)
    (hm : Match (frameEnv m d F [] (fun _ ↦ 0) 0) sy d') {a n : Nat} (ha : 71 ≤ a) (hn : a + n ≤ lit% columnCountW)
    (hax : reg d .rax = ((hs m).getD 5 0).toUInt64.toBitVec)
    (hmem : ∀ w ∈ sy.mem, w.r = 0 ∧ 16 + 8 * a ≤ w.off ∧ w.off + w.n ≤ 16 + 8 * (a + n))
    (hwrite : ∀ c < n, ∀ i < 8, findWrite 0 (16 + 8 * (a + c) + i) sy.mem = some (.reg .rax, i))
    (hf : Filled m d a) : Filled m d' (a + n) := by
  intro c hc
  by_cases hlt : c < a
  · refine NativeRustcVm.BytesAt.of_sameOutside (hf c hlt) (fun a ha ↦ hm.get?_mem0 hwf ha) ?_
    intro t ht
    have ht' : t < 8 := by simpa [NativeRustcVm.length_wordBytes] using ht
    rw [off_add]
    intro hw
    obtain ⟨w, hw, b, sz, hr, u, hul, huh, he⟩ := written_off hwf hw
    obtain ⟨hr0, hlo, hhi⟩ := hmem w hw
    rw [hr0] at hr
    change some (fb m, 2120) = some (b, sz) at hr
    cases hr
    have hN := frame_noWrap hst (F := F) le_rfl
    have hu := off_inj (N := 2120) hN (by omega) (by omega) he
    omega
  · obtain ⟨c', rfl⟩ : ∃ c', c = a + c' := ⟨c - a, by omega⟩
    have hwr := Arrays.wordAt_of_write hm (r := 0) (o := 16 + 8 * (a + c')) rfl
      (by change 16 + 8 * (a + c') + 8 ≤ 2120; omega) (hwrite c' (by omega))
    change WordAt d'.dmem (off (fb m) (16 + 8 * (a + c'))) (w m (a + c'))
    rw [tail_value _ (by omega)]
    rw [show (Sym.reg .rax).eval (frameEnv m d F [] (fun _ ↦ 0) 0) = reg d .rax from rfl, hax,
      UInt64.ofBitVec_toBitVec] at hwr
    exact hwr

private theorem loop (hp : Placed code k) (hst : StackOk m F) {st : MachineState} {j : Nat}
    (hj : j < 24) (hpc : st.pc = Host.addrOf (k + b2Offset)) (hb : bdy m 8 st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (78 + 8 * j))
    (hax : reg st.data .rax = ((hs m).getD 5 0).toUInt64.toBitVec)
    (hbx : reg st.data .rbx = out m) (hf : Filled m st.data (71 + 8 * j)) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b4Offset) ∧
      bdy m 8 s.data ∧ reg s.data .rbx = out m ∧ Filled m s.data lit% columnCountW) st := by
  let j' : Fin 24 := ⟨j, hj⟩
  have hwf : (frameEnv m st.data F [] (fun _ ↦ 0) 0).WF := fr_wf0 hb hst le_rfl
  have hm : Match (frameEnv m st.data F [] (fun _ ↦ 0) 0) (loopS j') st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, hcx, trivial⟩ trivial trivial trivial
  -- `b2`: three columns
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) (loop_exec j').1 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hwrite, hcx1, hkeep⟩ := loop_facts j'
  have hb1 := hb.of_block0 hst le_rfl hm1 hmid slots_le
  have hbx1 := (keeps_reg hm1 hkeep (r := .rbx) (by simp)).trans hbx
  have hax1 := (keeps_reg hm1 hkeep (r := .rax) (by simp)).trans hax
  have hf1 : Filled m st1.data (71 + 8 * j + 3) :=
    filled_step hst hwf hm1 (by omega) (by omega) hax hmem hwrite hf
  simp only [PcOk, SBool.eval] at hpc1
  by_cases hn : j + 1 = 24
  · simp only [show j'.val = j from rfl, decide_eq_true hn, ite_true,
      hp.label NativeRustcVmX64.Vm.ColumnKappas.label_3_at] at hpc1
    exact .done _ ⟨hpc1, hb1, hbx1, fun c hc ↦ hf1 c (by omega)⟩
  simp only [show j'.val = j from rfl, decide_eq_false hn, Bool.false_eq_true, ite_false,
    Nat.add_assoc, b2_next] at hpc1
  -- `b3`: the other five
  have hwf1 : (frameEnv m st1.data F [] (fun _ ↦ 0) 0).WF := fr_wf0 hb1 hst le_rfl
  have hm1' : Match (frameEnv m st1.data F [] (fun _ ↦ 0) 0) (loopS j') st1.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb1.fr.rsp_eval, hm1.regs .rcx _ hcx1, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) (loop_exec j').2 hwf1 nofun hpc1 hm1'
    fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hmem2, hwrite2, hcx2, hkeep2⟩ := tail_facts j' (by change j + 1 < 24; omega)
  simp only [PcOk, hp.label NativeRustcVmX64.Vm.ColumnKappas.label_1_at] at hpc2
  have hf2 : Filled m st2.data (71 + 8 * j + 3 + 5) :=
    filled_step hst hwf1 hm2 (by omega) (by omega) hax1 hmem2 hwrite2 hf1
  exact loop hp hst (j := j + 1) (by omega) hpc2 (hb1.of_block0 hst le_rfl hm2 hmid2 slots_le)
    (hm2.regs .rcx _ hcx2) ((keeps_reg hm2 hkeep2 (r := .rax) (by simp)).trans hax1)
    ((keeps_reg hm2 hkeep2 (r := .rbx) (by simp)).trans hbx1)
    (fun c hc ↦ hf2 c (by omega))
termination_by 24 - j

/-- **The prologue, `memset` and the first 71 columns** (`b0`, `b1`), to the loop's head. -/
private theorem start (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (h : ColumnKappasPre m) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b2Offset) ∧ bdy m 8 s.data ∧
        reg s.data .rcx = BitVec.ofNat 64 78 ∧ reg s.data .rax = ((hs m).getD 5 0).toUInt64.toBitVec ∧
        reg s.data .rbx = out m ∧ Filled m s.data 71)
      ⟨m, Labels.label NativeRustcVmX64.Vm.ColumnKappas.entryLabel⟩ := by
  have ⟨hst, _, _, hrh, hoh, _, _, hg⟩ := h
  rw [nTables_eq_six] at hrh hoh
  have hNW : NativeRustcVm.NoWrap (fb m) 2120 := frame_noWrap hst le_rfl
  have hSP := off_fb_toNat hst (F := F) le_rfl (j := 584) (by decide)
  let E0 := frameEnv m m F [(gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hmsM : "memset" ∈ (["memcpy", "memset"] : List Label) := by simp
  have hg0 := hg.1 "memset" hmsM
  have hwf0 : E0.WF := frame_wf ⟨frame_mapped hst le_rfl, hNW⟩
    (by intro a ha; rw [List.mem_singleton] at ha; subst ha; exact ⟨hg.mapped hmsM, hg0.2.1⟩)
    (List.pairwise_pair.mpr (Transcript.Apart.symm' hg0.2.2.1))
  have hm0 : Match E0 entryS m := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [Sym.eval, Env.base, E0, frameEnv] using hg.byte hmsM hi
  rw [show Labels.label NativeRustcVmX64.Vm.ColumnKappas.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label NativeRustcVmX64.Vm.ColumnKappas.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 (fun _ _ ↦ rfl) hm0
    fun st0 hm0' hpc0 ↦ ?_
  obtain ⟨hpro, hw0, hdi0, _, hdx0, hbx0, h140, h120, h150⟩ := after_eq run_b0 ▸ b0_facts
  have hb0 : bdy m 0 st0.data := Bd.entry_frame hst le_rfl hwf0 hm0' hpro slots_le slots_cs hw0
  have edi0 : reg st0.data .rdi = off (fb m) 584 :=
    (hm0'.regs .rdi _ hdi0).trans (eval_ptr0 584)
  have edx0 : (reg st0.data .rdx).toNat = 1496 := by
    show (st0.data.regs.get64 .rdx).toNat = _
    rw [hm0'.regs .rdx _ hdx0]; rfl
  have hz : MemsetPre st0.data := by
    dsimp only [MemsetPre]
    rw [edi0, edx0]
    exact ⟨hb0.stackOk hst le_rfl, mapped_off (Mapped.keeps (frame_mapped hst le_rfl) hb0.fr.kept)
      (by decide), hNW.sub (by decide), Or.inr (by
        rw [hb0.rsp0, stackBelow_toNat (n := F) hst.1, hSP]; omega)⟩
  refine call_then hpc0 hms hz fun st1 hpc1 hrsp1 ⟨_, _, hso1, hsv1⟩ ↦ ?_
  rw [edi0, edx0] at hso1
  have hmiss : ∀ j, 2080 ≤ j → j < 2120 →
      ¬ NativeRustcVm.InRange (off (fb m) 584) 1496 (off (fb m) j) := by
    intro j h1 h2 hR
    rw [inRange_off_iff (by omega) (by decide)] at hR
    omega
  have hb1 : bdy m 8 st1.data := hb0.call hsv1 hrsp1 hso1
    (fun _ hR ↦ .inr (inRange_of_off (frame_noWrap hst le_rfl |>.mono (by decide)) (by decide) hR))
    (fun p hp i hi ↦ hmiss _ (by have := slots_ge p hp; omega) (by
      have h := slots_le p hp
      change p.1 + 8 ≤ 2112 at h
      omega))
    (fun j hj ↦ hmiss _ (by change 2080 ≤ 2112 + j; omega) (by change 2112 + j < 2120; omega))
  have hbx1 := (hsv1.1 .rbx rfl).trans (hm0'.regs .rbx _ hbx0)
  have h141 := (hsv1.1 .r14 rfl).trans (hm0'.regs .r14 _ h140)
  have h121 := (hsv1.1 .r12 rfl).trans (hm0'.regs .r12 _ h120)
  have h151 := (hsv1.1 .r15 rfl).trans (hm0'.regs .r15 _ h150)
  have hpc1' : st1.pc = Host.addrOf (k + b1Offset) := hpc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b0_next]))
  let E1 := frameEnv m st1.data F [(ht m, 48)] (fun _ ↦ 0) 0
  have hwf1 : E1.WF := fr_wf1 hb1 hst le_rfl hrh.1 hrh.2 (Transcript.Apart.symm' hoh)
  have hm1 : Match E1 fillS st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hb1.fr.rsp_eval, known_ptr rfl h141, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) b1_exit hwf1 nofun hpc1' hm1
    fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hw2, hc2, hax2, hcx2, hk2⟩ := after_eq run_b1 ▸ b1_facts
  have hb2 := hb1.of_block_frame hst le_rfl hwf1 hm2 hmid2 slots_le hw2
  have hf2 : Filled m st2.data 71 := by
    intro c hc
    have hw := Arrays.wordAt_of_write hm2 (r := 0) rfl (by change 16 + 8 * c + 8 ≤ 2120; omega) (hc2 c hc)
    rw [fill_value h hb1 h121 h151 _ (srcOf_le _), ← kapF_eq] at hw
    exact hw
  simp only [PcOk] at hpc2
  rw [Nat.add_assoc, b1_next] at hpc2
  exact .done _ ⟨hpc2, hb2, hm2.regs .rcx _ hcx2,
    (hm2.regs .rax _ hax2).trans (height_load h hb1 (t := 5) (by decide)),
    (keeps_reg hm2 hk2 (by simp)).trans hbx1, hf2⟩

/-- **`memcpy` and the epilogue** (`b4`, `b5`): the filled array goes out. -/
private theorem finish (hp : Placed code k)
    (hmc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (h : ColumnKappasPre m) {st3 : MachineState} (hpc3 : st3.pc = Host.addrOf (k + b4Offset))
    (hb3 : bdy m 8 st3.data) (hbx3 : reg st3.data .rbx = out m) (hf3 : Filled m st3.data lit% columnCountW) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      ColumnKappasPost m s.data) st3 := by
  obtain ⟨hst, hro, hoo, -, -, -, -, hg⟩ := h
  have hNW : NativeRustcVm.NoWrap (fb m) 2120 := frame_noWrap hst le_rfl
  let E3 := frameEnv m st3.data F [(gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have hmcM : "memcpy" ∈ (["memcpy", "memset"] : List Label) := by simp
  have hg3 := hg.1 "memcpy" hmcM
  change GotAt m F _ _ at hg
  have hbytes := got_keep hg hst (writes := [(out m, kappasBytes)]) (by simp)
    (by intro a ha; rw [List.mem_singleton] at ha; subst a; exact hro.2)
    (hb3.same.mono (by intro a ha; simpa using ha))
  have hwf3 : E3.WF := fr_wf1 hb3 hst le_rfl (hg.mapped hmcM) hg3.2.1 (Transcript.Apart.symm' hg3.2.2.1)
  have hm3 : Match E3 copyS st3.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb3.fr.rsp_eval, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simp only [Nat.zero_add]
      change st3.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
      exact (hbytes "memcpy" hmcM i hi).trans (hg.byte hmcM hi)
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf3 (fun _ _ ↦ rfl) hpc3 hm3
    fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hw4, hdi4, hsi4, hdx4⟩ := after_eq run_b4 ▸ b4_facts
  have hb4 := hb3.of_block_frame hst le_rfl hwf3 hm4 hmid4 slots_le
    (fun a ha ↦ ⟨(hw4 a ha).1, (hw4 a ha).2.trans (by decide)⟩)
  have edi4 : reg st4.data .rdi = out m := (hm4.regs .rdi _ hdi4).trans hbx3
  have esi4 : reg st4.data .rsi = off (fb m) 16 := (hm4.regs .rsi _ hsi4).trans (eval_ptr0 16)
  have edx4 : (reg st4.data .rdx).toNat = lit% kappasBytes := by
    show (st4.data.regs.get64 .rdx).toNat = _
    rw [hm4.regs .rdx _ hdx4]; rfl
  have hf4 : Filled m st4.data lit% columnCountW := by
    intro c hc
    refine NativeRustcVm.BytesAt.of_sameOutside (hf3 c hc)
      (sameOutside_low hwf3 hm4 rfl (by decide) hw4) ?_
    intro i hi
    have hi' : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
    intro hR
    have hR' : NativeRustcVm.InRange (off (fb m) 0) 8 (off (fb m) (16 + 8 * c + i)) := by
      rwa [off_zero, ← off_add]
    rw [inRange_off_iff (by omega) (by decide)] at hR'
    omega
  have hpre4 : MemcpyPre st4.data := by
    dsimp only [MemcpyPre]
    rw [edi4, esi4, edx4]
    refine ⟨hb4.stackOk hst le_rfl, Mapped.keeps hro.1 hb4.fr.kept,
      mapped_off (Mapped.keeps (frame_mapped hst le_rfl) hb4.fr.kept) (by decide), hro.2,
      hNW.sub (by decide), ?_, ?_⟩
    · have hfb := stackBelow_toNat (n := F) hst.1
      have h8 := off_fb_toNat (F := F) hst le_rfl (j := 16) (by decide)
      exact Transcript.Apart.sub (show NativeRustcVm.Apart (out m) kappasBytes (fb m) 2120 from hoo)
        (by rw [h8, hfb]; omega) (by rw [h8, hfb]; omega)
    · rw [hb4.rsp0]
      exact Transcript.Apart.sub (b' := fb m) (N' := 8)
        (show NativeRustcVm.Apart (out m) kappasBytes (fb m) 2120 from hoo)
        (Nat.le_refl _) (by omega)
  refine call_then hpc4 hmc hpre4 fun st5 hpc5 hrsp5 ⟨_, hc5, hso5, hsv5⟩ ↦ ?_
  rw [edi4, esi4, edx4] at hc5
  rw [edi4, edx4] at hso5
  have hW := filled_copy hf4 hc5
  have hout : ∀ q, NativeRustcVm.InRange (out m) kappasBytes q →
      ¬ NativeRustcVm.InRange (fb m) 2120 q := fun q hq hq' ↦
    not_inRange_of_apart hoo hro.2 hNW hq hq'
  have hb5 : bdy m 8 st5.data := hb4.call hsv5 hrsp5 hso5 (fun q hq ↦ .inl hq)
    (fun p hp i hi hq ↦ hout _ hq (fb_in (F := F) hst le_rfl (by
      have h := slots_le p hp
      change p.1 + 8 ≤ 2112 at h
      change p.1 + i < 2120
      omega)))
    (fun j hj hq ↦ hout _ hq (fb_in (F := F) hst le_rfl (by change 2112 + j < 2120; omega)))
  have hpc5' : st5.pc = Host.addrOf (k + b5Offset) := hpc5.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b4_next]))
  exact hb5.done hst le_rfl (infix_of b5_in_code (by simp [b5]) hp) run_b5 hpc5'
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hb5.fr.rsp_eval, trivial⟩ trivial trivial trivial)
    (after_eq run_b5 ▸ b5_facts).1 (after_eq run_b5 ▸ b5_facts).2
    (fun st6 _ hpc6 hrsp6 hsv6 hm6 ↦ ⟨hpc6, hrsp6, hm6 ▸ hW, by
      unfold Changes
      rw [hm6]
      exact hb5.same, hsv6⟩)

/-- **`column_kappas` meets its contract.** -/
theorem columnKappas_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.ColumnKappas.entryLabel) ColumnKappasPre ColumnKappasPost := by
  intro m h
  refine Eventually.bind (start hp hms h) fun _ ⟨hpc, hb, hcx, hax, hbx, hf⟩ ↦ ?_
  refine Eventually.bind (loop hp h.1 (j := 0) (by decide) hpc hb hcx hax hbx hf) fun _ ⟨hpc, hb, hbx, hf⟩ ↦ ?_
  exact finish hp hmc h hpc hb hbx hf

end

end NativeRustcVmX64.Layout.ColumnKappas
