module

public import ProverAsm.Commit.X64.StandardTablesSetup12

/-!
# `standard`'s tables' loop

`b49` keeps the loop's frame words and lanes and goes to row `0`'s head (`RH 0`). A row (`row_ok`) runs its head,
the set-up and span sums of each part with entries, and the `memset` of the parts without, to its buffer full
(`D2`); `b55` copies the buffer to row `i` of the tables with `memcpy`, and `b56` steps the row's pointers and goes
to row `i + 1`'s head, or after the last row to the return's block (`AtB127`). `tables_loop`: `TablesLoop`.

- `TabSt.frame`: the tables' state across a block that writes frame words below the buffer;
- `b49_ok`, `b55_ok`, `row_ok`, `tables_loop`.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

public section

theorem rowP_zero (P : BitVec 64) (dim : Nat) : rowP P dim 0 = P := by
  rw [rowP, show aOf dim 0 = 0 from rfl, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem rowP_succ (P : BitVec 64) (dim i : Nat) :
    rowP P dim (i + 1) = rowP P dim i + BitVec.ofNat 64 (8 * (dim - i)) := by
  rw [rowP, rowP, aOf_succ, BitVec.add_assoc, add_ofNat, Nat.mul_add]

/-- The row's place in the tables, as `b55` computes it. -/
theorem tabOff_eval : ∀ i < 64, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 11) =
    BitVec.ofNat 64 (6144 * i) := by decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}
  {B P T : BitVec 64}

/-- **`TabSt` across a block that writes frame words below the buffer**, none of the dimension's; the memory the
same outside the frame's first `448` bytes. -/
theorem TabSt.frame (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (h : TabSt rt S σ0 dim m0 σ B P T d)
    {env : Env} {S' : SState} (hm : Match env S' d') (hwf : env.WFRo) (hmem : env.mem0 = d.dmem)
    (hb : env.regions[0]? = some (frameLo m0, 6648)) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hw : S'.mem.all (fun w => w.r == 0 && decide (w.off + w.n ≤ 448) &&
      (decide (w.off + w.n ≤ 8) || decide (16 ≤ w.off))) = true) :
    TabSt rt S σ0 dim m0 σ B P T d' ∧ SameOutside d.dmem d'.dmem (InRange (frameLo m0) 448) := by
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hs : SameOutside d.dmem d'.dmem (InRange (frameLo m0) 448) := hmem ▸ same_of_writes hm hwf hb (by omega) (by
    refine List.all_eq_true.mpr fun w hw' => ?_
    have := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega)
  have hk : Kept d.dmem d'.dmem := hmem ▸ hm.kept_ro hwf
  have hdim : W d'.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim) :=
    W_frame_block hm hwf hb hnw (o := 0) (by omega) (fun w hw' => by
      have := List.all_eq_true.mp hw w hw'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega) (by rw [hmem]; simpa using h.hdim)
  exact ⟨{ rsp := hrsp
           traj := traj_write h.traj c.entry hs hk fun p hp => .inl (low_scratch c hp)
           hdim := by simpa using hdim
           pushed := Pushed.keep h.pushed fun o h1 h2 x hx => W_keep hx hs (low_out c (by omega) h2)
           df := hdf.trans h.df
           blkB := h.blkB
           blkP := h.blkP
           blkT := h.blkT
           live := h.live }, hs⟩

/-- The vector's words and the tables' kept where only the frame's first 448 bytes change. -/
theorem TabSt.keep_low (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (h : TabSt rt S σ0 dim m0 σ B P T d)
    (hs : SameOutside d.dmem d'.dmem (InRange (frameLo m0) 448)) {n : Nat} (hsc : Scaled d.dmem P dim dim 0)
    (htab : TablesIn d.dmem T dim n) (hn : n ≤ dim) : Scaled d'.dmem P dim dim 0 ∧ TablesIn d'.dmem T dim n := by
  have hl := c.dim_le
  refine ⟨hsc.keep (by omega) fun n' hn' x hx => W_keep hx hs (h.blkP.not_low c (by omega)),
    fun j hj x hx => W_keep (htab j hj x hx) hs (h.blkT.not_low c (by
      have := tab_window (dim := dim) (i := j) (by omega)
      omega))⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64}

/-- **`b49`**: the loop's frame words and the lanes `63`, `4`, then row `0`'s head. -/
theorem b49_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB49 k rt S σ0 dim m0 σ B P T st) : Eventually (step1 Host.exe) (RH k rt S σ0 dim m0 σ B P T 0) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hwf : (roEnv st.data [(frameLo m0, 6648)] setupTables).WFRo :=
    roEnv_wf c h.traj (fun t ht => by
      simp only [setupTables, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [standardTables, ProverAsm.Statement.Commit.X64.standardPools])
      (fun e he => by rw [List.mem_singleton.mp he]; exact c.frame_wrOk h.traj) (List.pairwise_singleton _ _)
  have hm0 : Match (roEnv st.data [(frameLo m0, 6648)] setupTables)
      (initRo [1, 2, 3, 4, 5] [6648, 8, 8, 8, 8, 8] [(.rsp, .ptr 0 8)]
        [(".LCPI615_18", 1), (".LCPI615_14", 2), (".LCPI615_16", 3), (".LCPI615_17", 4), (".LCPI615_19", 5)])
      st.data :=
    match_ofMachine_ro (m := st.data) (regions := [(frameLo m0, 6648)] ++ tableRegions setupTables)
      (vars := fun _ => 0) (ret := 0) (ro := [1, 2, 3, 4, 5]) (sregions := [6648, 8, 8, 8, 8, 8])
      (known := [(.rsp, .ptr 0 8)])
      (labels := [(".LCPI615_18", 1), (".LCPI615_14", 2), (".LCPI615_16", 3), (".LCPI615_17", 4), (".LCPI615_19", 5)])
      (bounds := []) (aliases := []) (regionsOk_tables (ws := [6648]) rfl (by decide +kernel))
      ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
  have hm : Match (roEnv st.data [(frameLo m0, 6648)] setupTables) setupS st.data :=
    match_kw (r := 5) (ws := [16]) (match_kw (r := 4) (ws := [12]) (match_kw (r := 3) (ws := [8])
      (match_kw (r := 2) (ws := [4]) (match_kw (r := 1) (ws := [63]) hm0
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 17) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 14) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 15) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 16) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 18) (by decide))).1 (by decide +kernel)
  refine exec_at_ro (b49_in_code.trans hp.1 (by simp [b49])) u49.run hwf (fun _ h => by rw [u49_exit] at h; cases h)
    h.pc hm fun s hm' hpc => ?_
  obtain ⟨hcx, hdx, hsi, hdi, hsp, h9, hk⟩ := u49_regs
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hT, hs⟩ := h.toTabSt.frame c hm' hwf rfl rfl hrsp hm'.df (by rw [u49_mem]; decide)
  obtain ⟨hsc, -⟩ := h.toTabSt.keep_low c hs h.sc (n := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) (by omega)
  have kk : ∀ {o x}, W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      (decide (o + 8 ≤ 6640) && u49.out.mem.all (fun w => w.r == 0 &&
        (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true →
      W s.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun hx hos => W_keep_block hm' hwf rfl hnw hx hos
  have kw : ∀ {o v x}, o + 8 ≤ 440 → (∀ j < 8, findWrite 0 (8 + o + j) u49.out.mem = some (v, j)) →
      v.eval (roEnv st.data [(frameLo m0, 6648)] setupTables) = x → W s.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun ho hw hv => W_write0 hm' rfl (by omega) hw hv
  have hreg : ∀ r ∈ [Reg64.r15], reg s.data r = reg st.data r := regs_sub fun r hr => hm'.regs r _ (hk r hr)
  have hP8 : (Sym.bin .add .W64 (.reg .r15) (.lit 8)).eval (roEnv st.data [(frameLo m0, 6648)] setupTables) =
      rowP P dim 0 + BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 8) = _; rw [ap_add, h.r15, rowP_zero]
  have hP104 : (Sym.bin .add .W64 (.reg .r15) (.lit 104)).eval (roEnv st.data [(frameLo m0, 6648)] setupTables) =
      rowP P dim 0 + BitVec.ofNat 64 104 := by
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 104) = _; rw [ap_add, h.r15, rowP_zero]
  have hdm1 : (Sym.bin .add .W64 (.reg .r12) (.lit 18446744073709551615)).eval
      (roEnv st.data [(frameLo m0, 6648)] setupTables) = BitVec.ofNat 64 (dim - 1) := by
    show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 18446744073709551615) = _
    rw [ap_add, h.r12, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega)]
  rw [u49_exit] at hpc
  exact .done _ { hT with
    pc := hpc.trans (hp.label label_48_at)
    sl := fun p hp' => by
      simp only [trOffs, trVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> dsimp only
      · exact kk h.sl.head (by rw [u49_mem]; decide)
      · exact kk h.s88 (by rw [u49_mem]; decide)
      · exact kw (v := .reg .r15) (by omega) (by rw [u49_mem]; decide) h.r15
      · exact kk h.s128 (by rw [u49_mem]; decide)
      · exact kk h.sl.tail.tail.tail.head (by rw [u49_mem]; decide)
      · exact kw (v := .reg .rbx) (by omega) (by rw [u49_mem]; decide) h.rbx
      · exact kw (by omega) (by rw [u49_mem]; decide) hdm1
      · exact kw (by omega) (by rw [u49_mem]; decide) hP8
      · exact kw (by omega) (by rw [u49_mem]; decide) hP104
      all_goals exact kw (v := .lit _) (by omega) (by rw [u49_mem]; decide) rfl
    sc := hsc
    tab := fun j hj => absurd hj (Nat.not_lt_zero _)
    lt := by omega
    rcx := hm'.regs .rcx _ hcx
    rsi := (hm'.regs .rsi _ hsi).trans (by rw [hdm1]; rfl)
    rdx := (hm'.regs .rdx _ hdx).trans (by
      show BinOp.apply .mul .W64 (reg st.data .r12) (BitVec.ofNat 64 8) = _
      rw [ap_mul, h.r12, mul8_ofNat]; rfl)
    rdi := (hm'.regs .rdi _ hdi).trans (h.rbx.trans (by rw [show aOf dim 0 = 0 from rfl, Nat.sub_zero]))
    r9 := (hm'.regs .r9 _ h9).trans h.r12
    r15 := (hreg .r15 (by simp)).trans (h.r15.trans (rowP_zero P dim).symm) }

/-- **`b55`, `b56`**: the copy of row `i`'s buffer to the tables, then row `i + 1`'s head, or after the last row
the return's block. -/
theorem b55_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hmc : MemcpySpec Sc) {i : Nat} {st : MachineState} (h : D2 k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (fun s => RH k rt S σ0 dim m0 σ B P T (i + 1) s ∨
      AtB127 k rt S σ0 dim m0 σ B P T s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hn := nOf_ge dim (by omega) hl.1
  have hrb := row_bound (j := tL dim i) hlt (by omega) (Nat.le_refl _)
  have ha1 := aOf_succ dim i
  unfold tL at hrb
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  -- `b55`
  set ret := (Host.addrOf (k + b55Offset + b55.length)).toBitVec
  set E := gotEnv m0 st.data "memcpy" ret
  obtain ⟨hwf, hm0⟩ := gotEnv_ok c h.traj h.rsp (l := "memcpy") (by simp [runtimeSyms]) ret
  refine exec_at_ro (b55_in_code.trans hp.1 (by simp [b55])) u55.run hwf (fun _ _ => rfl) h.pc hm0
    fun s1 hm1 hpc1 => ?_
  obtain ⟨hbx1, hdx1, hdi1, hsp1, h151, hk1⟩ := u55_regs
  have hrsp1 : rspOf s1.data = frameLo m0 := (hm1.regs .rsp _ hsp1).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hs8 : SameOutside st.data.dmem s1.data.dmem (InRange (frameLo m0) 8) :=
    same_of_writes hm1 hwf (L := 8) rfl (by omega) (by rw [u55_mem]; decide)
  have hs1 : SameOutside st.data.dmem s1.data.dmem (InRange (frameLo m0) 448) := fun p hp => hs8 p fun h' => hp (by
    unfold InRange at h' ⊢; omega)
  have hk := hm1.kept_ro hwf
  have kw : ∀ {o x}, o + 8 ≤ 6640 → W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      W s1.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun ho hx => W_keep hx hs8 (ret_out c ho)
  have hsl1 : Slots s1.data.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i) := fun p hp => by
    have ho := (List.of_mem_zip hp).1
    simp only [trOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
    exact kw (by omega) (h.sl p hp)
  have h264 : E.load 0 264 8 = BitVec.ofNat 64 i := load_frame (o := 256) rfl h.rs.tail.tail.tail.tail.head
  have hdi : reg s1.data .rdi = T + BitVec.ofNat 64 (6144 * i) := (hm1.regs .rdi _ hdi1).trans (by
    show BinOp.apply .add .W64 (E.load 0 96 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 264 8)
      (BinOp.apply .mul .W64 (E.load 0 264 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 11)) = _
    rw [load_frame (o := 88) rfl (h.sl.get (x := T) (by simp [trOffs, trVals])), h264, tabOff_eval i (by omega),
      ap_add])
  have hsi : reg s1.data .rsi = fbase m0 + BitVec.ofNat 64 440 := (hm1.regs .rsi _ (hk1 .rsi (by simp))).trans h.rsi
  have hdx : (reg s1.data .rdx).toNat = 6144 := by
    rw [show reg s1.data .rdx = BitVec.ofNat 64 6144 from hm1.regs .rdx _ hdx1]; rfl
  have hdf1 : s1.data.df = false := hm1.df.trans h.df
  have hdim1 : W s1.data.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim) :=
    kw (by omega) (by simpa using h.hdim)
  have hbuf1 : Buf s1.data.dmem m0 dim i 768 := h.buf.keep hs8 fun v hv => ret_out c (by omega)
  rw [u55_exit] at hpc1
  refine call_then hpc1 hmc (h.memcpy_pre c hSc hs1 hk hrsp1 hdi hsi hdx hdf1)
    fun s2 hpc2 hrsp2 ⟨hq, hdf2⟩ => ?_
  have hrsp2' : rspOf s2.data = fbase m0 := by rw [hrsp2, hrsp1, fbase_eq]
  obtain ⟨hT2, htab2, kf, hsv⟩ := h.memcpy_post c hSc hs1 hk hdim1 hsl1 hbuf1 hrsp1 hdi hsi hdx hq hrsp2' hdf2
  have kf2 : ∀ {o x}, o + 8 ≤ 6640 → W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun ho hx => kf _ ho _ (kw ho hx)
  have hbx2 : reg s2.data .rbx = BitVec.ofNat 64 (i + 1) := (hsv .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans (by
    show BinOp.apply .add .W64 (E.load 0 264 8) (BitVec.ofNat 64 1) = _
    rw [h264, ap_add, add_ofNat]))
  have h122 : reg s2.data .r12 = BitVec.ofNat 64 (8 * (dim - i)) :=
    (hsv .r12 rfl).trans ((hm1.regs .r12 _ (hk1 .r12 (by simp))).trans h.r12)
  have h152 : reg s2.data .r15 = rowP P dim (i + 1) := (hsv .r15 rfl).trans ((hm1.regs .r15 _ h151).trans (by
    show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .r15) = _
    rw [ap_add, h.r12, h.r15, rowP_succ, BitVec.add_comm]))
  -- `b56`
  set env := frameEnv m0 s2.data
  have hwf3 := frame_wf c hT2.traj
  refine exec_at (b56_in_code.trans hp.1 (by simp [b56])) u56.run hwf3 (fun _ h => by rw [u56_exit] at h; cases h)
    (by rw [hpc2, Nat.add_assoc, b55_next]) (frame_match hT2.rsp) fun s3 hm3 hpc3 => ?_
  have hm3' : Match env u56.out s3.data := hm3
  obtain ⟨hbx3, hcx3, hdx3, hsi3, hdi3, hsp3, h93, hk3⟩ := u56_regs
  have hrsp3 : rspOf s3.data = fbase m0 := (hm3.regs .rsp _ hsp3).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hT3, hs3⟩ := hT2.toTabSt.frame c hm3' hwf3.toWFRo rfl rfl hrsp3 hm3.df (by rw [u56_mem]; decide)
  obtain ⟨hsc3, htab3⟩ := hT2.toTabSt.keep_low c hs3 hT2.sc htab2 (by omega)
  have kk : ∀ {o x}, W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      (decide (o + 8 ≤ 6640) && u56.out.mem.all (fun w => w.r == 0 &&
        (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true →
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun hx hos => by
    have ho : _ + 8 ≤ 6640 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hos).1
    exact W_keep_block hm3' hwf3.toWFRo rfl hnw (kf2 ho hx) hos
  have hl224 : env.load 0 224 8 = BitVec.ofNat 64 (nOf dim) :=
    load_frame (o := 216) rfl (kf2 (by omega) (h.sl.get (x := BitVec.ofNat 64 (nOf dim)) (by simp [trOffs, trVals])))
  have hl8 : env.load 0 8 8 = BitVec.ofNat 64 dim := load_frame (o := 0) rfl (kf2 (by omega) (by simpa using h.hdim))
  have hl152 : env.load 0 152 8 = rowP P dim i + BitVec.ofNat 64 8 :=
    load_frame (o := 144) rfl (kf2 (by omega) (h.sl.get (x := rowP P dim i + BitVec.ofNat 64 8)
      (by simp [trOffs, trVals])))
  have hl160 : env.load 0 160 8 = rowP P dim i + BitVec.ofNat 64 104 :=
    load_frame (o := 152) rfl (kf2 (by omega) (h.sl.get (x := rowP P dim i + BitVec.ofNat 64 104)
      (by simp [trOffs, trVals])))
  have h93' : reg s3.data .r9 = BitVec.ofNat 64 dim := (hm3.regs .r9 _ h93).trans hl8
  rw [u56_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [show (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 8 8)).eval env = decide (i + 1 = dim) by
    show CmpOp.apply .eq .W64 (reg s2.data .rbx) (env.load 0 8 8) = _
    rw [hbx2, hl8, eq_ofNat (by omega) (by omega)]] at hpc3
  by_cases hfin : i + 1 = dim
  · rw [decide_eq_true hfin] at hpc3
    simp only [↓reduceIte] at hpc3
    exact .done _ (.inr { hT3 with
      pc := hpc3.trans (hp.label label_100_at)
      slotB := kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      s88 := kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      s120 := kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      s128 := kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      s200 := kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      sc := hsc3
      tab := fun j hj => htab3 j (by omega)
      rbx := (hm3.regs .rbx _ hbx3).trans hl224
      r9 := h93' })
  rw [decide_eq_false hfin] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have hw : ∀ {o : Nat} {x : BitVec 64} (off : Nat), off = 8 + o → o + 8 ≤ 440 →
      (Sym.bin .add .W64 (.reg .r12) (.load 0 off 8)).eval env = BitVec.ofNat 64 (8 * (dim - i)) + x →
      (∀ j < 8, findWrite 0 (8 + o + j) u56.out.mem = some (.bin .add .W64 (.reg .r12) (.load 0 off 8), j)) →
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * (dim - i)) + x) :=
    fun _ _ ho hv hf => W_write0 hm3' rfl (by omega) hf hv
  have hshift : ∀ n, BitVec.ofNat 64 (8 * (dim - i)) + (rowP P dim i + BitVec.ofNat 64 n) =
      rowP P dim (i + 1) + BitVec.ofNat 64 n := fun n => by
    rw [rowP_succ, ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * (dim - i))) (rowP P dim i)]
  exact .done _ (.inl { hT3 with
    pc := by rw [hpc3, Nat.add_assoc, b56_next]
    sl := fun p hp' => by
      simp only [trOffs, trVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> dsimp only
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
      · rw [← hshift]
        exact hw 152 rfl (by omega) (by
          show BinOp.apply .add .W64 (reg s2.data .r12) (env.load 0 152 8) = _; rw [h122, hl152, ap_add])
          (by rw [u56_mem]; decide)
      · rw [← hshift]
        exact hw 160 rfl (by omega) (by
          show BinOp.apply .add .W64 (reg s2.data .r12) (env.load 0 160 8) = _; rw [h122, hl160, ap_add])
          (by rw [u56_mem]; decide)
      all_goals exact kk (h.sl.get (by simp [trOffs, trVals])) (by rw [u56_mem]; decide)
    sc := hsc3
    tab := htab3
    lt := by omega
    rcx := (hm3.regs .rcx _ hcx3).trans hbx2
    rsi := (hm3.regs .rsi _ hsi3).trans (by
      show BinOp.apply .sub .W64 (env.load 0 256 8) (BitVec.ofNat 64 1) = _
      rw [load_frame (o := 248) rfl (kf2 (by omega) h.rs.tail.tail.tail.head), ap_sub,
        sub_ofNat (by unfold tL; omega) (by unfold tL; omega)]
      exact congrArg _ (by unfold tL; omega))
    rdx := (hm3.regs .rdx _ hdx3).trans (by
      show BinOp.apply .add .W64 (reg s2.data .r12) (BitVec.ofNat 64 18446744073709551608) = _
      rw [h122, ap_add, add_neg_ofNat (c := 8) (by norm_num) (by omega) (by omega)]
      exact congrArg _ (by omega))
    rdi := (hm3.regs .rdi _ hdi3).trans (load_frame (o := 240) rfl (kf2 (by omega) h.rs.tail.tail.head))
    r9 := h93'
    r15 := (hm3.regs .r15 _ (hk3 .r15 (by simp))).trans h152 })

/-- **Row `i`**, from its head: its head, the set-up and span sums of each part with entries, the `memset` of the
parts without, the copy, then row `i + 1`'s head or the return's block. -/
theorem row_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec Sc) (hmc : MemcpySpec Sc) {i : Nat} {st : MachineState}
    (h : RH k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (fun s => RH k rt S σ0 dim m0 σ B P T (i + 1) s ∨
      AtB127 k rt S σ0 dim m0 σ B P T s) st := by
  have toD2 : Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st := by
    refine (rowHead_ok hp c hSc hms h).bind fun s hs => hs.elim (.done _) fun h60 => ?_
    refine (b60_ok hp c h60).bind fun s h0 => (part0_loop hp c h0).bind fun s hD0 =>
      (b82_ok hp c hSc hms hD0).bind fun s hs => hs.elim (.done _) fun h1 => ?_
    exact (part1_loop hp c h1).bind fun s hD1 => (b105_ok hp c hSc hms hD1).bind fun s hs =>
      hs.elim (.done _) fun h2 => part2_loop hp c h2
  exact toD2.bind fun s hD2 => b55_ok hp c hSc hmc hD2

end

end

end ProverAsm.Commit.X64.Standard
