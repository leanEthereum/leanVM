module

public import ProverAsm.Commit.X64.StandardRows

/-!
# `standard`'s rows' loop

- `ld_ok`: from the inner loop's head (`RowIn`), the bounds checks and the loads (`b33` to `b35`), to the product
  (`AtMul`);
- `mul_ok`: the product written (`b32`), then the next entry or the row's end (`RowEnd`);
- `end_ok`: the next row's head (`RowHead`) or, after the last row, the scaling (`AtB41`, through `b40`);
- `head_ok`: a row's head (`b30`) to its first entry;
- `rows_ok`: from `memcpy`'s return (`AtB26`) to the scaling.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverAsm.FieldE

@[expose] public section

section
variable [Kraken.Labels]

/-- The environment of `b33` to `b35`: the frame, entry `j + 1` of row `i` and the row's first. -/
def ldEnv (m0 d : MachineData) (P : BitVec 64) (dim i j : Nat) : Env :=
  Env.ofMachine d [(frameLo m0, 6648), (P + BitVec.ofNat 64 (8 * (aOf dim i + (j + 1))), 8),
    (P + BitVec.ofNat 64 (8 * (aOf dim i + 0)), 8)]

/-- The table `b32` reads, `.LCPI615_15`. -/
def lutTables : List (Label × List UInt8) := (standardTables.drop 19).take 1

/-- The environment of `b32`: the frame, the word written, the lookup. -/
def mulEnv (m0 d : MachineData) (P : BitVec 64) (dim i j : Nat) : Env :=
  roEnv d [(frameLo m0, 6648), (P + BitVec.ofNat 64 (8 * (aOf dim (i + 1) + j)), 8)] lutTables

end

end

public section

theorem ap_add (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]
theorem ap_sub (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply]
theorem ap_mul (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply]
theorem ap_xor (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by simp [BinOp.apply]

theorem lut_mem : (".LCPI615_15", nibbleReduceBytes) ∈ standardTables := by decide

theorem lut_align : tableAlign ".LCPI615_15" = 16 := by decide

/-- A frame word's bytes, from the frame's region. -/
theorem frame_bytes {m0 : MachineData} {d : DataMem} {o : Nat} {x : BitVec 64}
    (h : W d (fbase m0 + BitVec.ofNat 64 o) x) :
    ∀ i < 8, d.get? (frameLo m0 + BitVec.ofNat 64 (8 + o + i)) = some (byteOf x i) := fun i hi => by
  rw [← addr_add, frame_addr]; exact h i hi

/-- A frame word in an environment whose region 0 is the frame. -/
theorem load_frame [Kraken.Labels] {env : Env} {m0 : MachineData} (hb : env.base 0 = frameLo m0) {o : Nat}
    {x : BitVec 64} (h : W env.mem0 (fbase m0 + BitVec.ofNat 64 o) x) : env.load 0 (8 + o) 8 = x :=
  NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by rw [hb]; exact frame_bytes h i hi

/-- A word in region `r`. -/
theorem load_word [Kraken.Labels] {env : Env} {r : Nat} {a x : BitVec 64} (hb : env.base r = a)
    (h : W env.mem0 a x) : env.load r 0 8 = x :=
  NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by rw [hb, Nat.zero_add]; exact h i hi

/-- **A region's base aligned to 16**, as the executor's bound `alignFact r 16`. -/
theorem align16_bound [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A frame word a frame block wrote**: its value `x`. -/
theorem W_frame_write [Kraken.Labels] {m0 d d' : MachineData} {ret : BitVec 64} {S' : SState}
    (hm : Match (frameEnv m0 d ret) S' d') {o : Nat} (ho : o + 8 ≤ 6640) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (8 + o + i) S'.mem = some (v, i)) {x : BitVec 64}
    (hv : v.eval (frameEnv m0 d ret) = x) : W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x := by
  have := W_of_findWrite hm (r := 0) (n := 6648) (b := frameLo m0) rfl (off := 8 + o) (by omega) hw
  rw [hv, frame_addr] at this
  exact this

theorem RowsSt.same [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
    {σ : RtState} {B P : BitVec 64} {d d' : MachineData} (h : RowsSt rt S σ0 dim m0 σ B P d)
    (hd : d'.dmem = d.dmem) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) : RowsSt rt S σ0 dim m0 σ B P d' where
  rsp := hrsp
  traj := hd ▸ h.traj
  hdim := hd ▸ h.hdim
  pushed := hd ▸ h.pushed
  df := hdf.trans h.df
  blkB := h.blkB
  blkP := h.blkP
  live := h.live

/-- **`RowsSt` across a frame block** whose writes are frame words between the dimension's and the pushed
registers; the vector's words below `aOf dim i + j` are kept. -/
theorem RowsSt.frame_step [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
    {σ : RtState} {B P : BitVec 64} (c : Env0 rt S σ0 dim m0) {d d' : MachineData}
    (h : RowsSt rt S σ0 dim m0 σ B P d) {ret : BitVec 64} {S' : SState} (hm : Match (frameEnv m0 d ret) S' d')
    (hrsp : rspOf d' = fbase m0)
    (hw : S'.mem.all (fun w => w.r == 0 && 16 ≤ w.off && w.off + w.n ≤ 6592) = true) {i j : Nat}
    (hij : aOf dim i + j ≤ nOf dim) (hr : Rows d.dmem P dim i j) :
    RowsSt rt S σ0 dim m0 σ B P d' ∧ Rows d'.dmem P dim i j := by
  have hwf := frame_wf c h.traj ret
  have hs := same_of_writes hm hwf.toWFRo (L := 6648) rfl (c.frame_ok h.traj).2 (by
    refine List.all_eq_true.mpr fun w hw' => ?_
    have := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega)
  exact ⟨{ core_step c h.toCore hm hrsp hw with blkB := h.blkB, blkP := h.blkP, live := h.live },
    hr.keep fun n hn x hx => h.blkP.keep_frame c hs (by omega) hx⟩

/-- `frameLo + o` is a multiple of 16 when `o` is `8` modulo `16`, as the executor's bound. -/
theorem frame_alignAt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
    (c : Env0 rt S σ0 dim m0) {env : Env} (hb : env.base 0 = frameLo m0) {o : Nat} (ho : o % 16 = 8)
    (ho' : o < 6648) : ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  have hlo := c.frameLo_toNat
  have hr := c.rsp
  have hS := c.hS
  have ha := c.align
  show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [BitVec.ofInt_natCast, hb]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Sym.toNat_add_ofNat _ _ (by omega), hlo]
  omega

end

/-! ## A row's entry -/

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P : BitVec 64}

/-- The row's words: entry `j + 1` of row `i` and the row's first are words of the vector, apart from each other. -/
theorem RowAt.bounds {i j : Nat} {d : MachineData} (h : RowAt rt S σ0 dim m0 σ B P i j d) (c : Env0 rt S σ0 dim m0) :
    aOf dim i + (j + 1) < aOf dim (i + 1) ∧ aOf dim (i + 1) + j < nOf dim ∧ aOf dim (i + 1) ≤ nOf dim ∧
      nOf dim < 2 ^ 11 := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have := h.jlt
  have := h.lt
  have h1 := aOf_succ dim i
  have h2 : aOf dim (i + 2) = aOf dim (i + 1) + (dim - (i + 1)) := aOf_succ dim (i + 1)
  have h3 := aOf_mono dim (show i + 2 ≤ dim from h.lt)
  rw [aOf_self dim (by omega)] at h3
  omega

/-- **`RowAt` across a block that writes no memory** and keeps the row's registers. -/
theorem RowAt.same {i j : Nat} {d d' : MachineData} (h : RowAt rt S σ0 dim m0 σ B P i j d)
    (hd : d'.dmem = d.dmem) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hr : ∀ r ∈ [Reg64.rax, .rcx, .rsi, .rdi, .rbp, .r13, .r14, .r15], reg d' r = reg d r) :
    RowAt rt S σ0 dim m0 σ B P i j d' where
  rsp := hrsp
  traj := hd ▸ h.traj
  hdim := hd ▸ h.hdim
  pushed := hd ▸ h.pushed
  df := hdf.trans h.df
  blkB := h.blkB
  blkP := h.blkP
  live := h.live
  com := hd ▸ h.com
  row := hd ▸ h.row
  s456 := hd ▸ h.s456
  rows := hd ▸ h.rows
  lt := h.lt
  jlt := h.jlt
  rax := (hr .rax (by simp)).trans h.rax
  rcx := (hr .rcx (by simp)).trans h.rcx
  rsi := (hr .rsi (by simp)).trans h.rsi
  rdi := (hr .rdi (by simp)).trans h.rdi
  rbp := (hr .rbp (by simp)).trans h.rbp
  r13 := (hr .r13 (by simp)).trans h.r13
  r14 := (hr .r14 (by simp)).trans h.r14
  r15 := (hr .r15 (by simp)).trans h.r15

/-- **The bounds checks and the loads** (`b33` to `b35`), to the product. -/
theorem ld_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i j : Nat} {st : MachineState}
    (h : RowIn k rt S σ0 dim m0 σ B P i j st) :
    Eventually (step1 Host.exe) (AtMul k rt S σ0 dim m0 σ B P i j) st := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := h.bounds c
  have hl := c.dim_le
  have hlt := h.lt
  have hjlt := h.jlt
  have hP := h.blkP
  have hmP := hP.mapped h.traj
  have hw1 := hP.wrOk hmP (o := 8 * (aOf dim i + (j + 1))) (n := 8) (by omega) (Nat.succ_pos _)
  have hw2 := hP.wrOk hmP (o := 8 * (aOf dim i + 0)) (n := 8) (by omega) (Nat.succ_pos _)
  have hfr := c.frame_ok h.traj
  have hwf : (ldEnv m0 st.data P dim i j).WF := Env.wf_of ⟨hfr, ⟨hw1.1, hw1.2.1⟩, ⟨hw2.1, hw2.2.1⟩, trivial⟩ (by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hP.apart_frame c (by omega) (Nat.succ_pos _)
      · exact hP.apart_frame c (by omega) (Nat.succ_pos _)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hP.apart_words (by omega) (by omega) (Nat.succ_pos _) (Nat.succ_pos _) (.inr (by omega)))
  have hm : Match (ldEnv m0 st.data P dim i j) ldS st.data :=
    match_ofMachine (sregions := [6648, 8, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(xv, 1, 0), (xf, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .r15)) (BitVec.ofNat 64 8) =
          P + BitVec.ofNat 64 (8 * (aOf dim i + (j + 1))) + BitVec.ofInt 64 0
        rw [ap_add, ap_add, h.rcx, h.r15, addr_add, show 8 * (aOf dim i + j) + 8 = 8 * (aOf dim i + (j + 1)) by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
       by
        show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 8)) =
          P + BitVec.ofNat 64 (8 * (aOf dim i + 0)) + BitVec.ofInt 64 0
        rw [ap_add, ap_mul, h.rcx, h.rax, mul8_ofNat, Nat.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero], trivial⟩
  have hN : (ldEnv m0 st.data P dim i j).load 0 448 8 = BitVec.ofNat 64 (nOf dim) :=
    load_frame (o := 440) rfl (h.com.get (by simp [comOffs, comVals]))
  -- `b33`: `R14 < R13`, `b34`: `RAX < R13`, `b35`: the loads, and the vector's length is below its capacity.
  refine exec_at (b33_in_code.trans hp.1 (by simp [b33])) l33.run hwf (fun _ h => by rw [l33_exit] at h; cases h)
    h.pc hm fun s1 hm1 hpc1 => ?_
  rw [l33_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.not (.cmp .ult .W64 (.reg .r14) (.reg .r13))).eval (ldEnv m0 st.data P dim i j) = false by
    show (!CmpOp.apply .ult .W64 (reg st.data .r14) (reg st.data .r13)) = false
    rw [h.r14, h.r13, ult_ofNat (by omega) (by omega), decide_eq_true (by omega)]
    rfl] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (b34_in_code.trans hp.1 (by simp [b34])) l34.run hwf (fun _ h => by rw [l34_exit] at h; cases h)
    (by rw [hpc1, Nat.add_assoc, b33_next]) (by rw [l33_after]; exact hm1) fun s2 hm2 hpc2 => ?_
  rw [l34_exit] at hpc2
  simp only [PcOk] at hpc2
  rw [show (SBool.not (.cmp .ult .W64 (.reg .rax) (.reg .r13))).eval (ldEnv m0 st.data P dim i j) = false by
    show (!CmpOp.apply .ult .W64 (reg st.data .rax) (reg st.data .r13)) = false
    rw [h.rax, h.r13, ult_ofNat (by omega) (by omega), decide_eq_true (by omega)]
    rfl] at hpc2
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (b35_in_code.trans hp.1 (by simp [b35])) l35.run hwf (fun _ h => by rw [l35_exit] at h; cases h)
    (by rw [hpc2, Nat.add_assoc, b34_next]) (by rw [l34_after]; exact hm2) fun s3 hm3 hpc3 => ?_
  rw [l35_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [show (SBool.not (.cmp .eq .W64 (.reg .r13) (.load 0 448 8))).eval (ldEnv m0 st.data P dim i j) = true by
    show (!CmpOp.apply .eq .W64 (reg st.data .r13) (Env.load _ 0 448 8)) = true
    rw [h.r13, hN, eq_ofNat (by omega) (by omega), decide_eq_false (by omega)]
    rfl] at hpc3
  simp only [↓reduceIte] at hpc3
  obtain ⟨hbx, hr12, hsp, hk, hmem⟩ := l35_out
  have hd3 : s3.data.dmem = st.data.dmem := hm3.dmem_eq hwf hmem
  have hv : (ldEnv m0 st.data P dim i j).load 1 0 8 = (rawW dim i).getD (j + 1) 0 :=
    load_word rfl (h.rows i (j + 1) (.inl ⟨by omega, by omega⟩))
  have hf : (ldEnv m0 st.data P dim i j).load 2 0 8 = (rawW dim i).getD 0 0 :=
    load_word rfl (h.rows i 0 (.inl ⟨by omega, by omega⟩))
  exact .done _ { h.toRowAt.same hd3 ((hm3.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm3.df fun r hr => hm3.regs r _ (hk r hr) with
    pc := hpc3.trans (hp.label label_27_at)
    rbx := (hm3.regs .rbx _ hbx).trans hv
    r12 := (hm3.regs .r12 _ hr12).trans (by
      show BinOp.apply .xor .W64 (Env.load _ 2 0 8) (Env.load _ 1 0 8) = _
      rw [ap_xor, hv, hf]) }

/-- **The product written** (`b32`): entry `j` of row `i + 1`; then the next entry, or the row's end. -/
theorem mul_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i j : Nat} {st : MachineState}
    (h : AtMul k rt S σ0 dim m0 σ B P i j st) :
    Eventually (step1 Host.exe)
      (fun s => RowIn k rt S σ0 dim m0 σ B P i (j + 1) s ∨ RowEnd k rt S σ0 dim m0 σ B P i s) st := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := h.bounds c
  have hl := c.dim_le
  have hlt := h.lt
  have hjlt := h.jlt
  have hP := h.blkP
  have hmP := hP.mapped h.traj
  have hfr := c.frame_ok h.traj
  have hlo := c.frameLo_toNat
  have hr := c.rsp
  have hS := c.hS
  have hPw := hP.nowrap
  unfold NoWrap at hPw
  set x := P + BitVec.ofNat 64 (8 * (aOf dim (i + 1) + j)) with hx
  have hwx : WrOk σ0 m0 st.data.dmem (x, 8) := hP.wrOk hmP (by omega) (Nat.succ_pos _)
  have hwf : (mulEnv m0 st.data P dim i j).WFRo :=
    roEnv_wf c h.traj (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)) (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact c.frame_wrOk h.traj
        · exact hwx)
      (List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hP.apart_frame c (by omega) (Nat.succ_pos _)) (List.pairwise_singleton _ _))
  have hal : (Kraken.label! ".LCPI615_15").toBitVec.toNat % 16 = 0 := by
    have := (c.table h.traj lut_mem).2.2.2.2.1
    simpa only [lut_align] using this
  have hm0 : Match (mulEnv m0 st.data P dim i j)
      (initRo [2] [6648, 8, 16] [(.rsp, .ptr 0 8)] [(".LCPI615_15", 2)] [alignFact 2 16] [(x32, 1, 0)]) st.data :=
    match_ofMachine_ro (m := st.data) (regions := [(frameLo m0, 6648), (x, 8)] ++ tableRegions lutTables)
      (vars := fun _ => 0) (ret := 0) (ro := [2]) (sregions := [6648, 8, 16]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(".LCPI615_15", 2)]) (bounds := [alignFact 2 16]) (aliases := [(x32, 1, 0)])
      (regionsOk_tables (ws := [6648, 8]) rfl (by decide +kernel))
      ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ ⟨rfl, trivial⟩ ⟨align16_bound hal, trivial⟩
      ⟨by
        show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)) =
          x + BitVec.ofInt 64 0
        rw [ap_add, ap_mul, h.rcx, h.r13, mul8_ofNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  have hm : Match (mulEnv m0 st.data P dim i j) mulS st.data :=
    match_kw (r := 2) (ws := [lutLo, lutHi])
      ((hm0.withKnownBytes (r := 0) (off := 184) (n := 8) (v := .lit 27)
        (frame_bytes (o := 176) (h.com.get (x := BitVec.ofNat 64 27) (by simp [comOffs, comVals])))).withKnownBytes (r := 0) (off := 192)
        (n := 8) (v := .lit 0) (frame_bytes (o := 184) (h.com.get (x := 0#64) (by simp [comOffs, comVals]))))
      rfl (c.table h.traj lut_mem).1 (by decide +kernel)
  refine exec_at_ro (b32_in_code.trans hp.1 (by simp [b32])) l32.run hwf (fun _ h => by rw [l32_exit] at h; cases h)
    h.pc hm fun s hm' hpc => ?_
  obtain ⟨hax, hsi, hdi, hsp, hbp, h13, h14, h15, hcx, hmem⟩ := l32_out
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hs := same_of_writes2 hm' hwf (a := frameLo m0) (b := x) (n0 := 6648) (n1 := 8) (lo := 464) (L := 472) rfl rfl
    (by omega) (by rw [hmem]; decide)
  have hcore := core_heap c h.toCore (lo := 464) (L := 472) (by omega) (by omega) (by omega) hP
    (o := 8 * (aOf dim (i + 1) + j)) (by omega) hs (hm'.kept_ro hwf) hrsp (hm'.df.trans h.df)
  have hR : ∀ o, o ≤ 448 → ∀ t < 8, ¬ (InRange (frameLo m0 + BitVec.ofNat 64 464) (472 - 464)
      (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t) ∨
      InRange x 8 (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t)) := fun o ho t ht hin =>
    hin.elim (frame_word_out c (by omega) (by omega) (by omega) (.inl (by omega)) t ht)
      (hP.frame_word_not c (by omega) (by omega) t ht)
  have hcom : Slots s.data.dmem m0 comOffs (comVals dim B P (reg m0 .rdi)) := h.com.keep hs fun o ho =>
    hR o (by simp only [comOffs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  have hrow : Slots s.data.dmem m0 rowOffs (rowVals dim i) := h.row.keep hs fun o ho =>
    hR o (by simp only [rowOffs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  have hrowv : ∀ o v, (o, v) ∈ rowOffs.zip (rowVals dim i) → (mulEnv m0 st.data P dim i j).load 0 (8 + o) 8 = v :=
    fun o v hov => load_frame rfl (h.row.get hov)
  have h456 : W s.data.dmem (fbase m0 + BitVec.ofNat 64 456) (BitVec.ofNat 64 (aOf dim (i + 1) + (j + 1))) := by
    have := W_of_findWrite hm' (r := 0) (n := 6648) (b := frameLo m0) rfl (off := 464) (by omega)
      (v := .bin .add .W64 (.reg .r13) (.lit 1)) (by rw [hmem]; decide)
    rw [show (Sym.bin .add .W64 (.reg .r13) (.lit 1)).eval (mulEnv m0 st.data P dim i j) =
        BitVec.ofNat 64 (aOf dim (i + 1) + (j + 1)) by
      show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
      rw [ap_add, h.r13, add_ofNat, Nat.add_assoc]] at this
    exact (frame_addr m0 456 : frameLo m0 + BitVec.ofNat 64 (8 + 456) = _) ▸ this
  have hword : W s.data.dmem (P + BitVec.ofNat 64 (8 * (aOf dim (i + 1) + j))) ((rawW dim (i + 1)).getD j 0) := by
    have := W_of_findWrite hm' (r := 1) (n := 8) (b := x) rfl (off := 0) (by omega)
      (v := mulT (.reg .rbx) (.reg .r12)) (by rw [hmem]; decide)
    rw [eval_mulT, show (Sym.reg .rbx).eval (mulEnv m0 st.data P dim i j) = _ from h.rbx,
      show (Sym.reg .r12).eval (mulEnv m0 st.data P dim i j) = _ from h.r12, BitVec.xor_comm,
      ← rawW_succ_getD (by rw [length_rawW]; omega), BitVec.add_zero] at this
    exact this
  have hrows : Rows s.data.dmem P dim (i + 1) (j + 1) := h.rows.write (fun n hn x' hx' =>
    W_keep hx' hs fun t ht hin => hin.elim
      (fun hin => by
        obtain ⟨u, hu, he⟩ := addr_of_inRange hin
        exact fresh_not_frame c (hP.fresh (8 * n + t) (by omega)) (j := 464 + u) (by omega)
          ((addr_add _ _ _).symm.trans (he.trans (addr_add _ _ _))))
      (Apart.not_inRange (hP.apart_words (o := 8 * n) (n := 8) (o' := 8 * (aOf dim (i + 1) + j)) (n' := 8)
        (by omega) (by omega) (Nat.succ_pos _) (Nat.succ_pos _) (.inl (by omega)))
        (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) hwx.2.1 ht)) hword
  have hrsi : reg s.data .rsi = BitVec.ofNat 64 (dim - i) :=
    (hm'.regs .rsi _ hsi).trans (hrowv 16 _ (by simp [rowOffs, rowVals]))
  have hrdi : reg s.data .rdi = BitVec.ofNat 64 (i + 1) :=
    (hm'.regs .rdi _ hdi).trans (hrowv 24 _ (by simp [rowOffs, rowVals]))
  have hrax : reg s.data .rax = BitVec.ofNat 64 (aOf dim i) :=
    (hm'.regs .rax _ hax).trans (hrowv 32 _ (by simp [rowOffs, rowVals]))
  have hrcx : reg s.data .rcx = P := (hm'.regs .rcx _ hcx).trans h.rcx
  have hr13 : reg s.data .r13 = BitVec.ofNat 64 (aOf dim (i + 1) + (j + 1)) := (hm'.regs .r13 _ h13).trans (by
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [ap_add, h.r13, add_ofNat, Nat.add_assoc])
  have hrbp : reg s.data .rbp = BitVec.ofNat 64 (dim - i - 1 - (j + 1)) := (hm'.regs .rbp _ hbp).trans (by
    show BinOp.apply .sub .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) = _
    rw [ap_sub, h.rbp, sub_ofNat (by omega) (by omega), show dim - i - 1 - j - 1 = dim - i - 1 - (j + 1) by omega])
  have hst : RowsSt rt S σ0 dim m0 σ B P s.data := { hcore with blkB := h.blkB, blkP := hP, live := h.live }
  rw [l32_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0)).eval (mulEnv m0 st.data P dim i j) =
      decide (dim - i - 1 - (j + 1) = 0) by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .rbp) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [ap_sub, h.rbp, sub_ofNat (by omega) (by omega), eq_ofNat (by omega) (by omega),
      show dim - i - 1 - j - 1 = dim - i - 1 - (j + 1) by omega]] at hpc
  by_cases hend : dim - i - 1 - (j + 1) = 0
  · simp only [hend, decide_true, ↓reduceIte] at hpc
    have hj : j + 1 = dim - (i + 1) := by omega
    have h2 : aOf dim (i + 1 + 1) = aOf dim (i + 1) + (j + 1) := by rw [hj]; exact aOf_succ dim (i + 1)
    refine .done _ (.inr { hst with
      pc := hpc.trans (hp.label label_25_at)
      com := hcom
      row := hrow
      s456 := h2 ▸ h456
      rows := (hj ▸ hrows : Rows s.data.dmem P dim (i + 1) (dim - (i + 1))).next
      lt := hlt
      rax := hrax
      rcx := hrcx
      rsi := hrsi
      rdi := hrdi
      r13 := h2 ▸ hr13 })
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine .done _ (.inl { hst with
      pc := by rw [hpc, Nat.add_assoc, b32_next]
      com := hcom
      row := hrow
      s456 := h456
      rows := hrows
      lt := hlt
      jlt := by omega
      rax := hrax
      rcx := hrcx
      rsi := hrsi
      rdi := hrdi
      rbp := hrbp
      r13 := hr13
      r14 := (hm'.regs .r14 _ h14).trans (by
        show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
        rw [ap_add, h.r14, add_ofNat, Nat.add_assoc])
      r15 := (hm'.regs .r15 _ h15).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r15) = _
        rw [ap_add, h.r15, add_ofNat]
        exact congrArg (BitVec.ofNat 64) (by omega)) })

/-- **A row's end** (`b29`): the next row's head, or after the last row `b40` and the scaling. -/
theorem end_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i : Nat} {st : MachineState}
    (h : RowEnd k rt S σ0 dim m0 σ B P i st) :
    Eventually (step1 Host.exe)
      (fun s => RowHead k rt S σ0 dim m0 σ B P (i + 1) s ∨ AtB41 k rt S σ0 dim m0 σ B P s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hn := nOf_ge dim (by omega) hl.1
  have h1 := aOf_succ dim i
  have h3 := aOf_mono dim (show i + 1 ≤ dim by omega)
  rw [aOf_self dim (by omega)] at h3
  have hwf := frame_wf c h.traj
  have hrow : ∀ o v, (o, v) ∈ rowOffs.zip (rowVals dim i) → (frameEnv m0 st.data).load 0 (8 + o) 8 = v :=
    fun o v hov => frame_load (h.row.get hov)
  have hcom : ∀ o v, (o, v) ∈ comOffs.zip (comVals dim B P (reg m0 .rdi)) →
      (frameEnv m0 st.data).load 0 (8 + o) 8 = v := fun o v hov => frame_load (h.com.get hov)
  refine exec_at (b29_in_code.trans hp.1 (by simp [b29])) l29.run hwf (fun _ h => by rw [l29_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s hm hpc => ?_
  obtain ⟨hax, hdx, hsi, hdi, hsp, hbp, h14, h15, hk, hmem⟩ := l29_out
  have hd : s.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  have hrsp : rspOf s.data = fbase m0 := (hm.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hst := h.toRowsSt.same hd hrsp hm.df
  rw [l29_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.cmp .eq .W64 (.load 0 64 8) (.load 0 8 8)).eval (frameEnv m0 st.data) = decide (i + 2 = dim) by
    show CmpOp.apply .eq .W64 (Env.load _ 0 (8 + 56) 8) (Env.load _ 0 (8 + 0) 8) = _
    rw [hrow 56 (BitVec.ofNat 64 (i + 2)) (by simp [rowOffs, rowVals]), frame_load (o := 0) (by simpa using h.hdim),
      eq_ofNat (by omega) (by omega)]] at hpc
  by_cases hend : i + 2 = dim
  · simp only [hend, decide_true, ↓reduceIte] at hpc
    -- `b40`: the vector and `8 dim` reloaded.
    have hwf2 := frame_wf c hst.traj
    refine exec_at (b40_in_code.trans hp.1 (by simp [b40])) l40.run hwf2 (fun _ h => by rw [l40_exit] at h; cases h)
      (hpc.trans (hp.label label_35_at)) (frame_match hrsp) fun s2 hm2 hpc2 => ?_
    obtain ⟨hcx, h12, hsp2, hk2, hmem2⟩ := l40_out
    have hd2 : s2.data.dmem = s.data.dmem := hm2.dmem_eq hwf2 hmem2
    have hd' : s2.data.dmem = st.data.dmem := hd2.trans hd
    have hcom2 : ∀ o v, (o, v) ∈ comOffs.zip (comVals dim B P (reg m0 .rdi)) →
        (frameEnv m0 s.data).load 0 (8 + o) 8 = v := fun o v hov => frame_load (hd ▸ h.com.get hov)
    have hend' : i + 1 + 1 = dim := hend
    have hN : aOf dim (i + 1 + 1) = nOf dim := by rw [hend']; exact aOf_self dim (by omega)
    rw [l40_exit] at hpc2
    exact .done _ (.inr { hst.same hd2 ((hm2.regs .rsp _ hsp2).trans (by
        show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm2.df with
      pc := by simp only [PcOk] at hpc2; rw [hpc2, Nat.add_assoc, b40_next]
      slotB := hd' ▸ h.com.get (by simp [comOffs, comVals])
      s200 := hd' ▸ h.com.get (by simp [comOffs, comVals])
      s440 := hd' ▸ h.com.get (by simp [comOffs, comVals])
      s448 := hd' ▸ h.com.get (by simp [comOffs, comVals])
      s456 := hd' ▸ hN ▸ h.s456
      rows := hd' ▸ hend' ▸ h.rows
      rcx := (hm2.regs .rcx _ hcx).trans (hcom2 448 (P) (by simp [comOffs, comVals]))
      r12 := (hm2.regs .r12 _ h12).trans (hcom2 96 (BitVec.ofNat 64 (8 * dim)) (by simp [comOffs, comVals]))
      r13 := ((hm2.regs .r13 _ (hk2 .r13 (by simp))).trans ((hm.regs .r13 _ (hk .r13 (by simp))).trans
        h.r13)).trans (by rw [hN]) })
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine .done _ (.inl { hst with
      pc := by rw [hpc, Nat.add_assoc, b29_next]
      com := hd ▸ h.com
      s456 := hd ▸ h.s456
      rows := hd ▸ h.rows
      lt := by omega
      rax := (hm.regs .rax _ hax).trans (by
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (Env.load _ 0 (8 + 104) 8) (reg st.data .rax))
          (reg st.data .rdi) = _
        rw [ap_sub, ap_add, hcom 104 (BitVec.ofNat 64 (dim + 1)) (by simp [comOffs, comVals]), h.rax, h.rdi, add_ofNat,
          sub_ofNat (by omega) (by omega), h1]
        exact congrArg (BitVec.ofNat 64) (by omega))
      rcx := (hm.regs .rcx _ (hk .rcx (by simp))).trans h.rcx
      rdx := (hm.regs .rdx _ hdx).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (Env.load _ 0 (8 + 72) 8) = _
        rw [ap_add, hrow 72 (BitVec.ofNat 64 (8 * (dim - i))) (by simp [rowOffs, rowVals]), BitVec.add_comm,
          add_neg_ofNat (c := 8) (by norm_num) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega))
      rsi := (hm.regs .rsi _ hsi).trans ((hrow 48 (BitVec.ofNat 64 (dim - i - 1)) (by simp [rowOffs, rowVals])).trans (congrArg (BitVec.ofNat 64) (by omega)))
      rdi := (hm.regs .rdi _ hdi).trans (hrow 56 (BitVec.ofNat 64 (i + 2)) (by simp [rowOffs, rowVals]))
      rbp := (hm.regs .rbp _ hbp).trans (by
        show BinOp.apply .sub .W64 (Env.load _ 0 (8 + 80) 8) (BitVec.ofNat 64 1) = _
        rw [ap_sub, hrow 80 (BitVec.ofNat 64 (dim - i - 1)) (by simp [rowOffs, rowVals]), sub_ofNat (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega))
      r13 := (hm.regs .r13 _ (hk .r13 (by simp))).trans h.r13
      r14 := (hm.regs .r14 _ h14).trans (by
        show BinOp.apply .add .W64 (reg st.data .rsi) (Env.load _ 0 (8 + 112) 8) = _
        rw [ap_add, h.rsi, hrow 112 (BitVec.ofNat 64 (aOf dim i + 1)) (by simp [rowOffs, rowVals]), add_ofNat, h1]
        exact congrArg (BitVec.ofNat 64) (by omega))
      r15 := (hm.regs .r15 _ h15).trans (by
        show BinOp.apply .add .W64 (Env.load _ 0 (8 + 72) 8) (Env.load _ 0 (8 + 64) 8) = _
        rw [ap_add, hrow 72 (BitVec.ofNat 64 (8 * (dim - i))) (by simp [rowOffs, rowVals]),
          hrow 64 (BitVec.ofNat 64 (8 * aOf dim i)) (by simp [rowOffs, rowVals]), add_ofNat, h1]
        exact congrArg (BitVec.ofNat 64) (by omega)) })

/-- **A row's head** (`b30`): the row's words saved, to its first entry. -/
theorem head_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i : Nat} {st : MachineState}
    (h : RowHead k rt S σ0 dim m0 σ B P i st) : Eventually (step1 Host.exe) (RowIn k rt S σ0 dim m0 σ B P i 0) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hn := nOf_ge dim (by omega) hl.1
  have h1 := aOf_succ dim i
  have h3 := aOf_mono dim (show i + 1 ≤ dim by omega)
  rw [aOf_self dim (by omega)] at h3
  have hwf := frame_wf c h.traj
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  refine exec_at (b30_in_code.trans hp.1 (by simp [b30])) l30.run hwf (fun _ h => by rw [l30_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s hm hpc => ?_
  obtain ⟨hdx, hsp, hbp, hk, hmem⟩ := l30_out
  have hrsp : rspOf s.data = fbase m0 := (hm.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hst, hrows⟩ := h.toRowsSt.frame_step c hm hrsp (by rw [hmem]; decide) (i := i + 1) (j := 0)
    (by omega) h.rows
  have hreg : ∀ r ∈ [Reg64.rax, .rcx, .rsi, .rdi, .r13, .r14, .r15], reg s.data r = reg st.data r :=
    fun r hr => hm.regs r _ (hk r hr)
  rw [l30_exit] at hpc
  refine .done _ { hst with
    pc := hpc.trans (hp.label label_28_at)
    com := Slots.keep_block hm hwf.toWFRo rfl hnw h.com (by rw [hmem]; decide)
    row := fun p hp' => by
      simp only [rowOffs, rowVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact W_frame_write hm (o := 16) (by omega) (v := .reg .rsi) (by rw [hmem]; decide) h.rsi
      · exact W_frame_write hm (o := 24) (by omega) (v := .reg .rdi) (by rw [hmem]; decide) h.rdi
      · exact W_frame_write hm (o := 32) (by omega) (v := .reg .rax) (by rw [hmem]; decide) h.rax
      · exact W_frame_write hm (o := 48) (by omega) (v := .bin .add .W64 (.reg .rsi) (.lit 18446744073709551615))
          (by rw [hmem]; decide) (by
            show BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 18446744073709551615) = _
            rw [ap_add, h.rsi, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega)])
      · exact W_frame_write hm (o := 56) (by omega) (v := .bin .add .W64 (.reg .rdi) (.lit 1))
          (by rw [hmem]; decide) (by
            show BinOp.apply .add .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
            rw [ap_add, h.rdi, add_ofNat])
      · exact W_frame_write hm (o := 64) (by omega) (v := .reg .r15) (by rw [hmem]; decide) h.r15
      · exact W_frame_write hm (o := 72) (by omega) (v := .reg .rdx) (by rw [hmem]; decide) h.rdx
      · exact W_frame_write hm (o := 80) (by omega) (v := .reg .rbp) (by rw [hmem]; decide) h.rbp
      · exact W_frame_write hm (o := 112) (by omega) (v := .reg .r14) (by rw [hmem]; decide) h.r14
    s456 := W_frame_block hm hwf.toWFRo rfl hnw (o := 456) (by omega) (by rw [hmem]; decide) h.s456
    rows := hrows
    lt := hlt
    jlt := by omega
    rax := (hreg .rax (by simp)).trans h.rax
    rcx := (hreg .rcx (by simp)).trans h.rcx
    rsi := (hreg .rsi (by simp)).trans h.rsi
    rdi := (hreg .rdi (by simp)).trans h.rdi
    rbp := (hm.regs .rbp _ hbp).trans (by
      show BinOp.apply .add .W64 (reg st.data .rbp)
        (if CmpOp.apply .ult .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0) = _
      rw [h.rbp, ult_ofNat (by omega) (by omega), decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, ap_add, add_ofNat]
      rfl)
    r13 := (hreg .r13 (by simp)).trans h.r13
    r14 := (hreg .r14 (by simp)).trans h.r14
    r15 := (hreg .r15 (by simp)).trans h.r15 }

/-- **After `memcpy`** (`b26`): below two rows, `b39` and the scaling; else `b27` sets the loop up, to row `0`'s
head. -/
theorem b26_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB26 k rt S σ0 dim m0 σ B P st) :
    Eventually (step1 Host.exe)
      (fun s => AtB41 k rt S σ0 dim m0 σ B P s ∨ RowHead k rt S σ0 dim m0 σ B P 0 s) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hwf := frame_wf c h.traj
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hm : Match (frameEnv m0 st.data) rowFS st.data :=
    match_ofMachine (m := st.data) (regions := [(frameLo m0, 6648)]) (sregions := [6648])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [alignFactAt 0 184 16]) (aliases := [])
      ⟨rfl, trivial⟩ ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial ⟨frame_alignAt c rfl (by decide) (by decide), trivial⟩
      trivial
  have hdim : (frameEnv m0 st.data).load 0 8 8 = BitVec.ofNat 64 dim := frame_load (o := 0) (by simpa using h.hdim)
  have hst0 : RowsSt rt S σ0 dim m0 σ B P st.data :=
    { h.toCore with blkB := h.blkB, blkP := h.blkP, live := h.live }
  have hr13 : (Sym.bin .add .W64 (.load 0 8 8) (.reg .r13)).eval (frameEnv m0 st.data) = BitVec.ofNat 64 dim := by
    show BinOp.apply .add .W64 (Env.load _ 0 8 8) (reg st.data .r13) = _
    rw [ap_add, hdim, h.r13, BitVec.add_zero]
  have ha1 : aOf dim (0 + 1) = dim := by simp [aOf]
  refine exec_at (b26_in_code.trans hp.1 (by simp [b26])) l26.run hwf (fun _ h => by rw [l26_exit] at h; cases h)
    h.pc hm fun s1 hm1 hpc1 => ?_
  rw [l26_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .ult .W64 (.load 0 8 8) (.lit 2)).eval (frameEnv m0 st.data) = decide (dim < 2) by
    show CmpOp.apply .ult .W64 (Env.load _ 0 8 8) (BitVec.ofNat 64 2) = _
    rw [hdim, ult_ofNat (by omega) (by omega)]] at hpc1
  by_cases h2 : dim < 2
  · -- One row: `b39` to the scaling.
    simp only [decide_eq_true h2, ↓reduceIte] at hpc1
    obtain rfl : dim = 1 := by omega
    refine exec_at (b39_in_code.trans hp.1 (by simp [b39])) l39.run hwf (fun _ h => by rw [l39_exit] at h; cases h)
      (hpc1.trans (hp.label label_34_at)) (by rw [l26_after]; exact hm1) fun s2 hm2 hpc2 => ?_
    obtain ⟨hcx, h13, hsp, hk, hmem⟩ := l39_out
    have hrsp : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
    obtain ⟨hst, hrows⟩ := hst0.frame_step c hm2 hrsp (by rw [hmem]; decide) (i := 1) (j := 0) (by decide)
      (Rows.init h.copied)
    rw [l39_exit] at hpc2
    exact .done _ (.inl { hst with
      pc := hpc2.trans (hp.label label_36_at)
      slotB := W_frame_block hm2 hwf.toWFRo rfl hnw (o := 8) (by omega) (by rw [hmem]; decide) h.slotB
      s200 := W_frame_write hm2 (o := 200) (by omega) (v := .reg .r15) (by rw [hmem]; decide) h.r15
      s440 := W_frame_block hm2 hwf.toWFRo rfl hnw (o := 440) (by omega) (by rw [hmem]; decide) h.s440
      s448 := W_frame_block hm2 hwf.toWFRo rfl hnw (o := 448) (by omega) (by rw [hmem]; decide) h.s448
      s456 := W_frame_write hm2 (o := 456) (by omega) (v := .bin .add .W64 (.load 0 8 8) (.reg .r13))
        (by rw [hmem]; decide) hr13
      rows := hrows
      rcx := (hm2.regs .rcx _ hcx).trans h.rbx
      r12 := (hm2.regs .r12 _ (hk .r12 (by simp))).trans h.r12
      r13 := (hm2.regs .r13 _ h13).trans hr13 })
  · -- `b27`: the loop's set-up.
    simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine exec_at (b27_in_code.trans hp.1 (by simp [b27])) l27.run hwf (fun _ h => by rw [l27_exit] at h; cases h)
      (by rw [hpc1, Nat.add_assoc, b26_next]) (by rw [l26_after]; exact hm1) fun s2 hm2 hpc2 => ?_
    obtain ⟨hax, hcx, hdx, hsi, hdi, hsp, hbp, h13, h14, h15, hbx, h12, hmem⟩ := l27_out
    have hrsp : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
    obtain ⟨hst, hrows⟩ := hst0.frame_step c hm2 hrsp (by rw [hmem]; decide) (i := 1) (j := 0)
      (by rw [show aOf dim 1 = dim from ha1]; omega)
      (Rows.init h.copied)
    rw [l27_exit] at hpc2
    refine .done _ (.inr { hst with
      pc := hpc2.trans (hp.label label_26_at)
      com := fun p hp' => by
        simp only [comOffs, comVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact W_frame_block hm2 hwf.toWFRo rfl hnw (o := 8) (by omega) (by rw [hmem]; decide) h.slotB
        · exact W_frame_write hm2 (o := 96) (by omega) (v := .reg .r12) (by rw [hmem]; decide) h.r12
        · exact W_frame_block hm2 hwf.toWFRo rfl hnw (o := 104) (by omega) (by rw [hmem]; decide) h.s104
        · exact W_frame_write hm2 (o := 176) (by omega) (v := .lit 27) (by rw [hmem]; decide) rfl
        · exact W_frame_write hm2 (o := 184) (by omega) (v := .lit 0) (by rw [hmem]; decide) rfl
        · exact W_frame_write hm2 (o := 200) (by omega) (v := .reg .r15) (by rw [hmem]; decide) h.r15
        · exact W_frame_block hm2 hwf.toWFRo rfl hnw (o := 440) (by omega) (by rw [hmem]; decide) h.s440
        · exact W_frame_block hm2 hwf.toWFRo rfl hnw (o := 448) (by omega) (by rw [hmem]; decide) h.s448
      s456 := W_frame_write hm2 (o := 456) (by omega) (v := .bin .add .W64 (.load 0 8 8) (.reg .r13))
        (by rw [hmem]; decide) (hr13.trans (by rw [ha1]))
      rows := hrows
      lt := by omega
      rax := (hm2.regs .rax _ hax).trans rfl
      rcx := (hm2.regs .rcx _ hcx).trans h.rbx
      rdx := (hm2.regs .rdx _ hdx).trans (by
        show BinOp.apply .mul .W64 (Env.load _ 0 8 8) (BitVec.ofNat 64 8) = _
        rw [ap_mul, hdim, mul8_ofNat, Nat.sub_zero])
      rsi := (hm2.regs .rsi _ hsi).trans (hdim.trans (by rw [Nat.sub_zero]))
      rdi := (hm2.regs .rdi _ hdi).trans rfl
      rbp := (hm2.regs .rbp _ hbp).trans (by
        show BinOp.apply .add .W64 (Env.load _ 0 8 8) (BitVec.ofNat 64 18446744073709551615) = _
        rw [ap_add, hdim, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega), Nat.sub_zero])
      r13 := (hm2.regs .r13 _ h13).trans (hr13.trans (by rw [ha1]))
      r14 := (hm2.regs .r14 _ h14).trans rfl
      r15 := (hm2.regs .r15 _ h15).trans rfl })

/-- **The rows' loop** from an entry to the scaling. -/
theorem rows_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i j : Nat} {st : MachineState}
    (h : RowIn k rt S σ0 dim m0 σ B P i j st) : Eventually (step1 Host.exe) (AtB41 k rt S σ0 dim m0 σ B P) st := by
  refine Sym.loop (fun n s => ∃ i j, n = nOf dim - (aOf dim (i + 1) + j) ∧ RowIn k rt S σ0 dim m0 σ B P i j s)
    (fun n s ⟨i, j, hn, hI⟩ => ?_) ⟨i, j, rfl, h⟩
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hI.bounds c
  have hjlt := hI.jlt
  have h2 : aOf dim (i + 1 + 1) = aOf dim (i + 1) + (dim - (i + 1)) := aOf_succ dim (i + 1)
  refine ((ld_ok hp c hI).bind fun s hs => mul_ok hp c hs).bind fun s hs => ?_
  rcases hs with hs | hs
  · exact .done _ (.inr ⟨_, by omega, i, j + 1, rfl, hs⟩)
  · refine (end_ok hp c hs).bind fun s hs => ?_
    rcases hs with hs | hs
    · exact (head_ok hp c hs).mono fun s hs => .inr ⟨_, by have := hs.bounds c; omega, i + 1, 0, rfl, hs⟩
    · exact .done _ (.inl hs)

/-- **The rows**: from `memcpy`'s return to the scaling (`b41`), the vector holding the rows. -/
theorem rows_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB26 k rt S σ0 dim m0 σ B P st) : Eventually (step1 Host.exe) (AtB41 k rt S σ0 dim m0 σ B P) st :=
  (b26_ok hp c h).bind fun _ hs => hs.elim (fun hs => .done _ hs) fun hs =>
    (head_ok hp c hs).bind fun _ hs => rows_loop hp c hs

end

end

end ProverAsm.Commit.X64.Standard
