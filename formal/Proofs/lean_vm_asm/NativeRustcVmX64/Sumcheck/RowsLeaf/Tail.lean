module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Base

/-!
# `Rows::leaf` on x86-64: the found path's state, its last word and its return

Where position `k` is found (`Fd`): the row's words in the proof's bytes (`rowW`), the output's
chunks (`outW`). The state of the copy (`Bd`: RAX = `1`, RCX the width, RDX the bytes' address,
RSI `8 · width - 8`, R9 the row's bytes, R10 the zeros, R11 the row's end) and the output's
first `i` words written (`Out`). `fin47` returns; `tail42` writes the last word (`b42` to `b46`:
zero, or the row's word) and returns.
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 add_mul8 ofNat_neg lt_ofNat eq_ofNat keep_reg)

public section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

@[expose] public section

/-- The `k`-th row's first byte. -/
abbrev start (k : Nat) : Nat := rows.bytes.length - (k + 1) * (8 * rows.row)

/-- The `k`-th row's end. -/
abbrev stop (k : Nat) : Nat := rows.bytes.length - k * (8 * rows.row)

/-- **Position `k` found**, the bytes at `P`. -/
structure Fd (P : BitVec 64) (k : Nat) : Prop where
  g : Geo a q rows m0
  hk : k < rows.positions.size
  hn : rows.positions.size ≤ 226
  hW : (rows.zeros + rows.row) ≤ 64
  hlen : rows.bytes.length = 8 * rows.row * rows.positions.size
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  hleaf : rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = some (rows.leafAt k)

/-- The output's first `i` words: the leaf's. -/
def Out (k i : Nat) (d : MachineData) : Prop :=
  ∀ j < i, NativeRustcVm.WordAt d.dmem (off (reg m0 .rdx) (8 * j)) (rows.leafWord k j)

/-- The copy's registers. -/
structure Bd (P : BitVec 64) (k : Nat) (d : MachineData) : Prop where
  cm : Cm m0 d
  rax : reg d .rax = BitVec.ofNat 64 1
  rcx : reg d .rcx = BitVec.ofNat 64 ((rows.zeros + rows.row))
  rdx : reg d .rdx = P
  rsi : reg d .rsi = BitVec.ofNat 64 (8 * (rows.zeros + rows.row) - 8)
  r9 : reg d .r9 = BitVec.ofNat 64 (8 * rows.row)
  r10 : reg d .r10 = BitVec.ofNat 64 rows.zeros
  r11 : reg d .r11 = BitVec.ofNat 64 (stop rows k)

end

variable {a q rows m0} {P : BitVec 64} {k : Nat}

theorem Fd.stop_eq (fd : Fd a q rows m0 P k) : stop rows k = start rows k + 8 * rows.row := by
  have := rowEnd_le fd.hk fd.hlen
  rw [Nat.add_mul] at this
  show rows.bytes.length - k * (8 * rows.row) =
    rows.bytes.length - (k + 1) * (8 * rows.row) + 8 * rows.row
  rw [Nat.add_mul]
  omega

theorem Fd.len_lt (fd : Fd a q rows m0 P k) : rows.bytes.length ≤ 115712 := by
  rw [fd.hlen]
  have : rows.zeros + rows.row ≤ 64 := fd.hW
  calc 8 * rows.row * rows.positions.size ≤ 8 * 64 * 226 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) fd.hn
    _ = 115712 := rfl

/-- **The row's word `j`**: mapped, not wrapping, apart from the frame and the output, the proof's
bytes' word. -/
theorem rowW (fd : Fd a q rows m0 P k) {d : MachineData} (hc : Cm m0 d) {j : Nat}
    (hj : j < rows.row) :
    NativeRustcVm.Mapped d.dmem (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (stackBelow m0 40) 48 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (reg m0 .rdx) 512 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
        (wordAt rows.bytes (start rows k + 8 * j)) := by
  have hst := fd.stop_eq
  have hkk := rowEnd_le fd.hk fd.hlen
  have hL : 0 < rows.bytes.length := by
    have : 8 * rows.row ≤ rows.bytes.length := le_trans (by rw [Nat.add_mul]; omega) hkk
    omega
  obtain ⟨hA1, hA2⟩ := fd.hIn hL
  have hnwA : a.addr.toNat + a.size ≤ 2 ^ 64 := fd.g.nwA
  have hle : start rows k + 8 * j + 8 ≤ rows.bytes.length := by
    have : stop rows k ≤ rows.bytes.length := Nat.sub_le _ _
    omega
  have hx : (off P (start rows k + 8 * j)).toNat = P.toNat + (start rows k + 8 * j) :=
    toNat_off (by omega)
  have hnw : NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 := by
    unfold NativeRustcVm.NoWrap; omega
  have h2 : NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (stackBelow m0 40) 48 := by
    have := fd.g.apA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have h1 : NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (reg m0 .rdx) 512 := by
    have := fd.g.apOA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have hw0 := wordAt_of_bytesAt fd.hB hle
  have hw : NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
      (wordAt rows.bytes (start rows k + 8 * j)) := by
    have := keepB fd.g hc hnw h1 h2 (o := 0) (bs := NativeRustcVm.wordBytes (wordAt rows.bytes (start rows k + 8 * j))) (by rw [length_wordBytes])
      (by rw [off_zero]; exact hw0)
    rwa [off_zero] at this
  exact ⟨mapped_of_word hw, hnw, h2, h1, hw⟩

/-- **The output's chunk** at `o`. -/
theorem outW (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {o sz : Nat}
    (hs : 0 < sz) (h : o + sz ≤ 512) :
    NativeRustcVm.Mapped d.dmem (off (reg m0 .rdx) o) sz ∧
      NativeRustcVm.NoWrap (off (reg m0 .rdx) o) sz ∧
      NativeRustcVm.Apart (off (reg m0 .rdx) o) sz (stackBelow m0 40) 48 := by
  have hnw : (reg m0 .rdx).toNat + 512 ≤ 2 ^ 64 := g.nwO
  have hx : (off (reg m0 .rdx) o).toNat = (reg m0 .rdx).toNat + o := toNat_off (by omega)
  refine ⟨mapped_off (Mapped.keeps g.mO hc.frame.kept) h, by unfold NativeRustcVm.NoWrap; omega,
    ?_⟩
  have := g.apO
  unfold NativeRustcVm.Apart at this ⊢; omega

/-- A row word apart from an output chunk. -/
theorem apart_row_out (g : Geo a q rows m0) {x : BitVec 64} {o sz : Nat} (hs : 0 < sz)
    (h : o + sz ≤ 512)
    (hx : NativeRustcVm.Apart x 8 (reg m0 .rdx) 512) :
    NativeRustcVm.Apart (off (reg m0 .rdx) o) sz x 8 := by
  have hnw : (reg m0 .rdx).toNat + 512 ≤ 2 ^ 64 := g.nwO
  have hx' : (off (reg m0 .rdx) o).toNat = (reg m0 .rdx).toNat + o := toNat_off (by omega)
  unfold NativeRustcVm.Apart at hx ⊢; omega

/-- **The leaf** is the output's words. -/
theorem out_full {d : MachineData} (hO : Out rows m0 k ((rows.zeros + rows.row)) d) :
    NativeRustcVm.WordsAt d.dmem (reg m0 .rdx) (rows.leafAt k).toList :=
  wordsAt_iff.mpr fun j hj ↦ by
    rw [Array.length_toList, leafAt_size] at hj
    rw [Array.getElem_toList, leafAt_getElem]
    exact hO j hj

variable [Host] {c : Nat}

/-- A block's fall-through: the next block's start. -/
theorem next_pc' {st : MachineState} {x l y : Nat} (h : x + l = y)
    (hpc : st.pc = Host.addrOf (c + x + l)) : st.pc = Host.addrOf (c + y) := by
  rw [hpc, Nat.add_assoc, h]

/-! ## The return -/

/-- **`b47`**: the epilogue; RAX kept, RDX = RCX. -/
theorem fin47 (hp : Placed code c) (g : Geo a q rows m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b47Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax =
      (okWord (rows.leaf (UInt64.ofBitVec (reg m0 .rsi))).isSome).toBitVec)
    (hws : ∀ ws, rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = some ws →
      (reg st.data .rcx).toNat = ws.size ∧
        NativeRustcVm.WordsAt st.data.dmem (reg m0 .rdx) ws.toList) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf := wf0 g hc.frame
  refine exec_at (infix_of b47_in_code (by simp [b47]) hp) exit_b47 hwf nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hepi, hmem, hrdx, hrax'⟩ := ok_b47
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hc.frame hwf hm' hepi
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hc.frame.load_ret g.stk le_rfl, hrsp, ?_, ?_, ?_, hsv⟩
  · rw [show reg st'.data .rax = _ from hm'.regs .rax _ hrax']; exact hrax
  · intro ws hws'
    rw [show reg st'.data .rdx = _ from hm'.regs .rdx _ hrdx, hd]
    exact hws ws hws'
  · intro p hp'
    rw [hd]
    exact hc.so p hp'

/-- A conditional exit's target, its condition evaluated. -/
theorem pc_cond {env : Env} {cnd : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond cnd l) next st) {b : Bool} (hb : cnd.eval env = b) :
    st.pc = if b then Labels.label l else next := by
  simp only [PcOk] at h
  rw [h, hb]

omit [Host] in
theorem off_sum (P : BitVec 64) (x y : Nat) :
    BitVec.ofNat 64 x + P + BitVec.ofNat 64 y = off P (x + y) := by
  simp only [off, BitVec.ofNat_add]
  ac_rfl

/-- **Found, the output written**: `b47` returns the leaf. -/
theorem done47 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b47Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 1)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 ((rows.zeros + rows.row))) (hO : Out rows m0 k ((rows.zeros + rows.row)) st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st :=
  fin47 hp fd.g hpc hc (by rw [fd.hleaf, hrax]; rfl) fun ws hws ↦ by
    rw [fd.hleaf, Option.some.injEq] at hws
    subst hws
    refine ⟨?_, out_full hO⟩
    rw [hrcx, leafAt_size, toNat_ofNat_lt (by have : rows.zeros + rows.row ≤ 64 := fd.hW; omega)]

omit [Host] in
theorem storeS_some : ∀ r ∈ allRegs, (storeS.reg r).isSome := by native_decide

/-- **`b46`**: the last word, RDX, stored at R12. -/
theorem at46 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {t : Nat}
    (hpc : st.pc = Host.addrOf (c + b46Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 1)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 ((rows.zeros + rows.row))) (ht : t + 1 = (rows.zeros + rows.row))
    (hr12 : reg st.data .r12 = off (reg m0 .rdx) (8 * t))
    (hrdx : reg st.data .rdx = (rows.leafWord k t).toBitVec) (hO : Out rows m0 k t st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  obtain ⟨hmo, hnw, hap⟩ := outW fd.g hc (o := 8 * t) (sz := 8) (by omega) (by omega)
  have hwf := wf1 fd.g hc.frame hmo hnw hap
  have hm : Match (frameEnv m0 st.data 40 [(off (reg m0 .rdx) (8 * t), 8)]) storeS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, known_ptr rfl hr12, trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b46_in_code (by simp [b46]) hp) exit_b46 hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨⟨hmid, hws, hkr⟩, hw⟩ := ok_b46
  obtain ⟨hc', hs⟩ := blkW hc hwf hm' hmid (by omega) le_rfl hws
  have hx : NativeRustcVm.WordAt st'.data.dmem (off (reg m0 .rdx) (8 * t)) (rows.leafWord k t) := by
    have := wordAt_write hm' (r := 1) (o := 0) rfl (by omega) fun i hi ↦ by
      rw [Nat.zero_add]; exact hw i hi
    rw [off_zero] at this
    convert this using 2
    exact hrdx.symm
  have hrr : ∀ r, ([] : List Reg64).contains r = false → reg st'.data r = reg st.data r :=
    fun r _ ↦ keep_reg hm hm' (hkr r (mem_allRegs r) rfl) (storeS_some r (mem_allRegs r))
  refine done47 hp fd (next_pc' b46_next hpc') hc' ((hrr .rax rfl).trans hrax)
    ((hrr .rcx rfl).trans hrcx) fun j hj ↦ ?_
  rcases Nat.lt_or_ge j t with hjt | hjt
  · exact wordKeep fd.g (o := 8 * t) (sz := 8) (lo := 0) (hi := 8) (by omega) (by omega)
      (by omega) hs (hO j hjt)
  · obtain rfl : j = t := by omega
    exact hx

omit [Host] in
theorem tailS_some : ∀ r ∈ allRegs, (tailS.reg r).isSome := by native_decide

omit [Host] in
theorem beq_self_reg (r : Reg64) : (r == r) = true := by cases r <;> rfl

omit [Host] in
theorem contains2 {x y r : Reg64} (h : [x, y].contains r = false) : r ≠ x ∧ r ≠ y := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp [beq_self_reg] at h

omit [Host] in
theorem contains1 {x r : Reg64} (h : [x].contains r = false) : r ≠ x := by
  rintro rfl; simp [beq_self_reg] at h

/-- **The last word** `t = width - 1`, from `b42`: zero (`b45`) or the row's (`b43`, `b44`), then
stored (`b46`) and returned. -/
theorem tail42 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {t : Nat}
    (hpc : st.pc = Host.addrOf (c + b42Offset)) (hb : Bd rows m0 P k st.data)
    (ht : t + 1 = rows.zeros + rows.row) (hrdi : reg st.data .rdi = BitVec.ofNat 64 t)
    (hr12 : reg st.data .r12 = off (reg m0 .rdx) (8 * t)) (hO : Out rows m0 k t st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : rows.zeros + rows.row ≤ 64 := fd.hW
  have g := fd.g
  refine exec_at (infix_of b42_in_code (by simp [b42]) hp) exit_b42 (wf0 g hb.cm.frame) nofun hpc
    (match_reg hb.cm.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hok, hrdi1⟩ := ok_b42
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hb.cm hm1 hok
  have hO1 : Out rows m0 k t st1.data := fun j hj ↦ by rw [hd1]; exact hO j hj
  have hcnd := pc_cond hpc1 (b := decide (t < rows.zeros)) (by
    show CmpOp.apply .ult .W64 (reg st.data .rdi) (reg st.data .r10) = _
    rw [hrdi, hb.r10]; exact ult_ofNat (by omega) (by omega))
  by_cases htz : t < rows.zeros
  · -- `b45`: zero.
    simp only [htz, decide_true, ↓reduceIte] at hcnd
    refine exec_at (infix_of b45_in_code (by simp [b45]) hp) exit_b45 (wf0 g hc1.frame) nofun
      (hcnd.trans (hp.label label_39_at)) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrdx2⟩ := ok_b45
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
    refine at46 hp fd (next_pc' b45_next hpc2) hc2 ((hr2 .rax rfl).trans ((hr1 .rax rfl).trans hb.rax))
      ((hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans hb.rcx)) ht
      ((hr2 .r12 rfl).trans ((hr1 .r12 rfl).trans hr12)) ?_ fun j hj ↦ by rw [hd2]; exact hO1 j hj
    rw [show reg st2.data .rdx = _ from hm2.regs .rdx _ hrdx2, leafWord_zero htz]
    rfl
  · simp only [htz, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnd
    have hz : rows.zeros ≤ t := by omega
    have hrdi1' : reg st1.data .rdi = BitVec.ofNat 64 (t - rows.zeros) := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdi1]
      show BinOp.apply .sub .W64 (reg st.data .rdi) (reg st.data .r10) = _
      rw [hrdi, hb.r10]; exact sub_ofNat hz (by omega)
    -- `b43`: the word within the row.
    refine exec_at (infix_of b43_in_code (by simp [b43]) hp) exit_b43 (wf0 g hc1.frame) nofun
      (next_pc' b42_next hcnd) (match_reg hc1.frame) fun st2 hm2 hpc2 => ?_
    obtain ⟨hok2, hrdi2⟩ := ok_b43
    obtain ⟨hc2, hd2, hr2⟩ := blkR g hc1 hm2 hok2
    have hsh : BinOp.apply .shl .W64 (reg st1.data .rdi) (BitVec.ofNat 64 3) =
        BitVec.ofNat 64 (8 * (t - rows.zeros)) := by
      rw [hrdi1']; exact shl3 (by omega)
    have hr9 : reg st1.data .r9 = BitVec.ofNat 64 (8 * rows.row) := (hr1 .r9 rfl).trans hb.r9
    have hcnd2 := pc_cond hpc2 (b := false) (by
      show (CmpOp.apply .ult .W64 (reg st1.data .r9)
          (BinOp.apply .shl .W64 (reg st1.data .rdi) (BitVec.ofNat 64 3)) ||
        CmpOp.apply .eq .W64 (reg st1.data .r9)
          (BinOp.apply .shl .W64 (reg st1.data .rdi) (BitVec.ofNat 64 3))) = _
      rw [hsh, hr9, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hcnd2
    have hrdi2' : reg st2.data .rdi = BitVec.ofNat 64 (8 * (t - rows.zeros)) := by
      rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ hrdi2]; exact hsh
    -- `b44`: the row's word.
    obtain ⟨hmw, hnww, hapw, -, hww⟩ := rowW fd hc2 (j := t - rows.zeros) (by omega)
    have hwf := wf1 g hc2.frame hmw hnww hapw
    have hst := fd.stop_eq
    have hsl : stop rows k ≤ rows.bytes.length := Nat.sub_le _ _
    have hll := fd.len_lt
    have hm : Match (frameEnv m0 st2.data 40 [(off P (start rows k + 8 * (t - rows.zeros)), 8)])
        tailS st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc2.frame.rsp_eval, trivial⟩ trivial trivial
        ⟨by
          show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .sub .W64
            (reg st2.data .r11) (reg st2.data .r9)) (reg st2.data .rdx)) (reg st2.data .rdi) =
            off P (start rows k + 8 * (t - rows.zeros)) + BitVec.ofInt 64 0
          rw [hrdi2', (hr2 .r11 rfl).trans ((hr1 .r11 rfl).trans hb.r11),
            (hr2 .r9 rfl).trans hr9, (hr2 .rdx rfl).trans ((hr1 .rdx rfl).trans hb.rdx),
            sub_ofNat (by omega) (by omega), add64, add64,
            show stop rows k - 8 * rows.row = start rows k by omega, off_sum]
          exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b44_in_code (by simp [b44]) hp) exit_b44 hwf nofun
      (next_pc' b43_next hcnd2) hm fun st3 hm3 hpc3 => ?_
    obtain ⟨hmid3, hmem3, hrdx3, hk3⟩ := ok_b44
    obtain ⟨hc3, hd3, hr3⟩ := blk (rs := [.rdx, .r11]) hc2 hwf hm hm3 hmid3 hmem3 tailS_some
      fun r hr h ↦ hk3 r hr (contains2 h).1 (contains2 h).2
    simp only [PcOk] at hpc3
    refine at46 hp fd (hpc3.trans (hp.label label_40_at)) hc3
      ((hr3 .rax rfl).trans ((hr2 .rax rfl).trans ((hr1 .rax rfl).trans hb.rax)))
      ((hr3 .rcx rfl).trans ((hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans hb.rcx))) ht
      ((hr3 .r12 rfl).trans ((hr2 .r12 rfl).trans ((hr1 .r12 rfl).trans hr12))) ?_
      fun j hj ↦ by rw [hd3, hd2, hd1]; exact hO j hj
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hrdx3, leafWord_row fd.hk fd.hlen hz (by omega)]
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
