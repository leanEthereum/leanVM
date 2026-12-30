module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Base

/-!
# `Rows::leaf` on x86-64: the found path's state, its last word and its return

Where position `k` is found (`Fd`): the leaf's words in the proof's bytes (`rowW`), the output's
chunks (`outW`). `fin45` returns; `tail41` writes the last word (`b41`, `b42`, `b44`) and
returns.
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.RowsLeaf
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 add_mul8 ofNat_neg lt_ofNat eq_ofNat keep_reg)

public section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

@[expose] public section

/-- The `k`-th leaf's first byte. -/
abbrev start (k : Nat) : Nat := rows.bytes.length - (k + 1) * (8 * rows.width)

/-- The `k`-th leaf's end. -/
abbrev stop (k : Nat) : Nat := rows.bytes.length - k * (8 * rows.width)

/-- **Position `k` found**, the bytes at `P`. -/
structure Fd (P : BitVec 64) (k : Nat) : Prop where
  g : Geo a q rows m0
  hk : k < rows.positions.size
  hn : rows.positions.size ≤ 223
  hW : rows.width ≤ 64
  hlen : rows.bytes.length = 8 * rows.width * rows.positions.size
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  hleaf : rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = some (rows.leafAt k)

/-- The output's first `i` words: the leaf's. -/
def Out (k i : Nat) (d : MachineData) : Prop :=
  ∀ j < i, NativeRustcVm.WordAt d.dmem (off (reg m0 .rdx) (8 * j)) (rows.leafWord k j)

end

variable {a q rows m0} {P : BitVec 64} {k : Nat}

theorem Fd.stop_eq (fd : Fd a q rows m0 P k) : stop rows k = start rows k + 8 * rows.width := by
  have := rowEnd_le fd.hk fd.hlen
  rw [Nat.add_mul] at this
  show rows.bytes.length - k * (8 * rows.width) =
    rows.bytes.length - (k + 1) * (8 * rows.width) + 8 * rows.width
  rw [Nat.add_mul]
  omega

theorem Fd.len_lt (fd : Fd a q rows m0 P k) : rows.bytes.length ≤ 114176 := by
  rw [fd.hlen]
  have : rows.width ≤ 64 := fd.hW
  calc 8 * rows.width * rows.positions.size ≤ 8 * 64 * 223 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) fd.hn
    _ = 114176 := rfl

/-- **The leaf's word `j`**: mapped, not wrapping, apart from the frame and the output, the proof's
bytes' word. -/
theorem rowW (fd : Fd a q rows m0 P k) {d : MachineData} (hc : Cm m0 d) {j : Nat}
    (hj : j < rows.width) :
    NativeRustcVm.Mapped d.dmem (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.NoWrap (off P (start rows k + 8 * j)) 8 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (stackBelow m0 24) 32 ∧
      NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (reg m0 .rdx) 512 ∧
      NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
        (rows.leafWord k j) := by
  have hst := fd.stop_eq
  have hkk := rowEnd_le fd.hk fd.hlen
  have hL : 0 < rows.bytes.length := by
    have : 8 * rows.width ≤ rows.bytes.length := le_trans (by rw [Nat.add_mul]; omega) hkk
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
  have h2 : NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (stackBelow m0 24) 32 := by
    have := fd.g.apA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have h1 : NativeRustcVm.Apart (off P (start rows k + 8 * j)) 8 (reg m0 .rdx) 512 := by
    have := fd.g.apOA
    unfold NativeRustcVm.Apart at this ⊢; omega
  have hw0 := wordAt_of_bytesAt fd.hB hle
  have hw : NativeRustcVm.WordAt d.dmem (off P (start rows k + 8 * j))
      (wordAt rows.bytes (start rows k + 8 * j)) := by
    have := keepB fd.g hc hnw h1 h2 (o := 0)
      (bs := NativeRustcVm.wordBytes (wordAt rows.bytes (start rows k + 8 * j)))
      (by rw [length_wordBytes]) (by rw [off_zero]; exact hw0)
    rwa [off_zero] at this
  refine ⟨mapped_of_word hw, hnw, h2, h1, ?_⟩
  rw [leafWord_row fd.hk fd.hlen hj]
  exact hw

/-- **The output's chunk** at `o`. -/
theorem outW (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {o sz : Nat}
    (hs : 0 < sz) (h : o + sz ≤ 512) :
    NativeRustcVm.Mapped d.dmem (off (reg m0 .rdx) o) sz ∧
      NativeRustcVm.NoWrap (off (reg m0 .rdx) o) sz ∧
      NativeRustcVm.Apart (off (reg m0 .rdx) o) sz (stackBelow m0 24) 32 := by
  have hnw : (reg m0 .rdx).toNat + 512 ≤ 2 ^ 64 := g.nwO
  have hx : (off (reg m0 .rdx) o).toNat = (reg m0 .rdx).toNat + o := toNat_off (by omega)
  refine ⟨mapped_off (Mapped.keeps g.mO hc.frame.kept) h, by unfold NativeRustcVm.NoWrap; omega,
    ?_⟩
  have := g.apO
  unfold NativeRustcVm.Apart at this ⊢; omega

/-- A leaf word apart from an output chunk. -/
theorem apart_row_out (g : Geo a q rows m0) {x : BitVec 64} {o sz : Nat} (hs : 0 < sz)
    (h : o + sz ≤ 512)
    (hx : NativeRustcVm.Apart x 8 (reg m0 .rdx) 512) :
    NativeRustcVm.Apart (off (reg m0 .rdx) o) sz x 8 := by
  have hnw : (reg m0 .rdx).toNat + 512 ≤ 2 ^ 64 := g.nwO
  have hx' : (off (reg m0 .rdx) o).toNat = (reg m0 .rdx).toNat + o := toNat_off (by omega)
  unfold NativeRustcVm.Apart at hx ⊢; omega

/-- **The leaf** is the output's words. -/
theorem out_full {d : MachineData} (hO : Out rows m0 k rows.width d) :
    NativeRustcVm.WordsAt d.dmem (reg m0 .rdx) (rows.leafAt k).toList :=
  wordsAt_iff.mpr fun j hj ↦ by
    rw [Array.length_toList, leafAt_size] at hj
    rw [Array.getElem_toList, leafAt_getElem]
    exact hO j hj

/-- The output's words below `i` kept by a block writing its word `i` or above. -/
theorem Out.keep (g : Geo a q rows m0) {d d' : MachineData} {i o j : Nat}
    (hO : Out rows m0 k i d) (hi : i ≤ j) (hj : 8 * j + 8 ≤ 512) (ho : o = 8 * j)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (Touch (off (reg m0 .rdx) o) 8 (fun t ↦ 0 ≤ t ∧ t < 8))) : Out rows m0 k i d' :=
  fun t ht ↦ wordKeep g (o := o) (sz := 8) (lo := 0) (hi := 8) (by omega) (by omega) (by omega) hs
    (hO t ht)

variable [Host] {c : Nat}

/-- A block's fall-through: the next block's start. -/
theorem next_pc' {st : MachineState} {x l y : Nat} (h : x + l = y)
    (hpc : st.pc = Host.addrOf (c + x + l)) : st.pc = Host.addrOf (c + y) := by
  rw [hpc, Nat.add_assoc, h]

/-! ## The return -/

/-- **`b45`**: the epilogue; RAX kept, RDX = RCX. -/
theorem fin45 (hp : Placed code c) (g : Geo a q rows m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b45Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax =
      (okWord (rows.leaf (UInt64.ofBitVec (reg m0 .rsi))).isSome).toBitVec)
    (hws : ∀ ws, rows.leaf (UInt64.ofBitVec (reg m0 .rsi)) = some ws →
      (reg st.data .rcx).toNat = ws.size ∧
        NativeRustcVm.WordsAt st.data.dmem (reg m0 .rdx) ws.toList) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hwf := wf0 g hc.frame
  refine exec_at (infix_of b45_in_code (by simp [b45]) hp) exit_b45 hwf nofun hpc
    (match_reg hc.frame) fun st' hm' hpc' => ?_
  obtain ⟨hepi, hmem, hrdx, hrax'⟩ := ok_b45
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

/-- **Found, the output written**: `b45` returns the leaf. -/
theorem done45 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b45Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 1)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 rows.width) (hO : Out rows m0 k rows.width st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st :=
  fin45 hp fd.g hpc hc (by rw [fd.hleaf, hrax]; rfl) fun ws hws ↦ by
    rw [fd.hleaf, Option.some.injEq] at hws
    subst hws
    refine ⟨?_, out_full hO⟩
    rw [hrcx, leafAt_size, toNat_ofNat_lt (by have : rows.width ≤ 64 := fd.hW; omega)]

omit [Host] in
theorem tailS_some : ∀ r ∈ allRegs, (tailS.reg r).isSome := by decide

omit [Host] in
theorem lastS_some : ∀ r ∈ allRegs, (lastS.reg r).isSome := by decide

omit [Host] in
theorem beq_self_reg (r : Reg64) : (r == r) = true := by cases r <;> rfl

omit [Host] in
theorem contains1 {x r : Reg64} (h : [x].contains r = false) : r ≠ x := by
  rintro rfl; simp [beq_self_reg] at h

/-- **The last word** `t = width - 1`, from `b41`: the leaf's word (`b42`) stored (`b44`), then the
return. -/
theorem tail41 (hp : Placed code c) (fd : Fd a q rows m0 P k) {st : MachineState} {t : Nat}
    (hpc : st.pc = Host.addrOf (c + b41Offset)) (hc : Cm m0 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 1)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 rows.width)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (8 * rows.width))
    (hr9 : reg st.data .r9 = P) (hrdx : reg st.data .rdx = BitVec.ofNat 64 (stop rows k))
    (ht : t + 1 = rows.width) (hrdi : reg st.data .rdi = off (reg m0 .rdx) (8 * t))
    (hr11 : reg st.data .r11 = BitVec.ofNat 64 t) (hO : Out rows m0 k t st.data) :
    Eventually (step1 Host.exe) (Goal rows m0) st := by
  have hW : rows.width ≤ 64 := fd.hW
  have g := fd.g
  have hll := fd.len_lt
  have hst := fd.stop_eq
  have hsl : stop rows k ≤ rows.bytes.length := Nat.sub_le _ _
  -- `b41`: the word's offset.
  refine exec_at (infix_of b41_in_code (by simp [b41]) hp) exit_b41 (wf0 g hc.frame) nofun hpc
    (match_reg hc.frame) fun st1 hm1 hpc1 => ?_
  obtain ⟨hok, hr111⟩ := ok_b41
  obtain ⟨hc1, hd1, hr1⟩ := blkR g hc hm1 hok
  have hcnd := pc_cond hpc1 (b := false) (by
    show (CmpOp.apply .ult .W64 (reg st.data .rsi)
        (BinOp.apply .shl .W64 (reg st.data .r11) (BitVec.ofNat 64 3)) ||
      CmpOp.apply .eq .W64 (reg st.data .rsi)
        (BinOp.apply .shl .W64 (reg st.data .r11) (BitVec.ofNat 64 3))) = _
    rw [hr11, shl3 (by omega), hrsi, ult_ofNat (by omega) (by omega),
      beq_ofNat (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnd
  have hr111' : reg st1.data .r11 = BitVec.ofNat 64 (8 * t) := by
    rw [show reg st1.data .r11 = _ from hm1.regs .r11 _ hr111]
    show BinOp.apply .shl .W64 (reg st.data .r11) (BitVec.ofNat 64 3) = _
    rw [hr11]; exact shl3 (by omega)
  -- `b42`: the leaf's word.
  obtain ⟨hmw, hnww, hapw, -, hww⟩ := rowW fd hc1 (j := t) (by omega)
  have hwf := wf1 g hc1.frame hmw hnww hapw
  have hm : Match (frameEnv m0 st1.data 24 [(off P (start rows k + 8 * t), 8)]) tailS st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .sub .W64
          (reg st1.data .rdx) (reg st1.data .rsi)) (reg st1.data .r9)) (reg st1.data .r11) =
          off P (start rows k + 8 * t) + BitVec.ofInt 64 0
        rw [hr111', (hr1 .rdx rfl).trans hrdx, (hr1 .rsi rfl).trans hrsi, (hr1 .r9 rfl).trans hr9,
          sub_ofNat (by omega) (by omega), add64, add64,
          show stop rows k - 8 * rows.width = start rows k by omega]
        simp only [off, BitVec.ofNat_add]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        ac_rfl, trivial⟩
  refine exec_at (infix_of b42_in_code (by simp [b42]) hp) exit_b42 hwf nofun
    (next_pc' b41_next hcnd) hm fun st2 hm2 hpc2 => ?_
  obtain ⟨hmid2, hmem2, hrdx2, hk2⟩ := ok_b42
  obtain ⟨hc2, hd2, hr2⟩ := blk (rs := [.rdx, .r9]) hc1 hwf hm hm2 hmid2 hmem2 tailS_some hk2
  have hrdx2' : reg st2.data .rdx = (rows.leafWord k t).toBitVec := by
    rw [show reg st2.data .rdx = _ from hm2.regs .rdx _ hrdx2]
    exact load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hww)
  simp only [PcOk] at hpc2
  -- `b44`: stored.
  have hrdi2 : reg st2.data .rdi = off (reg m0 .rdx) (8 * t) :=
    (hr2 .rdi rfl).trans ((hr1 .rdi rfl).trans hrdi)
  obtain ⟨hmo, hnw, hap⟩ := outW g hc2 (o := 8 * t) (sz := 8) (by omega) (by omega)
  have hwf3 := wf1 g hc2.frame hmo hnw hap
  have hm3 : Match (frameEnv m0 st2.data 24 [(off (reg m0 .rdx) (8 * t), 8)]) lastS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc2.frame.rsp_eval, known_ptr rfl hrdi2, trivial⟩ trivial
      trivial trivial
  refine exec_at (infix_of b44_in_code (by simp [b44]) hp) exit_b44 hwf3 nofun
    (hpc2.trans (hp.label label_39_at)) hm3 fun st3 hm3' hpc3 => ?_
  obtain ⟨⟨hmid, hws, hkr⟩, hw⟩ := ok_b44
  obtain ⟨hc3, hs⟩ := blkW hc2 hwf3 hm3' hmid (by omega) le_rfl hws
  have hx : NativeRustcVm.WordAt st3.data.dmem (off (reg m0 .rdx) (8 * t)) (rows.leafWord k t) := by
    have := wordAt_write hm3' (r := 1) (o := 0) rfl (by omega) fun i hi ↦ by
      rw [Nat.zero_add]; exact hw i hi
    rw [off_zero] at this
    convert this using 2
    exact hrdx2'.symm
  have hrr : ∀ r, ([] : List Reg64).contains r = false → reg st3.data r = reg st2.data r :=
    fun r _ ↦ keep_reg hm3 hm3' (hkr r (mem_allRegs r) rfl) (lastS_some r (mem_allRegs r))
  refine done45 hp fd (next_pc' b44_next hpc3) hc3
    ((hrr .rax rfl).trans ((hr2 .rax rfl).trans ((hr1 .rax rfl).trans hrax)))
    ((hrr .rcx rfl).trans ((hr2 .rcx rfl).trans ((hr1 .rcx rfl).trans hrcx))) fun j hj ↦ ?_
  rcases Nat.lt_or_ge j t with hjt | hjt
  · exact Out.keep g (i := t) (j := t) (fun j hj ↦ by rw [hd2, hd1]; exact hO j hj) le_rfl
      (by omega) rfl hs j hjt
  · obtain rfl : j = t := by omega
    exact hx

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
