module

public import ProverAsm.Commit.X64.StandardTablesSetup

/-!
# `standard`'s tables' loop: parts 1 and 2's set-ups

After part 0 (`D0`), `b82` goes to `b52` when the row has at most 8 entries past its first (part 1 and 2 empty),
else `b83` sets up part 1 and goes to its head at sum `0` (`H1`). After part 1 (`D1`), `b105` goes to `b53` when
the row has at most 16 (part 2 empty), else `b106` sets up part 2 and goes to its head (`H2`). Their values are of
`L = tL dim i < 63` or a pointer into the row plus such a value, as `b60`'s.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

public section

section
variable [Kraken.Labels] {env : Env} {L : Nat} {R : BitVec 64}

theorem e83_p (hL : L < 63) (h9 : 9 ≤ L) (h216 : env.load 0 216 8 = BitVec.ofNat 64 (c0 L))
    (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c1 L)) (h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900)
    (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8)
      (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 144 8)) (.lit 8))).eval env =
      R + BitVec.ofNat 64 (72 + 8 * q4 (c1 L)) := by
  simp only [Sym.eval, h216, h24, h144, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h216 h24 h144 h15
  revert L
  decide +kernel

theorem e83_q (hL : L < 63) (h9 : 9 ≤ L) (h24 : env.load 0 24 8 = BitVec.ofNat 64 (c1 L))
    (h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900) :
    (Sym.bin .and .W64 (.load 0 24 8) (.load 0 144 8)).eval env = BitVec.ofNat 64 (q4 (c1 L)) := by
  simp only [Sym.eval, h24, h144]
  clear h24 h144
  revert L
  decide +kernel

theorem e83_rbx (hL : L < 63) (h9 : 9 ≤ L) (h216 : env.load 0 216 8 = BitVec.ofNat 64 (c0 L))
    (hcx : env.regs .rcx = BitVec.ofNat 64 (min 16 L)) (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8)
      (.lit 8))) (.bin .shl .W32 (.bin .sub .W32 (.un .trunc .W32 (.reg .rcx)) (.load 0 216 8)) (.lit 3))).eval env =
      R + BitVec.ofNat 64 (8 + 8 * min 16 L) := by
  simp only [Sym.eval, h216, hcx, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h216 hcx h15
  revert L
  decide +kernel

theorem e83_r9 (hL : L < 63) (h9 : 9 ≤ L) (h216 : env.load 0 216 8 = BitVec.ofNat 64 (c0 L))
    (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 216 8) (.lit 8))).eval env =
      R + BitVec.ofNat 64 72 := by
  simp only [Sym.eval, h216, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h216 h15
  revert L
  decide +kernel

theorem e106_p (hL : L < 63) (h17 : 17 ≤ L) (h72 : env.load 0 72 8 = BitVec.ofNat 64 (min 16 L))
    (h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900) (hcx : env.regs .rcx = BitVec.ofNat 64 (c2 L))
    (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8)
      (.lit 8))) (.bin .mul .W64 (.bin .and .W64 (.load 0 144 8) (.reg .rcx)) (.lit 8))).eval env =
      R + BitVec.ofNat 64 (136 + 8 * q4 (c2 L)) := by
  simp only [Sym.eval, h72, h144, hcx, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h72 h144 hcx h15
  revert L
  decide +kernel

theorem e106_q (hL : L < 63) (h17 : 17 ≤ L) (h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900)
    (hcx : env.regs .rcx = BitVec.ofNat 64 (c2 L)) :
    (Sym.bin .and .W64 (.load 0 144 8) (.reg .rcx)).eval env = BitVec.ofNat 64 (q4 (c2 L)) := by
  simp only [Sym.eval, h144, hcx]
  clear h144 hcx
  revert L
  decide +kernel

theorem e106_rdi (hL : L < 63) (h17 : 17 ≤ L) (h72 : env.load 0 72 8 = BitVec.ofNat 64 (min 16 L))
    (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8) (.lit 8))).eval env =
      R + BitVec.ofNat 64 136 := by
  simp only [Sym.eval, h72, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h72 h15
  revert L
  decide +kernel

theorem e106_r13 (hL : L < 63) (h17 : 17 ≤ L) (h72 : env.load 0 72 8 = BitVec.ofNat 64 (min 16 L))
    (h13 : env.regs .r13 = BitVec.ofNat 64 (min 24 L)) (h15 : env.regs .r15 = R) :
    (Sym.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.load 0 72 8)
      (.lit 8))) (.bin .shl .W32 (.bin .sub .W32 (.reg .r13) (.load 0 72 8)) (.lit 3))).eval env =
      R + BitVec.ofNat 64 (136 + 8 * c2 L) := by
  simp only [Sym.eval, h72, h13, h15]
  simp only [ap_add, BitVec.add_assoc]
  congr 1
  clear h72 h13 h15
  revert L
  decide +kernel

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64} {i : Nat}

/-- **`b82`, `b83`**: after part 0, every part past it empty (`b52`, to the copy), or part 1's head at sum `0`. -/
theorem b82_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec Sc) {st : MachineState} (h : D0 k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (fun s => D2 k rt S σ0 dim m0 σ B P T i s ∨ H1 k rt S σ0 dim m0 σ B P T i 0 s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hL1 := h.hL
  have hL : tL dim i < 63 := by unfold tL; omega
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  set L := tL dim i with hLdef
  set R := rowP P dim i
  -- `b82`
  set ret := (Host.addrOf (k + b82Offset + b82.length)).toBitVec
  obtain ⟨hwf, hm0⟩ := gotEnv_ok c h.traj h.rsp (l := "memset") (by simp [runtimeSyms]) ret
  refine exec_at_ro (b82_in_code.trans hp.1 (by simp [b82])) u82.run hwf (fun _ h => by rw [u82_exit] at h; cases h)
    h.pc hm0 fun s1 hm1 hpc1 => ?_
  obtain ⟨-, hbx1, hcx1, hsp1, h131, hk1⟩ := u82_regs
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf u82_mem
  have hT1 := h.toTRow.same hd1 ((hm1.regs .rsp _ hsp1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm1.df
  have h168 : (gotEnv m0 st.data "memset" ret).load 0 168 8 = BitVec.ofNat 64 (dim - i) :=
    load_frame (o := 160) rfl h.rs.head
  have hreg1 : ∀ r ∈ [Reg64.rsi, .rbp, .r15], reg s1.data r = reg st.data r :=
    regs_sub fun r hr => hm1.regs r _ (hk1 r hr)
  have h15 : reg s1.data .r15 = R := (hreg1 .r15 (by simp)).trans h.r15
  rw [u82_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .ult .W64 (.load 0 168 8) (.lit 10)).eval (gotEnv m0 st.data "memset" ret) =
      decide (dim - i < 10) by
    show CmpOp.apply .ult .W64 ((gotEnv m0 st.data "memset" ret).load 0 168 8) (BitVec.ofNat 64 10) = _
    rw [h168, ult_ofNat (by omega) (by omega)]] at hpc1
  by_cases h10 : dim - i < 10
  · rw [decide_eq_true h10] at hpc1
    simp only [↓reduceIte] at hpc1
    refine (b52_ok hp c hSc hms (st := s1) { hT1 with
      buf := by rw [hd1]; exact h.buf
      rs := hd1 ▸ h.rs
      r15 := h15
      emp := by unfold tL at hLdef ⊢; omega } (hpc1.trans (hp.label label_45_at))
      (hm1.regs .rbx _ hbx1)).mono fun _ h => .inl h
  rw [decide_eq_false h10] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  have h9 : 9 ≤ L := by unfold tL at hLdef; omega
  have hc0 : c0 L = 8 := by unfold c0; omega
  have hcx : reg s1.data .rcx = BitVec.ofNat 64 (min 16 L) := (hm1.regs .rcx _ hcx1).trans (by
    show (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 ((gotEnv m0 st.data "memset" ret).load 0 168 8)
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 16) then BinOp.apply .add .W64
      ((gotEnv m0 st.data "memset" ret).load 0 168 8) (BitVec.ofNat 64 18446744073709551615)
      else BitVec.ofNat 64 16) = _
    rw [h168, ap_add, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega), ite_ult (by omega) (by omega)]
    exact congrArg _ (by unfold tL at hLdef; omega))
  have h13 : reg s1.data .r13 = BitVec.ofNat 64 L := (hm1.regs .r13 _ h131).trans (by
    show BinOp.apply .add .W64 ((gotEnv m0 st.data "memset" ret).load 0 168 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [h168, ap_add, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega)]
    exact congrArg _ (by unfold tL at hLdef; omega))
  -- `b83`
  have hwf2 := frame_wf c hT1.traj
  set env := frameEnv m0 s1.data
  have hps := hd1 ▸ h.ps
  have h216 : env.load 0 216 8 = BitVec.ofNat 64 (c0 L) := load_frame (o := 208) rfl hps.tail.tail.tail.tail.head
  have h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900 :=
    load_frame (o := 136) rfl hps.tail.tail.tail.tail.tail.head
  have hs1 := hd1 ▸ h.s1 h9
  have h24 : env.load 0 24 8 = BitVec.ofNat 64 (c1 L) := load_frame (o := 16) rfl hs1.head
  refine exec_at (b83_in_code.trans hp.1 (by simp [b83])) u83.run hwf2 (fun _ h => by rw [u83_exit] at h; cases h)
    (by rw [hpc1, Nat.add_assoc, b82_next]) (frame_match hT1.rsp) fun s2 hm2 hpc2 => ?_
  have hm2' : Match env u83.out s2.data := hm2
  have hrsp2 : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ u83_regs.2.2.2.2.2.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hrs1 : Slots s1.data.dmem m0 rsOffs (rsVals dim i) := hd1 ▸ h.rs
  obtain ⟨hT2, hs2⟩ := hT1.frame c hm2' hwf2.toWFRo rfl rfl hrsp2 hm2.df (by rw [u83_mem]; decide)
    (by rw [u83_mem]; decide)
  have kw : ∀ {o v x}, o + 8 ≤ 440 → (∀ j < 8, findWrite 0 (8 + o + j) u83.out.mem = some (v, j)) →
      v.eval env = x → W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun ho hw hv => W_write0 hm2' rfl (by omega) hw hv
  have kk : ∀ {o x}, W s1.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      (decide (o + 8 ≤ 6640) && u83.out.mem.all (fun w => w.r == 0 &&
        (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true →
      W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun hx hos => W_keep_block hm2' hwf2.toWFRo rfl hnw hx hos
  obtain ⟨hax2, hbx2, hcx2, hdx2, hdi2, hsp2, h92, h142, hk2⟩ := u83_regs
  have hreg2 : ∀ r ∈ [Reg64.rsi, .rbp, .r15], reg s2.data r = reg s1.data r :=
    regs_sub fun r hr => hm2.regs r _ (hk2 r hr)
  have he15 : env.regs .r15 = R := h15
  rw [u83_exit] at hpc2
  exact .done _ (.inr { hT2 with
    pc := hpc2.trans (hp.label label_69_at)
    buf := (hd1 ▸ h.buf : Buf s1.data.dmem m0 dim i 256).keep hs2 fun v hv => low_out c (by omega) (by omega)
    rs := Slots.keep_block hm2' hwf2.toWFRo rfl hnw hrs1 (by rw [u83_mem]; decide)
    ps := fun p hp' => by
      simp only [p1Offs, p1Vals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact kk (o := 16) hs1.head (by rw [u83_mem]; decide)
      · exact kk (o := 176) hs1.tail.head (by rw [u83_mem]; decide)
      · exact kw (o := 24) (by omega) (by rw [u83_mem]; decide) (e83_p hL h9 h216 h24 h144 he15)
      · exact kw (o := 32) (by omega) (by rw [u83_mem]; decide) (e83_q hL h9 h24 h144)
      · exact kw (o := 72) (v := .reg .r13) (by omega) (by rw [u83_mem]; decide) h13
      · exact kw (o := 64) (v := .reg .rcx) (by omega) (by rw [u83_mem]; decide) hcx
      · exact kk (hps.get (by simp [p0Offs, p0Vals])) (by rw [u83_mem]; decide)
    s2 := fun h17 => Slots.keep_block hm2' hwf2.toWFRo rfl hnw (hd1 ▸ h.s2 h17 : Slots s1.data.dmem m0 _ _)
      (by rw [u83_mem]; decide)
    hL := h9
    xlt := by omega
    rcx := hm2.regs .rcx _ hcx2
    rdi := hm2.regs .rdi _ hdi2
    rbx := (hm2.regs .rbx _ hbx2).trans (e83_rbx hL h9 h216 hcx he15)
    rsi := by
      rw [hreg2 .rsi (by simp), hreg1 .rsi (by simp), h.rsi, hc0]
    rbp := by rw [hreg2 .rbp (by simp), hreg1 .rbp (by simp), h.rbp h9]
    r9 := (hm2.regs .r9 _ h92).trans (e83_r9 hL h9 h216 he15)
    r15 := (hreg2 .r15 (by simp)).trans h15
    mm11 := fun j hj => by
      rw [lane_lit hm2 u83_vregs.1 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 400) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 408) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 416) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 424) rfl (hT1.sl.get (by simp [trOffs, trVals]))
    mm12 := fun j hj => by
      rw [lane_lit hm2 u83_vregs.2 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 368) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 376) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 384) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 392) rfl (hT1.sl.get (by simp [trOffs, trVals])) })

/-- **`b105`, `b106`**: after part 1, part 2 empty (`b53`, to the copy), or part 2's head at sum `0`. -/
theorem b105_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec Sc) {st : MachineState} (h : D1 k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (fun s => D2 k rt S σ0 dim m0 σ B P T i s ∨ H2 k rt S σ0 dim m0 σ B P T i 0 s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hL9 := h.hL
  have hL : tL dim i < 63 := by unfold tL; omega
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  set L := tL dim i with hLdef
  set R := rowP P dim i
  -- `b105`
  set ret := (Host.addrOf (k + b105Offset + b105.length)).toBitVec
  obtain ⟨hwf, hm0⟩ := gotEnv_ok c h.traj h.rsp (l := "memset") (by simp [runtimeSyms]) ret
  refine exec_at_ro (b105_in_code.trans hp.1 (by simp [b105])) u105.run hwf
    (fun _ h => by rw [u105_exit] at h; cases h) h.pc hm0 fun s1 hm1 hpc1 => ?_
  obtain ⟨-, hbx1, hcx1, hsp1, h131, hk1⟩ := u105_regs
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf u105_mem
  have hT1 := h.toTRow.same hd1 ((hm1.regs .rsp _ hsp1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm1.df
  have h168 : (gotEnv m0 st.data "memset" ret).load 0 168 8 = BitVec.ofNat 64 (dim - i) :=
    load_frame (o := 160) rfl h.rs.head
  have h15 : reg s1.data .r15 = R := (hm1.regs .r15 _ (hk1 .r15 (by simp))).trans h.r15
  rw [u105_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .ult .W64 (.load 0 168 8) (.lit 18)).eval (gotEnv m0 st.data "memset" ret) =
      decide (dim - i < 18) by
    show CmpOp.apply .ult .W64 ((gotEnv m0 st.data "memset" ret).load 0 168 8) (BitVec.ofNat 64 18) = _
    rw [h168, ult_ofNat (by omega) (by omega)]] at hpc1
  by_cases h18 : dim - i < 18
  · rw [decide_eq_true h18] at hpc1
    simp only [↓reduceIte] at hpc1
    refine (b53_ok hp c hSc hms (st := s1) { hT1 with
      buf := by rw [hd1]; exact h.buf
      rs := hd1 ▸ h.rs
      r15 := h15
      emp := by unfold tL at hLdef ⊢; omega } (hpc1.trans (hp.label label_46_at))
      (hm1.regs .rbx _ hbx1)).mono fun _ h => .inl h
  rw [decide_eq_false h18] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  have h17 : 17 ≤ L := by unfold tL at hLdef; omega
  have hs2 := h.s2 h17
  have hcx : reg s1.data .rcx = BitVec.ofNat 64 (c2 L) :=
    (hm1.regs .rcx _ hcx1).trans (load_frame (o := 48) rfl hs2.head)
  have h13 : reg s1.data .r13 = BitVec.ofNat 64 (min 24 L) := (hm1.regs .r13 _ h131).trans (by
    show (if !CmpOp.apply .ult .W64 ((gotEnv m0 st.data "memset" ret).load 0 80 8) (BitVec.ofNat 64 24)
      then BitVec.ofNat 64 24 else (gotEnv m0 st.data "memset" ret).load 0 80 8) = _
    rw [load_frame (o := 72) rfl h.ps.tail.tail.tail.tail.head, ite_nult (by omega) (by omega)])
  -- `b106`
  have hwf2 := frame_wf c hT1.traj
  set env := frameEnv m0 s1.data
  have hps : Slots s1.data.dmem m0 p1Offs (p1Vals P dim i) := hd1 ▸ h.ps
  have hrs1 : Slots s1.data.dmem m0 rsOffs (rsVals dim i) := hd1 ▸ h.rs
  have hs2' : Slots s1.data.dmem m0 s2Offs (s2Vals P dim i) := hd1 ▸ hs2
  have h72 : env.load 0 72 8 = BitVec.ofNat 64 (min 16 L) := load_frame (o := 64) rfl hps.tail.tail.tail.tail.tail.head
  have h144 : env.load 0 144 8 = BitVec.ofNat 64 4611686018427387900 :=
    load_frame (o := 136) rfl hps.tail.tail.tail.tail.tail.tail.head
  refine exec_at (b106_in_code.trans hp.1 (by simp [b106])) u106.run hwf2
    (fun _ h => by rw [u106_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b105_next]) (frame_match hT1.rsp)
    fun s2 hm2 hpc2 => ?_
  have hm2' : Match env u106.out s2.data := hm2
  obtain ⟨-, hcx2, -, hsi2, hdi2, hsp2, hbp2, -, h102, h122, h132, hk2⟩ := u106_regs
  have hrsp2 : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ hsp2).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hT2, hs2⟩ := hT1.frame c hm2' hwf2.toWFRo rfl rfl hrsp2 hm2.df (by rw [u106_mem]; decide)
    (by rw [u106_mem]; decide)
  have kk : ∀ {o x}, W s1.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      (decide (o + 8 ≤ 6640) && u106.out.mem.all (fun w => w.r == 0 &&
        (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true →
      W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun hx hos => W_keep_block hm2' hwf2.toWFRo rfl hnw hx hos
  have he15 : env.regs .r15 = R := h15
  have hecx : env.regs .rcx = BitVec.ofNat 64 (c2 L) := hcx
  rw [u106_exit] at hpc2
  exact .done _ (.inr { hT2 with
    pc := hpc2.trans (hp.label label_86_at)
    buf := (hd1 ▸ h.buf : Buf s1.data.dmem m0 dim i 512).keep hs2 fun v hv => low_out c (by omega) (by omega)
    rs := Slots.keep_block hm2' hwf2.toWFRo rfl hnw hrs1 (by rw [u106_mem]; decide)
    ps := fun p hp' => by
      simp only [p2Offs, p2Vals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact kk (o := 48) hs2'.head (by rw [u106_mem]; decide)
      · exact kk (o := 112) hs2'.tail.head (by rw [u106_mem]; decide)
      · exact W_write0 hm2' rfl (o := 32) (by omega) (by rw [u106_mem]; decide) (e106_p hL h17 h72 h144 hecx he15)
    s2 := Slots.keep_block hm2' hwf2.toWFRo rfl hnw hs2' (by rw [u106_mem]; decide)
    hL := h17
    xlt := by omega
    rcx := hm2.regs .rcx _ hcx2
    rbp := hm2.regs .rbp _ hbp2
    r10 := (hm2.regs .r10 _ h102).trans (e106_q hL h17 h144 hecx)
    rdi := (hm2.regs .rdi _ hdi2).trans (e106_rdi hL h17 h72 he15)
    r13 := (hm2.regs .r13 _ h132).trans (e106_r13 hL h17 h72 h13 he15)
    r12 := (hm2.regs .r12 _ h122).trans (load_frame (o := 168) rfl hrs1.tail.head)
    rsi := (hm2.regs .rsi _ hsi2).trans (by
      show frameLo m0 + BitVec.ofInt 64 448 = _; rw [fbase_eq, addr_add]; rfl)
    r15 := (hm2.regs .r15 _ (hk2 .r15 (by simp))).trans h15
    mm11 := fun j hj => by
      rw [lane_lit hm2 u106_vregs.1 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 400) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 408) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 416) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 424) rfl (hT1.sl.get (by simp [trOffs, trVals]))
    mm12 := fun j hj => by
      rw [lane_lit hm2 u106_vregs.2 (by omega)]
      match j, hj with
      | 0, _ => exact load_frame (o := 368) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 1, _ => exact load_frame (o := 376) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 2, _ => exact load_frame (o := 384) rfl (hT1.sl.get (by simp [trOffs, trVals]))
      | 3, _ => exact load_frame (o := 392) rfl (hT1.sl.get (by simp [trOffs, trVals])) })

end

end

end ProverAsm.Commit.X64.Standard
