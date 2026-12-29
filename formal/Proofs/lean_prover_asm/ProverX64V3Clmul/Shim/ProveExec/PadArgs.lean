module

public import ProverX64V3Clmul.Shim.ProveExec.LibArgs
public import ProverAsm.Commit.X64.Absorb.Div
public import Elf.X64.Sym.Cfg.Div
import ProverAsm.Heavy

/-!
# One chunk of the padding: `memset`'s arguments (x86-64)

`cpu::prove_execution`, directives 1186 to 1225, in the loop that zeroes a slice in chunks of 65,536 words. The code reads the slice (its pointer, chunk size and
length) through R14, divides the length by the chunk size (64-bit at 1198, or 32-bit at 1207 for small operands), compares the task index with the number of
chunks, and prepares the call of `memset` through RBP. `PadS` is what each block keeps. With the task inside the slice no block leaves this path. The walk
writes no memory.

`pad_head`, `pad_div`, `pad_args`: the three parts. The state at 1186 is a hypothesis.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym.Cfg (placed_infix)
open ProverX64V3Clmul.Shim.Drop (wf_of_list loadW and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)
open ProverAsm.Commit.X64.Absorb (shl3_apply shr_or_eq_zero div64_apply div32_apply trunc32_apply low32_ne ofNat_ne)

@[expose] public section

/-! ## The blocks -/

/-- The chunk count's test (`cmpq $1, %rdx; sbbq $-1, %rax; cmpq %rax, %r15; jae`). -/
abbrev jaeC : SBool :=
  .not (.cmp .ult .W64 (.reg .r15) (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))))

/-- The chunk's length: the smaller of what is left and the chunk size. -/
abbrev minS : Sym := .ite (.cmp .ult .W64 (.reg .rsi) (.reg .rcx)) (.reg .rsi) (.reg .rcx)

/-- The loop's registers and the callee-saved ones, which no block writes. -/
abbrev padSaved : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- What every block of the walk keeps from `1196` on. -/
abbrev padRegs : List Reg64 := [.rsp, .rbp, .r15, .r8, .rcx, .rsi] ++ padSaved

theorem pad1186 : Runs (sl peCode 1186 5)
    (init [8, 8] [] [] [] [(.bin .add .W64 (.reg .r14) (.lit 8), 0, 0), (.bin .add .W64 (.load 0 0 8) (.lit 8), 1, 0)])
    fun S' x => x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)) ".LCpuProveExecution_1200" ∧
      S'.mem = [] ∧ Keeps ([.rsp, .rbp, .r15] ++ padSaved) S' ∧ S'.reg .r8 = some (.load 0 0 8) ∧ S'.reg .rcx = some (.load 1 0 8) := by
  decide +kernel

theorem pad1191 : Runs (sl peCode 1191 5) (init [8] [] [] [] [(.bin .add .W64 (.reg .r8) (.lit 16), 0, 0)])
    fun S' x => x = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 0 0 8) (.reg .rcx)) (.lit 32)) (.lit 0))
        ".LCpuProveExecution_196" ∧
      S'.mem = [] ∧ Keeps ([.rsp, .rbp, .r15, .r8, .rcx] ++ padSaved) S' ∧ S'.reg .rsi = some (.load 0 0 8) := by
  decide +kernel

theorem pad1196 : Runs (sl peCode 1196 2) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧ Keeps padRegs S' ∧
    S'.reg .rax = some (.reg .rsi) ∧ S'.reg .rdx = some (.lit 0) := by
  decide +kernel

theorem pad1199 : Runs (sl peCode 1199 4) (init []) fun S' x => x = .cond jaeC ".LCpuProveExecution_192" ∧ S'.mem = [] ∧
    Keeps padRegs S' := by
  decide +kernel

theorem pad1203 : Runs (sl peCode 1203 1) (init []) fun S' x => x = .jump ".LCpuProveExecution_197" ∧ S'.mem = [] ∧
    Keeps padRegs S' := by
  decide +kernel

theorem pad1204 : Runs (sl peCode 1204 3) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧ Keeps padRegs S' ∧
    S'.reg .rax = some (.un .trunc .W32 (.reg .rsi)) ∧ S'.reg .rdx = some (.lit 0) := by
  decide +kernel

theorem pad1208 : Runs (sl peCode 1208 4) (init []) fun S' x => x = .cond jaeC ".LCpuProveExecution_192" ∧ S'.mem = [] ∧
    Keeps padRegs S' := by
  decide +kernel

theorem pad1212 : Runs (sl peCode 1212 5) (init []) fun S' x =>
    x = .cond (.cmp .eq .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.reg .r15))) ".LCpuProveExecution_192" ∧
      S'.mem = [] ∧ Keeps ([.rsp, .rbp, .r8, .rcx] ++ padSaved) S' ∧
      S'.reg .rsi = some (.bin .sub .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.reg .r15))) ∧
      S'.reg .rdi = some (.bin .mul .W64 (.reg .rcx) (.reg .r15)) := by
  decide +kernel

theorem pad1217 : Runs (sl peCode 1217 8) (init [8] [] [] [] [(.reg .r8, 0, 0)]) fun S' x => x = .fall ∧ S'.mem = [] ∧
    Keeps ([.rsp, .rbp] ++ padSaved) S' ∧ S'.reg .rdx = some (.bin .shl .W64 minS (.lit 3)) ∧ S'.reg .rsi = some (.lit 0) ∧
    S'.reg .rdi = some (.bin .add .W64 (.load 0 0 8) (.bin .shl .W64 (.reg .rdi) (.lit 3))) := by
  decide +kernel

theorem memset_ok : callOk peCode 1225 (regS .rbp "memset") "memset" = true := by decide +kernel

theorem pad_code : peCode[1186]? = some (.label ".LCpuProveExecution_193") ∧ peCode[1198]? = some (divDir .W64 .rcx) ∧ peCode[1207]? = some (divDir .W32 .rcx) ∧
    peCode[1204]? = some (.label ".LCpuProveExecution_196") ∧
    peCode[1212]? = some (.label ".LCpuProveExecution_197") ∧ 1300 ≤ peCode.length := by
  decide +kernel

/-! ## The values -/

/-- The task is one of the chunks, so the count's test does not leave the path. -/
theorem jae_false [Kraken.Labels] {env : Env} {t q r : Nat} (ha : env.regs .rax = BitVec.ofNat 64 q)
    (hd : env.regs .rdx = BitVec.ofNat 64 r) (ht : env.regs .r15 = BitVec.ofNat 64 t) (hq : q + 1 < 2 ^ 64)
    (hr : r < 2 ^ 64) (h : t < q + if r = 0 then 0 else 1) : jaeC.eval env = false := by
  have ht' : t < 2 ^ 64 := by split at h <;> omega
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, ha, hd, ht]
  rw [Bool.not_eq_false', BitVec.ult_eq_decide, decide_eq_true_iff]
  by_cases h0 : r = 0
  · subst h0
    have : (BitVec.ofNat 64 0).ult (BitVec.ofNat 64 1) = true := by decide
    simp only [this, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at h ⊢
    omega
  · have : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 1) = false := by
      rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
      simp only [decide_eq_false_iff_not]
      omega
    simp only [this, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, h0] at h ⊢
    omega

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

theorem sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem min_eval [Kraken.Labels] {env : Env} {a w : Nat} (hs : env.regs .rsi = BitVec.ofNat 64 a)
    (hc : env.regs .rcx = BitVec.ofNat 64 w) (ha : a < 2 ^ 64) (hw : w < 2 ^ 64) :
    minS.eval env = BitVec.ofNat 64 (min w a) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hs, hc, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hw, decide_eq_true_eq]
  by_cases h : a < w
  · rw [ite_eq_left h, Nat.min_eq_right (by omega)]
  · rw [ite_eq_right h, Nat.min_eq_left (by omega)]

/-! ## Words of the frame -/

section
variable {m : MachineData}

theorem word_noWrap (h16 : (rspOf m).toNat % 16 = 0) {o : Nat} (ho : o % 8 = 0) :
    NoWrap (rspOf m + BitVec.ofNat 64 o) 8 := by
  unfold NoWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem word_apart {o o' : Nat} (ho : o % 8 = 0) (ho' : o' % 8 = 0) (hne : o ≠ o')
    (hl : o < 4096) (hl' : o' < 4096) : Apart (rspOf m + BitVec.ofNat 64 o) 8 (rspOf m + BitVec.ofNat 64 o') 8 := by
  unfold Apart
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The load of a region that is one word. -/
theorem load_word {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret b : BitVec 64} {r v : Nat}
    [Kraken.Labels] (h : rs[r]? = some (b, 8)) (hw : ProverAsm.Runtime.WordAt m.dmem b 8 v) :
    (Env.ofMachine m rs vars ret).load r 0 8 = BitVec.ofNat 64 v := by
  rw [loadW, Env.base_ofMachine m rs vars ret h]
  show BitVec.ofNat 64 (wordOf m.dmem (b + 0#64) 8) = _
  rw [BitVec.add_zero, hw.2]

end

/-! ## The walk -/

/-- **The walk's state** from `1196` on: memory and RSP as at the start `m0`, `memset`'s address in RBP, the task `t` in
R15, the slice's address in R8, the chunk size in RCX and the length `n` in RSI. -/
structure PadS [Kraken.Labels] (m0 : MachineData) (n t : Nat) (d : MachineData) : Prop where
  mem : d.dmem = m0.dmem
  df : d.df = false
  rsp : d.regs.get64 .rsp = rspOf m0
  rbp : d.regs.get64 .rbp = (Kraken.label! "memset").toBitVec
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 t
  r8 : d.regs.get64 .r8 = rspOf m0 + 1344#64
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 65536
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 n
  saved : ∀ r ∈ padSaved, d.regs.get64 r = m0.regs.get64 r

theorem PadS.keep [Kraken.Labels] {m0 d d' : MachineData} {n t : Nat} (h : PadS m0 n t d) (hm : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hr : ∀ r ∈ padRegs, d'.regs.get64 r = d.regs.get64 r) : PadS m0 n t d' where
  mem := hm.trans h.mem
  df := hdf.trans h.df
  rsp := (hr .rsp (by simp)).trans h.rsp
  rbp := (hr .rbp (by simp)).trans h.rbp
  r15 := (hr .r15 (by simp)).trans h.r15
  r8 := (hr .r8 (by simp)).trans h.r8
  rcx := (hr .rcx (by simp)).trans h.rcx
  rsi := (hr .rsi (by simp)).trans h.rsi
  saved := fun r hs => (hr r (List.mem_append_right _ hs)).trans (h.saved r hs)

section
variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {st : MachineState} {m0 : MachineData} {n t : Nat}

/-- **A block without writes that is no call.** -/
theorem blk (hp : NativeRustcX64.Placed peCode k) {i c : Nat} {S0 S' : SState} {x : Exit}
    (hx : exec (sl peCode i c) S0 = some (S', x)) (hi : i + c ≤ 1300) (hc : 0 < c) (hnc : ∀ l, x ≠ .call l)
    {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} (hwf : (Env.ofMachine st.data rs vars 0).WF)
    (hm : Match (Env.ofMachine st.data rs vars 0) S0 st.data) (hmem : S'.mem = [])
    (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : ∀ st', Match (Env.ofMachine st.data rs vars 0) S' st'.data → st'.data.dmem = st.data.dmem →
      st'.data.df = st.data.df → PcOk (Env.ofMachine st.data rs vars 0) x (Host.addrOf (k + (i + c))) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hl := pad_code.2.2.2.2.2
  refine exec_at (sl_in hp (by omega) hc) hx hwf (fun l h => absurd h (hnc l)) hpc hm fun st' hm' hpc' => ?_
  rw [sl_len (by omega), Nat.add_assoc] at hpc'
  exact cont st' hm' (hm'.dmem_eq hwf hmem) hm'.df hpc'

/-- A block that reads registers alone keeps `PadS`. -/
theorem blk0 (hp : NativeRustcX64.Placed peCode k) {i c : Nat} {S' : SState} {x : Exit}
    (hx : exec (sl peCode i c) (init []) = some (S', x)) (hi : i + c ≤ 1300) (hc : 0 < c) (hnc : ∀ l, x ≠ .call l)
    (hmem : S'.mem = []) (hk : Keeps padRegs S') (hpc : st.pc = Host.addrOf (k + i)) (I : PadS m0 n t st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', PadS m0 n t st'.data → Match (Env.ofMachine st.data [] (fun _ => 0) 0) S' st'.data →
      PcOk (Env.ofMachine st.data [] (fun _ => 0) 0) x (Host.addrOf (k + (i + c))) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  blk hp hx hi hc hnc (Env.wf_nil _ _ _) (match_nil _ _) hmem hpc fun st' hm' hd hdf hpc' =>
    cont st' (I.keep hd hdf fun r hr => hm'.regs _ _ (hk r hr)) hm' hpc'

/-- The quotient and the remainder of a division, as the environment's variables `0` and `1`. -/
abbrev qr (q r : BitVec 64) : Nat → BitVec 64 := fun j => if j = 0 then q else r

/-- **A division by the chunk size** keeps `PadS`. -/
theorem div_step (hp : NativeRustcX64.Placed peCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {i : Nat}
    (hi : peCode[i]? = some (divDir w .rcx)) (hpc : st.pc = Host.addrOf (k + i)) (I : PadS m0 n t st.data)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0) (hne : low w (BitVec.ofNat 64 65536) ≠ 0) {q r : BitVec 64}
    (hq : udivW w (st.data.regs.get64 .rax) (BitVec.ofNat 64 65536) = q)
    (hr : umodW w (st.data.regs.get64 .rax) (BitVec.ofNat 64 65536) = r) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + i + 1) ∧ PadS m0 n t s.data ∧
      s.data.regs.get64 .rax = q ∧ s.data.regs.get64 .rdx = r) st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  have hm : Match (Env.ofMachine m [] (qr q r) 0) (init []) m :=
    match_ofMachine trivial trivial trivial trivial trivial
  refine (step_div hw (placed_infix hp hi) hm (by rw [hdx]; rcases hw with rfl | rfl <;> rfl) (by rw [I.rcx]; exact hne)
    (i := 0) (j := 1) (by rw [I.rcx, hq]; rfl) (by rw [I.rcx, hr]; rfl)).mono fun s ⟨h1, h2⟩ => ?_
  have hk : Keeps padRegs (afterDiv 0 1 (init [])) := by decide
  exact ⟨h1, I.keep (h2.dmem_eq (Env.wf_nil _ _ _) rfl) h2.df fun r hr => h2.regs _ _ (hk r hr),
    h2.regs .rax (.var 0) rfl, h2.regs .rdx (.var 1) rfl⟩

/-- `1186` to the choice of the division: the slice read through R14. -/
theorem pad_head (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1186))
    (h16 : (rspOf st.data).toNat % 16 = 0) (hdf : st.data.df = false)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536)
    (hn : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n) (hn' : n < 2 ^ 64)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 1344#64).toNat)
    (h14 : reg st.data .r14 = rspOf st.data + 2192#64) (h15 : reg st.data .r15 = BitVec.ofNat 64 t)
    (hbp : reg st.data .rbp = addrOf "memset") :
    Eventually (step1 Host.exe) (fun s => PadS st.data n t s.data ∧
      (s.pc = Host.addrOf (k + 1196) ∨ n < 2 ^ 32 ∧ s.pc = Host.addrOf (k + 1204))) st := by
  have l0 : ∀ {vars ret}, (Env.ofMachine st.data [(rspOf st.data + 2200#64, 8), (rspOf st.data + 1352#64, 8)] vars
      ret).load 0 0 8 = rspOf st.data + 1344#64 := fun {_ _} =>
    (load_word rfl hs).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have l1 : ∀ {vars ret}, (Env.ofMachine st.data [(rspOf st.data + 2200#64, 8), (rspOf st.data + 1352#64, 8)] vars
      ret).load 1 0 8 = BitVec.ofNat 64 65536 := fun {_ _} => load_word rfl hw
  obtain ⟨S1, x1, hx1, rfl, hm1, hk1, h8, hcx⟩ := pad1186
  refine blk (st := st) (vars := fun _ => 0) (rs := [(rspOf st.data + 2200#64, 8), (rspOf st.data + 1352#64, 8)]) hp hx1
    (by decide) (by decide) nofun (wf_of_list (fun x hx => ?_) (List.pairwise_pair.mpr
      (word_apart (by decide) (by decide) (by decide) (by decide) (by decide))))
    (match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩) hm1 hpc
    fun s1 M1 hd1 hdf1 hpc1 => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hs.1, word_noWrap h16 (by decide)⟩
    · exact ⟨hw.1, word_noWrap h16 (by decide)⟩
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = rspOf st.data + 2192#64 from h14, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l0, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have r8 : s1.data.regs.get64 .r8 = rspOf st.data + 1344#64 := (M1.regs _ _ h8).trans l0
  have rcx : s1.data.regs.get64 .rcx = BitVec.ofNat 64 65536 := (M1.regs _ _ hcx).trans l1
  have kp : ∀ r ∈ [Reg64.rsp, .rbp, .r15] ++ padSaved, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    M1.regs _ _ (hk1 r hr)
  have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval (Env.ofMachine st.data
      [(rspOf st.data + 2200#64, 8), (rspOf st.data + 1352#64, 8)] (fun _ => 0) 0) = false := by
    simp only [SBool.eval, Sym.eval]
    rw [l1]
    decide
  simp only [PcOk, hc1, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `1191`: the length
  have l2 : ∀ {vars ret}, (Env.ofMachine s1.data [(rspOf st.data + 1360#64, 8)] vars ret).load 0 0 8 =
      BitVec.ofNat 64 n := fun {_ _} => load_word rfl (by rw [hd1]; exact hn)
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2, hsi⟩ := pad1191
  refine blk (st := s1) (vars := fun _ => 0) (rs := [(rspOf st.data + 1360#64, 8)]) hp hx2 (by decide) (by decide) nofun
    (wf_of_list (fun x hx => ?_) (List.pairwise_singleton _ _))
    (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩) hm2 hpc1 fun s2 M2 hd2 hdf2 hpc2 => ?_
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨by rw [hd1]; exact hn.1, word_noWrap h16 (by decide)⟩
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [r8, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have kq : ∀ r ∈ [Reg64.rsp, .rbp, .r15, .r8, .rcx] ++ padSaved, s2.data.regs.get64 r = s1.data.regs.get64 r := fun r hr =>
    M2.regs _ _ (hk2 r hr)
  have hc2 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 0 0 8) (.reg .rcx)) (.lit 32)) (.lit 0)).eval
      (Env.ofMachine s1.data [(rspOf st.data + 1360#64, 8)] (fun _ => 0) 0) =
        decide (n < 2 ^ 32 ∧ 65536 < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [l2, rcx]
    exact shr_or_eq_zero hn' (by decide)
  have I : PadS st.data n t s2.data :=
    { mem := hd2.trans hd1
      df := hdf2.trans (hdf1.trans hdf)
      rsp := (kq .rsp (by simp)).trans (kp .rsp (by simp))
      rbp := ((kq .rbp (by simp)).trans (kp .rbp (by simp))).trans hbp
      r15 := ((kq .r15 (by simp)).trans (kp .r15 (by simp))).trans h15
      r8 := (kq .r8 (by simp)).trans r8
      rcx := (kq .rcx (by simp)).trans rcx
      rsi := (M2.regs _ _ hsi).trans l2
      saved := fun r hr => (kq r (List.mem_append_right _ hr)).trans (kp r (List.mem_append_right _ hr)) }
  refine .done _ ⟨I, ?_⟩
  simp only [PcOk, hc2] at hpc2
  by_cases h : n < 2 ^ 32
  · rw [ite_eq_left (decide_eq_true ⟨h, by decide⟩)] at hpc2
    exact .inr ⟨h, hpc2.trans (hp.label pad_code.2.2.2.1)⟩
  · rw [ite_eq_right fun h' => h (decide_eq_true_iff.mp h').1] at hpc2
    exact .inl hpc2

omit [Host] in
/-- The task's index is below the number of chunks, as the code rounds it up. -/
theorem task_lt (h : 65536 * t < n) : t < n / 65536 + if n % 65536 = 0 then 0 else 1 := by
  split <;> omega

/-- `1196` or `1204` to `1212`: the division, and the test of the task's index. -/
theorem pad_div (hp : NativeRustcX64.Placed peCode k) (hn' : n < 2 ^ 64) (ht : 65536 * t < n) (I : PadS m0 n t st.data)
    (hpc : st.pc = Host.addrOf (k + 1196) ∨ n < 2 ^ 32 ∧ st.pc = Host.addrOf (k + 1204)) :
    Eventually (step1 Host.exe) (fun s => PadS m0 n t s.data ∧ s.pc = Host.addrOf (k + 1212)) st := by
  rcases hpc with hpc | ⟨h32, hpc⟩
  · obtain ⟨S3, x3, hx3, rfl, hm3, hk3, hax, hdx⟩ := pad1196
    refine blk0 hp hx3 (by decide) (by decide) nofun hm3 hk3 hpc I fun s3 I3 M3 hpc3 => ?_
    have eax : s3.data.regs.get64 .rax = BitVec.ofNat 64 n := (M3.regs _ _ hax).trans I.rsi
    obtain ⟨hq, hr⟩ := div64_apply n 65536 hn' (by decide)
    refine Eventually.bind (div_step (q := BitVec.ofNat 64 (n / 65536)) (r := BitVec.ofNat 64 (n % 65536)) hp (.inr rfl) pad_code.2.1 hpc3 I3 (M3.regs _ _ hdx) (ofNat_ne (by decide) (by decide))
      (by rw [eax]; exact hq) (by rw [eax]; exact hr)) fun s4 ⟨hpc4, I4, ea, ed⟩ => ?_
    obtain ⟨S5, x5, hx5, rfl, hm5, hk5⟩ := pad1199
    refine blk0 hp hx5 (by decide) (by decide) nofun hm5 hk5 hpc4 I4 fun s5 I5 _ hpc5 => ?_
    simp only [PcOk] at hpc5
    rw [jae_false (t := t) (q := n / 65536) (r := n % 65536) ea ed I4.r15 (by omega) (by omega) (task_lt ht)] at hpc5
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc5
    obtain ⟨S6, x6, hx6, rfl, hm6, hk6⟩ := pad1203
    exact blk0 hp hx6 (by decide) (by decide) nofun hm6 hk6 hpc5 I5 fun s6 I6 _ hpc6 =>
      .done _ ⟨I6, hpc6.trans (hp.label pad_code.2.2.2.2.1)⟩
  · obtain ⟨S3, x3, hx3, rfl, hm3, hk3, hax, hdx⟩ := pad1204
    refine blk0 hp hx3 (by decide) (by decide) nofun hm3 hk3 hpc I fun s3 I3 M3 hpc3 => ?_
    have eax : s3.data.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) := by
      rw [M3.regs _ _ hax]
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .rsi) = _
      rw [I.rsi]
    obtain ⟨hq, hr⟩ := div32_apply n 65536 h32 (by decide)
    refine Eventually.bind (div_step (q := BitVec.ofNat 64 (n / 65536)) (r := BitVec.ofNat 64 (n % 65536)) hp (.inl rfl) pad_code.2.2.1 hpc3 I3 (M3.regs _ _ hdx)
      (low32_ne (by decide) (by decide)) (by rw [eax]; exact hq) (by rw [eax]; exact hr)) fun s4 ⟨hpc4, I4, ea, ed⟩ => ?_
    obtain ⟨S5, x5, hx5, rfl, hm5, hk5⟩ := pad1208
    refine blk0 hp hx5 (by decide) (by decide) nofun hm5 hk5 hpc4 I4 fun s5 I5 _ hpc5 => ?_
    simp only [PcOk] at hpc5
    rw [jae_false (t := t) (q := n / 65536) (r := n % 65536) ea ed I4.r15 (by omega) (by omega) (task_lt ht)] at hpc5
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc5
    exact .done _ ⟨I5, hpc5⟩

/-- `1212` to the call at `1225`: `memset`'s arguments. -/
theorem pad_args (hp : NativeRustcX64.Placed peCode k) (hn' : 8 * n ≤ 2 ^ 64) (ht : 65536 * t < n)
    (h16 : (rspOf m0).toNat % 16 = 0) {base : BitVec 64}
    (hb : ProverAsm.Runtime.WordAt m0.dmem (rspOf m0 + 1344#64) 8 base.toNat) (I : PadS m0 n t st.data)
    (hpc : st.pc = Host.addrOf (k + 1212)) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1225) ∧ s.data.dmem = m0.dmem ∧ s.data.df = false ∧
      rspOf s.data = rspOf m0 ∧ s.data.regs.get64 .rbp = (Kraken.label! "memset").toBitVec ∧
      s.data.regs.get64 .rdi = base + BitVec.ofNat 64 (8 * (65536 * t)) ∧ s.data.regs.get64 .rsi = 0 ∧
      s.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * min 65536 (n - 65536 * t)) ∧
      ∀ r ∈ padSaved, s.data.regs.get64 r = m0.regs.get64 r) st := by
  obtain ⟨S1, x1, hx1, rfl, hm1, hk1, hsi, hdi⟩ := pad1212
  have hmul : BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15) =
      BitVec.ofNat 64 (65536 * t) := by rw [I.rcx, I.r15, mul_ofNat]
  refine blk (vars := fun _ => 0) (rs := []) hp hx1 (by decide) (by decide) nofun (Env.wf_nil _ _ _) (match_nil _ _) hm1
    hpc fun s1 M1 hd1 hdf1 hpc1 => ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbp, .r8, .rcx] ++ padSaved, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    M1.regs _ _ (hk1 r hr)
  have esi : s1.data.regs.get64 .rsi = BitVec.ofNat 64 (n - 65536 * t) := by
    rw [M1.regs _ _ hsi]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15)) = _
    rw [hmul, I.rsi, sub_ofNat (by omega) (by omega)]
  have edi : s1.data.regs.get64 .rdi = BitVec.ofNat 64 (65536 * t) := (M1.regs _ _ hdi).trans hmul
  have hc1 : (SBool.cmp .eq .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.reg .r15))).eval
      (Env.ofMachine st.data [] (fun _ => 0) 0) = false := by
    show CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15)) = false
    rw [hmul, I.rsi]
    simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [PcOk, hc1, Bool.false_eq_true, ↓reduceIte] at hpc1
  have hbs : ProverAsm.Runtime.WordAt s1.data.dmem (rspOf m0 + 1344#64) 8 base.toNat := by rw [hd1, I.mem]; exact hb
  have l0 : ∀ {vars ret}, (Env.ofMachine s1.data [(rspOf m0 + 1344#64, 8)] vars ret).load 0 0 8 = base := fun {_ _} =>
    (load_word rfl hbs).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  obtain ⟨S2, x2, hx2, rfl, hm2, hk2, hdx, hsi2, hdi2⟩ := pad1217
  refine blk (st := s1) (vars := fun _ => 0) (rs := [(rspOf m0 + 1344#64, 8)]) hp hx2 (by decide) (by decide) nofun
    (wf_of_list (fun x hx => ?_) (List.pairwise_singleton _ _))
    (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩) hm2 hpc1 fun s2 M2 hd2 hdf2 hpc2 => ?_
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hbs.1, word_noWrap h16 (by decide)⟩
  · exact ((kp .r8 (by simp)).trans I.r8).trans (BitVec.add_zero _).symm
  have kq : ∀ r ∈ [Reg64.rsp, .rbp] ++ padSaved, s2.data.regs.get64 r = s1.data.regs.get64 r := fun r hr => M2.regs _ _ (hk2 r hr)
  refine .done _ ⟨hpc2, hd2.trans (hd1.trans I.mem), hdf2.trans (hdf1.trans I.df),
    ((kq .rsp (by simp)).trans (kp .rsp (by simp))).trans I.rsp,
    ((kq .rbp (by simp)).trans (kp .rbp (by simp))).trans I.rbp, ?_, M2.regs _ _ hsi2, ?_,
    fun r hr => ((kq r (List.mem_append_right _ hr)).trans (kp r (List.mem_append_right _ hr))).trans (I.saved r hr)⟩
  · rw [M2.regs _ _ hdi2]
    show BinOp.apply .add .W64 ((Env.ofMachine s1.data [(rspOf m0 + 1344#64, 8)] (fun _ => 0) 0).load 0 0 8)
      (BinOp.apply .shl .W64 (s1.data.regs.get64 .rdi) (BitVec.ofNat 64 3)) = _
    rw [l0, edi, shl3_apply (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [M2.regs _ _ hdx]
    show BinOp.apply .shl .W64 (minS.eval (Env.ofMachine s1.data [(rspOf m0 + 1344#64, 8)] (fun _ => 0) 0))
      (BitVec.ofNat 64 3) = _
    rw [min_eval esi ((kp .rcx (by simp)).trans I.rcx) (by omega) (by decide), shl3_apply (by omega)]

end

end

#guard_axioms pad_head
#guard_axioms pad_div
#guard_axioms pad_args

end ProverX64V3Clmul.Shim.ProveExec
