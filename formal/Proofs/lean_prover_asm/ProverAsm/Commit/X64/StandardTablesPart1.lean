module

public import ProverAsm.Commit.X64.StandardTablesPart0

/-!
# `standard`'s tables' loop: part 1

Part 1 of row `i`, when it has entries (`9 ≤ L`): the span sums over its `n = c1 L` entries from the row's
ninth past its first (`partW dim i 1`), into words `256 ..` of the buffer. As part 0's, with the sum in RAX, the
scalar index in RDX and pointer in R12, the 4-wide index in R8: `H1` (`b86`), the scalar path (`b87`, `SC1`:
`b102`, `b103`, `b101`), the 4-wide one (`b89`, `b90`, `b96`, `I41`: `b97`, `A41`: `b98`, `b99`), the store
(`X1`, `b85`), part 1 done (`D1`, `b105`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- Part 1's frame words. -/
def p1Offs : List Nat := [16, 176, 24, 32, 72, 64, 136]

/-- Their values: part 1's entries, in words and in bytes less one word, the entry after its 4-wide ones, its
4-wide entries, `L`, `min 16 L`, the mask `2^62 - 4`. -/
def p1Vals (P : BitVec 64) (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (c1 (tL dim i)), BitVec.ofNat 64 (8 * c1 (tL dim i) - 8),
    rowP P dim i + BitVec.ofNat 64 (72 + 8 * q4 (c1 (tL dim i))), BitVec.ofNat 64 (q4 (c1 (tL dim i))),
    BitVec.ofNat 64 (tL dim i), BitVec.ofNat 64 (min 16 (tL dim i)), BitVec.ofNat 64 4611686018427387900]

section
variable [Kraken.Labels] [Host]
variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P T : BitVec 64) (i : Nat)

/-- **Along part 1** of row `i`, at sum `x`. -/
structure P1 (x : Nat) (d : MachineData) : Prop extends TRow rt S σ0 dim m0 σ B P T i d where
  buf : Buf d.dmem m0 dim i (256 + x)
  rs : Slots d.dmem m0 rsOffs (rsVals dim i)
  ps : Slots d.dmem m0 p1Offs (p1Vals P dim i)
  s2 : 17 ≤ tL dim i → Slots d.dmem m0 s2Offs (s2Vals P dim i)
  hL : 9 ≤ tL dim i
  xlt : x < 256
  rcx : reg d .rcx = BitVec.ofNat 64 x
  rdi : reg d .rdi = BitVec.ofNat 64 (8 * x)
  rbx : reg d .rbx = rowP P dim i + BitVec.ofNat 64 (8 + 8 * min 16 (tL dim i))
  rsi : reg d .rsi = rowP P dim i + BitVec.ofNat 64 72
  rbp : reg d .rbp = BitVec.ofNat 64 (q4 (c1 (tL dim i)))
  r9 : reg d .r9 = rowP P dim i + BitVec.ofNat 64 72
  r15 : reg d .r15 = rowP P dim i
  mm11 : ∀ j < 4, lane64 (d.zmms.get512 .mm11) j = BitVec.ofNat 64 63
  mm12 : ∀ j < 4, lane64 (d.zmms.get512 .mm12) j = BitVec.ofNat 64 4

/-- **Part 1's head** (`b86`) at sum `x`. -/
structure H1 (x : Nat) (st : MachineState) : Prop extends P1 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b86Offset)

/-- **Sum `x` of part 1 found** (`b85`), in RAX. -/
structure X1 (x : Nat) (st : MachineState) : Prop extends P1 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b85Offset)
  rax : reg st.data .rax = spanW (partW dim i 1) x

/-- **The scalar loop's head** (`b102`) at entry `j`, the XOR of the entries below in RAX. -/
structure SC1 (x j : Nat) (st : MachineState) : Prop extends P1 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b102Offset)
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = rowP P dim i + BitVec.ofNat 64 (72 + 8 * j)
  rax : reg st.data .rax = xp (partW dim i 1) x j
  jlt : j < c1 (tL dim i)

/-- **The 4-wide loop's head** (`b97`) at entry `c`. -/
structure I41 (x c : Nat) (st : MachineState) : Prop extends P1 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b97Offset)
  r8 : reg st.data .r8 = BitVec.ofNat 64 c
  mm0 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = BitVec.ofNat 64 x
  mm2 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm2) j = BitVec.ofNat 64 (c + j)
  acc : X4 st.data = xp (partW dim i 1) x c
  c4 : c % 4 = 0
  clt : c + 4 ≤ q4 (c1 (tL dim i))

/-- **After the 4-wide loop** (`b98`). -/
structure A41 (x : Nat) (st : MachineState) : Prop extends P1 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b98Offset)
  acc : X4 st.data = xp (partW dim i 1) x (q4 (c1 (tL dim i)))

/-- **Part 1 done** (`b105`): the buffer's first 512 words. -/
structure D1 (st : MachineState) : Prop extends TRow rt S σ0 dim m0 σ B P T i st.data where
  pc : st.pc = Host.addrOf (k + b105Offset)
  buf : Buf st.data.dmem m0 dim i 512
  rs : Slots st.data.dmem m0 rsOffs (rsVals dim i)
  ps : Slots st.data.dmem m0 p1Offs (p1Vals P dim i)
  s2 : 17 ≤ tL dim i → Slots st.data.dmem m0 s2Offs (s2Vals P dim i)
  hL : 9 ≤ tL dim i
  r15 : reg st.data .r15 = rowP P dim i

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
  {σ : RtState} {B P T : BitVec 64} {i : Nat}

/-- The registers `P1` names. -/
abbrev p1Regs : List Reg64 := [.rcx, .rdi, .rbx, .rsi, .rbp, .r9, .r15]

/-- **`P1` across a block that writes no memory** and keeps its registers and YMM11, YMM12. -/
theorem P1.keep {x : Nat} {d d' : MachineData} (h : P1 rt S σ0 dim m0 σ B P T i x d) (hd : d'.dmem = d.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) (hr : ∀ r ∈ p1Regs, reg d' r = reg d r)
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], ∀ j < 4, lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j) :
    P1 rt S σ0 dim m0 σ B P T i x d' :=
  { h.toTRow.same hd hrsp hdf with
    buf := hd ▸ h.buf
    rs := hd ▸ h.rs
    ps := hd ▸ h.ps
    s2 := fun hl => hd ▸ h.s2 hl
    hL := h.hL
    xlt := h.xlt
    rcx := (hr .rcx (by simp)).trans h.rcx
    rdi := (hr .rdi (by simp)).trans h.rdi
    rbx := (hr .rbx (by simp)).trans h.rbx
    rsi := (hr .rsi (by simp)).trans h.rsi
    rbp := (hr .rbp (by simp)).trans h.rbp
    r9 := (hr .r9 (by simp)).trans h.r9
    r15 := (hr .r15 (by simp)).trans h.r15
    mm11 := fun j hj => (hv .mm11 (by simp) j hj).trans (h.mm11 j hj)
    mm12 := fun j hj => (hv .mm12 (by simp) j hj).trans (h.mm12 j hj) }

/-- **A part-1 block from the frame** that writes no memory and keeps `P1`'s registers, YMM11 and YMM12. -/
theorem P1.frameV (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P1 rt S σ0 dim m0 σ B P T i x st.data) {b : List Directive} {off : Nat}
    (hb : b.IsInfixAt Host.prog (k + off)) {S0 S' : SState} {e : Exit} (hx : exec b S0 = some (S', e))
    (hm0 : Match (frameEnv m0 st.data) S0 st.data)
    (he : ∀ l, e ≠ .call l) (hpc : st.pc = Host.addrOf (k + off)) (hmem : S'.mem = [])
    (hsp : S'.reg .rsp = some (.ptr 0 8)) {l : List Reg64} (hk : ∀ r ∈ l, S'.reg r = some (.reg r))
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], S'.vreg r = some (mkLanes 8 (Sym.vreg r)))
    {R : MachineState → Prop}
    (cont : ∀ st', Match (frameEnv m0 st.data) S' st'.data →
      PcOk (frameEnv m0 st.data) e (Host.addrOf (k + off + b.length)) st' →
      (∀ r ∈ l, reg st'.data r = reg st.data r) → P1 rt S σ0 dim m0 σ B P T i x st'.data →
      Eventually (step1 Host.exe) R st') (hl : p1Regs ⊆ l := by decide) :
    Eventually (step1 Host.exe) R st := by
  have hwf := frame_wf c h.traj
  refine exec_at hb hx hwf (fun l' hl' => absurd hl' (he l')) hpc hm0 fun st' hm' hpc' => ?_
  have hreg : ∀ r ∈ l, reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  refine cont st' hm' hpc' hreg (h.keep (hm'.dmem_eq hwf hmem) ((hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (fun r hr => hreg r (hl hr))
    fun r hr j hj => lane_kept hm' (hv r hr) (by omega))

omit [Host] in
theorem c1_le {L : Nat} (h : 9 ≤ L) : 1 ≤ c1 L ∧ c1 L ≤ 8 ∧ 8 + c1 L ≤ L ∧ min 16 L = 8 + c1 L := by
  unfold c1; omega

omit [Host] in
/-- Entry `j` of part 1 in the vector. -/
theorem part1_word {d : DataMem} (h : Scaled d P dim dim 0) (hi : i < dim) {j : Nat} (hj : j < c1 (tL dim i)) :
    W d (rowP P dim i + BitVec.ofNat 64 (72 + 8 * j)) ((partW dim i 1).getD j 0) := by
  simpa using part_word h hi (t := 1) (j := j) (by rw [length_partW1]; exact hj)

/-- **`b101`**: after entry `j` of the scalar loop, the next entry, or the sum found. -/
theorem b101_1 (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : P1 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b101Offset))
    (hdx : reg st.data .rdx = BitVec.ofNat 64 j)
    (h12 : reg st.data .r12 = rowP P dim i + BitVec.ofNat 64 (72 + 8 * j))
    (hax : reg st.data .rax = xp (partW dim i 1) x (j + 1)) (hj : j < c1 (tL dim i)) :
    Eventually (step1 Host.exe) (fun s => X1 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c1 (tL dim i) - j, ∃ j', n' = c1 (tL dim i) - j' ∧ SC1 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c1_le h.hL
  refine h.frameV c (b101_in_code.trans hp.1 (by simp [b101])) u101.run (frameV_match h.rsp)
    (fun _ h => by rw [u101_exit] at h; cases h) hpc u101_mem u101_regs.2.1 u101_regs.2.2.2 (hv := u101_vk)
    fun s hm hpc' hreg hP => ?_
  have hrdx : reg s.data .rdx = BitVec.ofNat 64 (j + 1) := (hm.regs .rdx _ u101_regs.1).trans (by
    show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
    rw [ap_add, hdx, add_ofNat])
  have hr12 : reg s.data .r12 = rowP P dim i + BitVec.ofNat 64 (72 + 8 * (j + 1)) :=
    (hm.regs .r12 _ u101_regs.2.2.1).trans (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r12) = _
      rw [ap_add, h12, ptr_add]
      exact congrArg (rowP P dim i + BitVec.ofNat 64 ·) (by omega))
  rw [u101_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r12)) (.reg .rbx)).eval (frameEnv m0 st.data) =
      decide (j + 1 = c1 (tL dim i)) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r12)) (reg st.data .rbx) = _
    simp only [CmpOp.apply, low_W64]
    rw [ap_add, h12, h.rbx, ptr_add, ptr_beq _ (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : j + 1 = c1 (tL dim i)
  · rw [decide_eq_true hfin] at hpc'
    simp only [↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := hpc'.trans (hp.label label_68_at)
      rax := by rw [hreg .rax (by simp), hax, hfin, spanW_eq_xp, length_partW1] })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨_, by omega, j + 1, rfl, { hP with
      pc := by rw [hpc', Nat.add_assoc, b101_next]
      rdx := hrdx
      r12 := hr12
      rax := (hreg .rax (by simp)).trans hax
      jlt := by omega }⟩)

/-- **An iteration of the scalar loop** (`b102`, `b103`). -/
theorem sc1_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC1 k rt S σ0 dim m0 σ B P T i x j st) :
    Eventually (step1 Host.exe) (fun s => X1 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c1 (tL dim i) - j, ∃ j', n' = c1 (tL dim i) - j' ∧ SC1 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c1_le h.hL
  have hj := h.jlt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  refine h.frameV c (b102_in_code.trans hp.1 (by simp [b102])) u102.run (frameV_match h.rsp)
    (fun _ h => by rw [u102_exit] at h; cases h) h.pc u102_mem u102_regs.1 u102_regs.2 (hv := u102_vk)
    fun s hm hpc hreg hP => ?_
  rw [u102_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .bit .W64 (.reg .rcx) (.reg .rdx))).eval (frameEnv m0 st.data) = !x.testBit j by
    show (!(reg st.data .rcx).getLsbD ((reg st.data .rdx).toNat % 64)) = _
    rw [h.rcx, h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 64 by omega), BitVec.getLsbD_ofNat]
    simp [show j < 64 by omega]] at hpc
  by_cases hbit : x.testBit j
  · simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b103`: XOR in entry `j`.
    have hrow := row_bound hi (by omega) (j := 9 + j) (by omega)
    set a := P + BitVec.ofNat 64 (8 * aOf dim i + (72 + 8 * j)) with ha
    have hwf := window_wf hP.blkP hP.traj (o := 8 * aOf dim i + (72 + 8 * j)) (n := 8) (by omega)
    have h12a : reg s.data .r12 = a := by rw [hreg .r12 (by simp), h.r12, rowP_add]
    have hm0 : Match (Env.ofMachine s.data [(a, 8)]) (wordS .r12) s.data :=
      match_vk (match_ofMachine (m := s.data) (regions := [(a, 8)]) (sregions := [8]) (known := [(.r12, .ptr 0 0)])
        (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩ ⟨by
          show reg s.data .r12 = a + BitVec.ofInt 64 0
          rw [h12a, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial) rfl rfl
    refine exec_at (b103_in_code.trans hp.1 (by simp [b103])) u103.run hwf
      (fun _ h => by rw [u103_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b102_next]) hm0 fun s2 hm2 hpc2 => ?_
    obtain ⟨hax2, h122, hk2⟩ := u103_regs
    have hreg2 : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        reg s2.data r = reg s.data r := fun r hr => hm2.regs r _ (hk2 r hr)
    have hP2 := hP.keep (hm2.dmem_eq hwf u103_mem) ((hreg2 .rsp (by simp)).trans hP.rsp) hm2.df
      (regs_sub hreg2) fun r hr j hj => lane_kept hm2 (u103_vk r hr) (by omega)
    have hword : (Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)]) = (partW dim i 1).getD j 0 :=
      load_word rfl (by rw [ha, ← rowP_add]; exact part1_word hP.sc hi hj)
    rw [u103_exit] at hpc2
    refine b101_1 hp c hP2 (hpc2.trans (hp.label label_80_at)) ((hreg2 .rdx (by simp)).trans ((hreg .rdx (by simp)).trans
      h.rdx)) ((hm2.regs .r12 _ h122).trans ?_) ((hm2.regs .rax _ hax2).trans ?_) hj
    · show a + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ha, ← rowP_add]
    · show BinOp.apply .xor .W64 (reg s.data .rax) ((Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)])) = _
      rw [ap_xor, hword, hreg .rax (by simp), h.rax, xp_succ, sw, ite_eq_left hbit]
  · simp only [hbit, Bool.not_false, ↓reduceIte] at hpc
    exact b101_1 hp c hP (hpc.trans (hp.label label_80_at)) ((hreg .rdx (by simp)).trans h.rdx)
      ((hreg .r12 (by simp)).trans h.r12) (by
        rw [hreg .rax (by simp), h.rax, xp_succ, sw, ite_eq_right hbit]; exact BitVec.xor_zero.symm) hj

/-- **The scalar loop** runs to the sum. -/
theorem sc1_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC1 k rt S σ0 dim m0 σ B P T i x j st) : Eventually (step1 Host.exe) (X1 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ j, n = c1 (tL dim i) - j ∧ SC1 k rt S σ0 dim m0 σ B P T i x j s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ sc1_step hp c hI) ⟨j, rfl, h⟩

/-- **An iteration of the 4-wide loop** (`b97`). -/
theorem l41_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I41 k rt S σ0 dim m0 σ B P T i x cc st) :
    Eventually (step1 Host.exe) (fun s => A41 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < q4 (c1 (tL dim i)) - cc, ∃ c', n' = q4 (c1 (tL dim i)) - c' ∧ I41 k rt S σ0 dim m0 σ B P T i x c' s) st := by
  have hn := c1_le h.hL
  have hq0 : q4 (c1 (tL dim i)) ≤ c1 (tL dim i) := by unfold q4; omega
  have hlt := h.clt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  have hrow := row_bound hi (by omega) (j := 8 + cc + 4) (by omega)
  set a := P + BitVec.ofNat 64 (8 * aOf dim i + (72 + 8 * cc)) with ha
  let env := Env.ofMachine st.data [(a, 32)]
  have hwf := window_wf h.blkP h.traj (o := 8 * aOf dim i + (72 + 8 * cc)) (n := 32) (by omega)
  have hal : wide1.eval env = env.base 0 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (reg st.data .rsi) (BinOp.apply .mul .W64 (reg st.data .r8) (BitVec.ofNat 64 8)) =
      a + BitVec.ofInt 64 0
    rw [ap_add, ap_mul, h.rsi, h.r8, mul8_ofNat, ha, rowP_add, addr_add, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, Nat.add_assoc]
  have hm : Match env (wideS wide1 0) st.data :=
    (match_ofMachine (m := st.data) (regions := [(a, 32)]) (sregions := [32]) (known := []) (labels := []) (bounds := [])
      (aliases := [(wide1, 0, 0)]) ⟨rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩)
      |>.withVReg .mm0 (vecOk_vin' rfl) |>.withVReg .mm1 (vecOk_vin' rfl) |>.withVReg .mm2 (vecOk_vin' rfl)
      |>.withVReg .mm11 (vecOk_vin' rfl) |>.withVReg .mm12 (vecOk_vin' rfl)
  refine exec_at (b97_in_code.trans hp.1 (by simp [b97])) u97.run hwf (fun _ h => by rw [u97_exit] at h; cases h) h.pc hm
    fun s hm' hpc' => ?_
  obtain ⟨h8, hk⟩ := u97_regs
  obtain ⟨h1, h2, hv⟩ := u97_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hvk : ∀ r ∈ [RegMm.mm0, .mm11, .mm12], ∀ j < 8,
      lane64 (s.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j := fun r hr j hj => lane_kept hm' (hv r hr) hj
  have hP := h.toP1.keep (hm'.dmem_eq hwf u97_mem) ((hreg .rsp (by simp)).trans h.rsp) hm'.df (regs_sub hreg)
    fun r hr j hj => hvk r (List.mem_cons_of_mem _ hr) j (by omega)
  have hacc : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j =
      lane64 (st.data.zmms.get512 .mm1) j ^^^ sw (partW dim i 1) x (cc + j) := by
    intro j hj
    rw [lane_lit hm' h1 (by omega), vlaneAt_map_range hj]
    show lane64 (env.zmms .mm1) j ^^^ (sel4 j).eval env = _
    rw [sel4_eval (X := BitVec.ofNat 64 x) (c := cc + j) (h.mm0 j hj) (h.mm2 j hj) (by omega) (h.mm11 j hj),
      BitVec.getLsbD_ofNat]
    simp only [show cc + j < 64 by omega, decide_true, Bool.true_and, sw]
    split
    · rw [load_at rfl (x := (partW dim i 1).getD (cc + j) 0) (by
        show W st.data.dmem (a + BitVec.ofNat 64 (8 * j)) _
        rw [ha, addr_add,
          show 8 * aOf dim i + (72 + 8 * cc) + 8 * j = 8 * aOf dim i + (72 + 8 * (cc + j)) by ring, ← rowP_add]
        exact part1_word h.sc hi (by omega))]
      rfl
    · rfl
  have hX : X4 s.data = xp (partW dim i 1) x (cc + 4) := by
    rw [xp_add4, ← h.acc]
    simp only [X4, hacc 0 (by decide), hacc 1 (by decide), hacc 2 (by decide), hacc 3 (by decide), Nat.add_zero]
    ac_rfl
  rw [u97_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.not (.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.lit 4) (.reg .r8)))).eval env =
      !decide (q4 (c1 (tL dim i)) = 4 + cc) by
    show (!CmpOp.apply .eq .W64 (reg st.data .rbp) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r8))) = _
    rw [h.rbp, ap_add, h.r8, add_ofNat, eq_ofNat (by omega) (by omega)]] at hpc'
  by_cases hfin : q4 (c1 (tL dim i)) = 4 + cc
  · rw [decide_eq_true hfin] at hpc'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := by rw [hpc', Nat.add_assoc, b97_next]
      acc := by rw [hX, hfin, Nat.add_comm] })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.not_false, ↓reduceIte] at hpc'
    have h4 := h.c4
    have hq4 : q4 (c1 (tL dim i)) % 4 = 0 := by unfold q4; omega
    exact .done _ (.inr ⟨_, by omega, cc + 4, rfl, { hP with
      pc := hpc'.trans (hp.label label_78_at)
      r8 := (hm'.regs .r8 _ h8).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r8) = _
        rw [ap_add, h.r8, add_ofNat, Nat.add_comm])
      mm0 := fun j hj => (hvk .mm0 (by simp) j (by omega)).trans (h.mm0 j hj)
      mm2 := fun j hj => by
        rw [lane_lit hm' h2 (by omega), vlaneAt_map_range hj]
        show BinOp.apply .add .W64 (lane64 (env.zmms .mm12) j) (lane64 (env.zmms .mm2) j) = _
        rw [ap_add, show env.zmms = fun r => st.data.zmms.get512 r from rfl, h.mm12 j hj, h.mm2 j hj, add_ofNat]
        exact congrArg _ (by omega)
      acc := hX
      c4 := by omega
      clt := by omega }⟩)

/-- **The 4-wide loop** runs to `b98`. -/
theorem l41_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I41 k rt S σ0 dim m0 σ B P T i x cc st) : Eventually (step1 Host.exe) (A41 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ cc, n = q4 (c1 (tL dim i)) - cc ∧ I41 k rt S σ0 dim m0 σ B P T i x cc s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ l41_step hp c hI) ⟨cc, rfl, h⟩

/-- **`b98`**: the four lanes' XOR, then the scalar loop for the rest, or `b99` to the store. -/
theorem a41_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : A41 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X1 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c1_le h.hL
  have hq0 : q4 (c1 (tL dim i)) ≤ c1 (tL dim i) := by unfold q4; omega
  have hm : Match (frameEnv m0 st.data) redS st.data :=
    match_vk ((frame_match h.rsp).withVReg .mm1 (vecOk_vin' rfl)) rfl rfl
  refine h.frameV c (b98_in_code.trans hp.1 (by simp [b98])) u98.run hm (fun _ h => by rw [u98_exit] at h; cases h)
    h.pc u98_mem u98_regs.2.2.1 u98_regs.2.2.2.2.2 (hv := u98_vk) fun s hm' hpc hreg hP => ?_
  obtain ⟨hax, hdx, -, h8, h12, -⟩ := u98_regs
  have hrax : reg s.data .rax = xp (partW dim i 1) x (q4 (c1 (tL dim i))) :=
    (hm'.regs .rax _ hax).trans (red4_eval.trans h.acc)
  rw [u98_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .eq .W64 (.load 0 24 8) (.load 0 40 8))).eval (frameEnv m0 st.data) =
      !decide (c1 (tL dim i) = q4 (c1 (tL dim i))) by
    show (!CmpOp.apply .eq .W64 ((frameEnv m0 st.data).load 0 24 8) ((frameEnv m0 st.data).load 0 40 8)) = _
    rw [show (frameEnv m0 st.data).load 0 24 8 = _ from frame_load (o := 16) h.ps.head,
      show (frameEnv m0 st.data).load 0 40 8 = _ from frame_load (o := 32) h.ps.tail.tail.tail.head,
      eq_ofNat (by omega) (by omega)]] at hpc
  by_cases hfin : c1 (tL dim i) = q4 (c1 (tL dim i))
  · rw [decide_eq_true hfin] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b99`: to the store.
    refine hP.frameV c (b99_in_code.trans hp.1 (by simp [b99])) u99.run (frameV_match hP.rsp)
      (fun _ h => by rw [u99_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b98_next]) u99_mem u99_regs.1
      u99_regs.2 (hv := u99_vk) fun s2 _ hpc2 hreg2 hP2 => ?_
    rw [u99_exit] at hpc2
    exact .done _ { hP2 with
      pc := hpc2.trans (hp.label label_68_at)
      rax := by rw [hreg2 .rax (by simp), hrax, ← hfin, spanW_eq_xp, length_partW1] }
  · rw [decide_eq_false hfin] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    exact sc1_loop hp c { hP with
      pc := hpc.trans (hp.label label_81_at)
      rdx := (hm'.regs .rdx _ hdx).trans (frame_load (o := 32) h.ps.tail.tail.tail.head)
      r12 := (hm'.regs .r12 _ h12).trans (frame_load (o := 24) h.ps.tail.tail.head)
      rax := hrax
      jlt := by omega }

/-- **`b96`**: the 4-wide loop's lanes, then its head at entry `0`. -/
theorem b96_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P1 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b96Offset))
    (hax : reg st.data .rax = BitVec.ofNat 64 0) (h8 : reg st.data .r8 = BitVec.ofNat 64 0)
    (hmm0 : lane64 (st.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x) (h4 : 4 ≤ q4 (c1 (tL dim i))) :
    Eventually (step1 Host.exe) (X1 k rt S σ0 dim m0 σ B P T i x) st := by
  have hwf : (roEnv st.data [(frameLo m0, 6648)] lanesTables).WFRo :=
    roEnv_wf c h.traj (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))
      (fun e he => by rw [List.mem_singleton.mp he]; exact c.frame_wrOk h.traj) (List.pairwise_singleton _ _)
  have hm0 : Match (roEnv st.data [(frameLo m0, 6648)] lanesTables)
      (initRo [1] [6648, 32] [(.rsp, .ptr 0 8)] [(".LCPI615_12", 1)] [alignFact 1 32]) st.data :=
    match_ofMachine_ro (m := st.data) (regions := [(frameLo m0, 6648)] ++ tableRegions lanesTables)
      (vars := fun _ => 0) (ret := 0) (ro := [1]) (sregions := [6648, 32]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(".LCPI615_12", 1)]) (bounds := [alignFact 1 32]) (aliases := [])
      (regionsOk_tables (ws := [6648]) rfl (by decide +kernel)) ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩
      ⟨rfl, trivial⟩
      ⟨align_bound (c.align32 h.traj (List.getElem_mem (l := standardTables) (n := 12) (by decide)) (by decide)),
        trivial⟩ trivial
  have hm : Match (roEnv st.data [(frameLo m0, 6648)] lanesTables) lanesS st.data :=
    match_vk ((match_kw (r := 1) (ws := [0, 1, 2, 3]) hm0 rfl
      (c.table h.traj (List.getElem_mem (l := standardTables) (n := 12) (by decide))).1 (by decide +kernel)).withVReg
      .mm0 (vecOk_vin' rfl)) rfl rfl
  refine exec_at_ro (b96_in_code.trans hp.1 (by simp [b96])) u96.run hwf (fun _ h => by rw [u96_exit] at h; cases h)
    hpc hm fun s hm' hpc' => ?_
  obtain ⟨hsp, hk⟩ := u96_regs
  obtain ⟨hv2, hv0, hv1⟩ := u96_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hP := h.keep (hm'.dmem_eq_ro hwf u96_mem) ((hm'.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (regs_sub hreg)
    fun r hr j hj => lane_kept' hm' rfl (u96_vk r hr) (by omega)
  have hr8 : (Sym.reg .r8).eval (roEnv st.data [(frameLo m0, 6648)] lanesTables) = BitVec.ofNat 64 0 := h8
  simp only [PcOk, u96_exit] at hpc'
  refine (l41_loop hp c (cc := 0) { hP with
    pc := by rw [hpc', Nat.add_assoc, b96_next]
    r8 := (hreg .r8 (by simp)).trans h8
    mm0 := fun j hj => by
      rw [lane_lit hm' hv0 (by omega)]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact hmm0
    mm2 := fun j hj => by
      rw [lane_lit hm' hv2 (by omega)]
      match j, hj with
      | 0, _ => exact hr8
      | 1, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr8).trans (or_lane 0 (by omega) (by decide) 1 (by decide))
      | 2, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr8).trans (or_lane 0 (by omega) (by decide) 2 (by decide))
      | 3, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr8).trans (or_lane 0 (by omega) (by decide) 3 (by decide))
    acc := by
      have hl : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j = 0 := fun j hj => by
        rw [lane_lit hm' hv1 (by omega)]
        match j, hj with
        | 0, _ => exact hax
        | 1, _ | 2, _ | 3, _ => rfl
      simp only [X4, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), BitVec.xor_self]
      rfl
    c4 := rfl
    clt := by omega }).bind fun _ hA => a41_ok hp c hA

/-- **Part 1's head** (`b86`): the scalar path (`b87`) or the 4-wide one (`b89`, `b90`, `b96`), to the sum. -/
theorem head1_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H1 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X1 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c1_le h.hL
  refine h.frameV c (b86_in_code.trans hp.1 (by simp [b86])) u86.run (frameV_match h.rsp)
    (fun _ h => by rw [u86_exit] at h; cases h) h.pc u86_mem u86_regs.2.1 u86_regs.2.2 (hv := u86_vk)
    fun s hm hpc hreg hP => ?_
  have h176 : (frameEnv m0 st.data).load 0 184 8 = BitVec.ofNat 64 (8 * c1 (tL dim i) - 8) :=
    frame_load (o := 176) h.ps.tail.head
  have hrax : reg s.data .rax = BitVec.ofNat 64 (8 * c1 (tL dim i) - 8) := (hm.regs .rax _ u86_regs.1).trans h176
  rw [u86_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .ult .W64 (.load 0 184 8) (.lit 24))).eval (frameEnv m0 st.data) =
      !decide (8 * c1 (tL dim i) - 8 < 24) by
    show (!CmpOp.apply .ult .W64 ((frameEnv m0 st.data).load 0 184 8) (BitVec.ofNat 64 24)) = _
    rw [h176, ult_ofNat (by omega) (by omega)]] at hpc
  by_cases hs : 8 * c1 (tL dim i) - 8 < 24
  · rw [decide_eq_true hs] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b87`: the scalar loop from entry `0`.
    refine hP.frameV c (b87_in_code.trans hp.1 (by simp [b87])) u87.run (frameV_match hP.rsp)
      (fun _ h => by rw [u87_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b86_next]) u87_mem u87_regs.2.2.1
      u87_regs.2.2.2.2 (hv := u87_vk) fun s2 hm2 hpc2 hreg2 hP2 => ?_
    rw [u87_exit] at hpc2
    exact sc1_loop hp c (j := 0) { hP2 with
      pc := hpc2.trans (hp.label label_81_at)
      rdx := hm2.regs .rdx _ u87_regs.2.1
      r12 := (hm2.regs .r12 _ u87_regs.2.2.2.1).trans ((hreg .r9 (by simp)).trans h.r9)
      rax := hm2.regs .rax _ u87_regs.1
      jlt := by omega }
  · rw [decide_eq_false hs] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    -- `b89`: the 16-wide loop never runs.
    refine hP.frameV c (b89_in_code.trans hp.1 (by simp [b89])) u89.run (frameV_match hP.rsp)
      (fun _ h => by rw [u89_exit] at h; cases h) (hpc.trans (hp.label label_71_at)) u89_mem u89_regs.1 u89_regs.2
      (hv := u89_vk) fun s2 hm2 hpc2 hreg2 hP2 => ?_
    have hmm0 : lane64 (s2.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x :=
      (lane_lit hm2 u89_vregs (j := 0) (by omega)).trans hP.rcx
    rw [u89_exit] at hpc2
    simp only [PcOk] at hpc2
    rw [show (SBool.not (.cmp .ult .W64 (.reg .rax) (.lit 120))).eval (frameEnv m0 s.data) = false by
      show (!CmpOp.apply .ult .W64 (reg s.data .rax) (BitVec.ofNat 64 120)) = _
      rw [hrax, ult_ofNat (by omega) (by omega), decide_eq_true (by omega)]; rfl] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    -- `b90`
    refine hP2.frameV c (b90_in_code.trans hp.1 (by simp [b90])) u90.run
      ((frameV_match hP2.rsp).withVReg .mm0 (vecOk_vin' rfl)) (fun _ h => by rw [u90_exit] at h; cases h)
      (by rw [hpc2, Nat.add_assoc, b89_next]) u90_mem u90_regs.2.1 u90_regs.2.2.2 (hv := u90_vk)
      fun s3 hm3 hpc3 _ hP3 => ?_
    rw [u90_exit] at hpc3
    exact b96_ok hp c hP3 (hpc3.trans (hp.label label_77_at)) (hm3.regs .rax _ u90_regs.1)
      (hm3.regs .r8 _ u90_regs.2.2.1) ((lane_kept hm3 u90_mm0 (by omega)).trans hmm0) (by unfold q4; omega)

/-- **`b85`**: sum `x` into word `256 + x` of the buffer, then the head at `x + 1`, or part 1 done. -/
theorem x1_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : X1 k rt S σ0 dim m0 σ B P T i x st) :
    Eventually (step1 Host.exe) (fun s => H1 k rt S σ0 dim m0 σ B P T i (x + 1) s ∨
      D1 k rt S σ0 dim m0 σ B P T i s) st := by
  have hx := h.xlt
  have hf := c.fbase_toNat
  have := c.rsp
  have hwf := slot_wf c h.traj (u := 256 + x) (by omega)
  have hm := slot_match (m0 := m0) h.rsp (r := .rdi) (o := 2488) (u := 256 + x) (x := x) (by norm_num) (by norm_num)
    h.rdi (by omega)
  refine exec_at (b85_in_code.trans hp.1 (by simp [b85])) u85.run hwf (fun _ h => by rw [u85_exit] at h; cases h)
    h.pc hm fun s hm' hpc' => ?_
  obtain ⟨hcx, -, hdi, hsp, hk⟩ := u85_regs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hs := same_r1 hm' hwf.toWFRo (a := fbase m0 + BitVec.ofNat 64 (440 + 8 * (256 + x))) (n := 8) rfl
    (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) (by rw [u85_mem]; decide)
  have hk' := hm'.kept_ro hwf.toWFRo
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hw : W s.data.dmem (fbase m0 + BitVec.ofNat 64 (440 + 8 * (256 + x))) ((tW dim i).getD (256 + x) 0) := by
    have := W_of_findWrite hm' (r := 1) (n := 8) (b := fbase m0 + BitVec.ofNat 64 (440 + 8 * (256 + x))) rfl (off := 0)
      (by omega) (v := .reg .rax) (by rw [u85_mem]; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (Sym.reg .rax).eval (slotEnv m0 st.data (256 + x)) = reg st.data .rax from rfl, h.rax,
      ← tW_getD (t := 1) (by omega) hx, show 256 * 1 + x = 256 + x by omega] at this
    exact this
  have hT := h.toTRow.store c (u := 256 + x) (by omega) hs hk' hrsp hm'.df
  have hB := h.buf.write c (u := 256 + x) (by omega) hs hw
  have hrs := h.rs.keep_buf c (u := 256 + x) (by omega) hs (by decide)
  have hps := h.ps.keep_buf c (u := 256 + x) (by omega) hs (by decide)
  have hs2 := fun hl => (h.s2 hl).keep_buf c (u := 256 + x) (by omega) hs (by decide)
  rw [u85_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdi)) (.lit 2048)).eval
      (slotEnv m0 st.data (256 + x)) = decide (x + 1 = 256) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rdi)) (BitVec.ofNat 64 2048) = _
    rw [ap_add, h.rdi, add_ofNat, eq_ofNat (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : x + 1 = 256
  · rw [decide_eq_true hfin] at hpc'
    simp only [↓reduceIte] at hpc'
    exact .done _ (.inr { hT with
      pc := hpc'.trans (hp.label label_83_at)
      buf := by rw [show 512 = 256 + (x + 1) by omega]; exact hB
      rs := hrs
      ps := hps
      s2 := hs2
      hL := h.hL
      r15 := (hreg .r15 (by simp)).trans h.r15 })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hT with
      pc := by rw [hpc', Nat.add_assoc, b85_next]
      buf := hB
      rs := hrs
      ps := hps
      s2 := hs2
      hL := h.hL
      xlt := by omega
      rcx := (hm'.regs .rcx _ hcx).trans (by
        show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
        rw [ap_add, h.rcx, add_ofNat])
      rdi := (hm'.regs .rdi _ hdi).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rdi) = _
        rw [ap_add, h.rdi, add_ofNat]
        exact congrArg _ (by omega))
      rbx := (hreg .rbx (by simp)).trans h.rbx
      rsi := (hreg .rsi (by simp)).trans h.rsi
      rbp := (hreg .rbp (by simp)).trans h.rbp
      r9 := (hreg .r9 (by simp)).trans h.r9
      r15 := (hreg .r15 (by simp)).trans h.r15
      mm11 := fun j hj => (lane_kept hm' (u85_vk .mm11 (by simp)) (by omega)).trans (h.mm11 j hj)
      mm12 := fun j hj => (lane_kept hm' (u85_vk .mm12 (by simp)) (by omega)).trans (h.mm12 j hj) })

/-- **Part 1** from its head at sum `x` to `b105`. -/
theorem part1_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H1 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (D1 k rt S σ0 dim m0 σ B P T i) st :=
  Sym.loop (fun n s => ∃ x, n = 256 - x ∧ H1 k rt S σ0 dim m0 σ B P T i x s)
    (fun _ _ ⟨x, hn, hI⟩ => (head1_ok hp c hI).bind fun _ hX => (x1_ok hp c hX).mono fun _ h' =>
      h'.elim (fun hH => .inr ⟨_, by have := hI.xlt; omega, x + 1, rfl, hH⟩) .inl) ⟨x, rfl, h⟩

end

end

end ProverAsm.Commit.X64.Standard
