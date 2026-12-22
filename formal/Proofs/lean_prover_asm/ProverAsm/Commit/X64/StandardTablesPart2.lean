module

public import ProverAsm.Commit.X64.StandardTablesPart1

/-!
# `standard`'s tables' loop: part 2

Part 2 of row `i`, when it has entries (`17 ≤ L`): the span sums over its `n = c2 L` entries from the row's
seventeenth past its first (`partW dim i 2`), into words `512 ..` of the buffer. As part 1's, with the scalar
pointer in RBX and its end in R13, the 4-wide index in R14, its base in RAX and count in RDX: `H2` (`b109`), the
scalar path (`b110`, `SC2`: `b125`, `b126`, `b124`), the 4-wide one (`b112`, `b113`, `b119`, `I42`: `b120`, `A42`:
`b121`, `b122`), the store (`X2`, `b108`), then the copy (`D2`, `b55`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- Part 2's frame words. -/
def p2Offs : List Nat := [48, 112, 32]

/-- Their values: part 2's entries, in words and in bytes less one word, the entry after its 4-wide ones. -/
def p2Vals (P : BitVec 64) (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (c2 (tL dim i)), BitVec.ofNat 64 (8 * c2 (tL dim i) - 8),
    rowP P dim i + BitVec.ofNat 64 (136 + 8 * q4 (c2 (tL dim i)))]

section
variable [Kraken.Labels] [Host]
variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P T : BitVec 64) (i : Nat)

/-- **Along part 2** of row `i`, at sum `x`. -/
structure P2 (x : Nat) (d : MachineData) : Prop extends TRow rt S σ0 dim m0 σ B P T i d where
  buf : Buf d.dmem m0 dim i (512 + x)
  rs : Slots d.dmem m0 rsOffs (rsVals dim i)
  ps : Slots d.dmem m0 p2Offs (p2Vals P dim i)
  s2 : Slots d.dmem m0 s2Offs (s2Vals P dim i)
  hL : 17 ≤ tL dim i
  xlt : x < 256
  rcx : reg d .rcx = BitVec.ofNat 64 x
  rbp : reg d .rbp = BitVec.ofNat 64 (8 * x)
  r10 : reg d .r10 = BitVec.ofNat 64 (q4 (c2 (tL dim i)))
  rdi : reg d .rdi = rowP P dim i + BitVec.ofNat 64 136
  r13 : reg d .r13 = rowP P dim i + BitVec.ofNat 64 (136 + 8 * c2 (tL dim i))
  r12 : reg d .r12 = BitVec.ofNat 64 (8 * (dim - i))
  rsi : reg d .rsi = fbase m0 + BitVec.ofNat 64 440
  r15 : reg d .r15 = rowP P dim i
  mm11 : ∀ j < 4, lane64 (d.zmms.get512 .mm11) j = BitVec.ofNat 64 63
  mm12 : ∀ j < 4, lane64 (d.zmms.get512 .mm12) j = BitVec.ofNat 64 4

/-- **Part 2's head** (`b109`) at sum `x`. -/
structure H2 (x : Nat) (st : MachineState) : Prop extends P2 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b109Offset)

/-- **Sum `x` of part 2 found** (`b108`), in RAX. -/
structure X2 (x : Nat) (st : MachineState) : Prop extends P2 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b108Offset)
  rax : reg st.data .rax = spanW (partW dim i 2) x

/-- **The scalar loop's head** (`b125`) at entry `j`, the XOR of the entries below in RAX. -/
structure SC2 (x j : Nat) (st : MachineState) : Prop extends P2 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b125Offset)
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  rbx : reg st.data .rbx = rowP P dim i + BitVec.ofNat 64 (136 + 8 * j)
  rax : reg st.data .rax = xp (partW dim i 2) x j
  jlt : j < c2 (tL dim i)

/-- **The 4-wide loop's head** (`b120`) at entry `c`. -/
structure I42 (x c : Nat) (st : MachineState) : Prop extends P2 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b120Offset)
  r14 : reg st.data .r14 = BitVec.ofNat 64 c
  rax : reg st.data .rax = rowP P dim i + BitVec.ofNat 64 136
  rdx : reg st.data .rdx = BitVec.ofNat 64 (q4 (c2 (tL dim i)))
  mm0 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = BitVec.ofNat 64 x
  mm2 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm2) j = BitVec.ofNat 64 (c + j)
  acc : X4 st.data = xp (partW dim i 2) x c
  c4 : c % 4 = 0
  clt : c + 4 ≤ q4 (c2 (tL dim i))

/-- **After the 4-wide loop** (`b121`). -/
structure A42 (x : Nat) (st : MachineState) : Prop extends P2 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b121Offset)
  acc : X4 st.data = xp (partW dim i 2) x (q4 (c2 (tL dim i)))

/-- **Row `i`'s buffer full** (`b55`, the copy). -/
structure D2 (st : MachineState) : Prop extends TRow rt S σ0 dim m0 σ B P T i st.data where
  pc : st.pc = Host.addrOf (k + b55Offset)
  buf : Buf st.data.dmem m0 dim i 768
  rs : Slots st.data.dmem m0 rsOffs (rsVals dim i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * (dim - i))
  rsi : reg st.data .rsi = fbase m0 + BitVec.ofNat 64 440
  r15 : reg st.data .r15 = rowP P dim i

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
  {σ : RtState} {B P T : BitVec 64} {i : Nat}

/-- The registers `P2` names. -/
abbrev p2Regs : List Reg64 := [.rcx, .rbp, .r10, .rdi, .r13, .r12, .rsi, .r15]

/-- **`P2` across a block that writes no memory** and keeps its registers and YMM11, YMM12. -/
theorem P2.keep {x : Nat} {d d' : MachineData} (h : P2 rt S σ0 dim m0 σ B P T i x d) (hd : d'.dmem = d.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) (hr : ∀ r ∈ p2Regs, reg d' r = reg d r)
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], ∀ j < 4, lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j) :
    P2 rt S σ0 dim m0 σ B P T i x d' :=
  { h.toTRow.same hd hrsp hdf with
    buf := hd ▸ h.buf
    rs := hd ▸ h.rs
    ps := hd ▸ h.ps
    s2 := hd ▸ h.s2
    hL := h.hL
    xlt := h.xlt
    rcx := (hr .rcx (by simp)).trans h.rcx
    rbp := (hr .rbp (by simp)).trans h.rbp
    r10 := (hr .r10 (by simp)).trans h.r10
    rdi := (hr .rdi (by simp)).trans h.rdi
    r13 := (hr .r13 (by simp)).trans h.r13
    r12 := (hr .r12 (by simp)).trans h.r12
    rsi := (hr .rsi (by simp)).trans h.rsi
    r15 := (hr .r15 (by simp)).trans h.r15
    mm11 := fun j hj => (hv .mm11 (by simp) j hj).trans (h.mm11 j hj)
    mm12 := fun j hj => (hv .mm12 (by simp) j hj).trans (h.mm12 j hj) }

/-- **A part-1 block from the frame** that writes no memory and keeps `P2`'s registers, YMM11 and YMM12. -/
theorem P2.frameV (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P2 rt S σ0 dim m0 σ B P T i x st.data) {b : List Directive} {off : Nat}
    (hb : b.IsInfixAt Host.prog (k + off)) {S0 S' : SState} {e : Exit} (hx : exec b S0 = some (S', e))
    (hm0 : Match (frameEnv m0 st.data) S0 st.data)
    (he : ∀ l, e ≠ .call l) (hpc : st.pc = Host.addrOf (k + off)) (hmem : S'.mem = [])
    (hsp : S'.reg .rsp = some (.ptr 0 8)) {l : List Reg64} (hk : ∀ r ∈ l, S'.reg r = some (.reg r))
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], S'.vreg r = some (mkLanes 8 (Sym.vreg r)))
    {R : MachineState → Prop}
    (cont : ∀ st', Match (frameEnv m0 st.data) S' st'.data →
      PcOk (frameEnv m0 st.data) e (Host.addrOf (k + off + b.length)) st' →
      (∀ r ∈ l, reg st'.data r = reg st.data r) → P2 rt S σ0 dim m0 σ B P T i x st'.data →
      Eventually (step1 Host.exe) R st') (hl : p2Regs ⊆ l := by decide) :
    Eventually (step1 Host.exe) R st := by
  have hwf := frame_wf c h.traj
  refine exec_at hb hx hwf (fun l' hl' => absurd hl' (he l')) hpc hm0 fun st' hm' hpc' => ?_
  have hreg : ∀ r ∈ l, reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  refine cont st' hm' hpc' hreg (h.keep (hm'.dmem_eq hwf hmem) ((hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (fun r hr => hreg r (hl hr))
    fun r hr j hj => lane_kept hm' (hv r hr) (by omega))

omit [Host] in
theorem c2_le {L : Nat} (h : 17 ≤ L) : 1 ≤ c2 L ∧ c2 L ≤ 8 ∧ 16 + c2 L ≤ L ∧ min 24 L = 16 + c2 L ∧ min 16 L = 16 := by
  unfold c2; omega

omit [Host] in
/-- Entry `j` of part 2 in the vector. -/
theorem part2_word {d : DataMem} (h : Scaled d P dim dim 0) (hi : i < dim) {j : Nat} (hj : j < c2 (tL dim i)) :
    W d (rowP P dim i + BitVec.ofNat 64 (136 + 8 * j)) ((partW dim i 2).getD j 0) := by
  simpa using part_word h hi (t := 2) (j := j) (by rw [length_partW2]; exact hj)

/-- **`b124`**: after entry `j` of the scalar loop, the next entry, or the sum found. -/
theorem b124_2 (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : P2 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b124Offset))
    (hdx : reg st.data .rdx = BitVec.ofNat 64 j)
    (hbx : reg st.data .rbx = rowP P dim i + BitVec.ofNat 64 (136 + 8 * j))
    (hax : reg st.data .rax = xp (partW dim i 2) x (j + 1)) (hj : j < c2 (tL dim i)) :
    Eventually (step1 Host.exe) (fun s => X2 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c2 (tL dim i) - j, ∃ j', n' = c2 (tL dim i) - j' ∧ SC2 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c2_le h.hL
  refine h.frameV c (b124_in_code.trans hp.1 (by simp [b124])) u124.run (frameV_match h.rsp)
    (fun _ h => by rw [u124_exit] at h; cases h) hpc u124_mem u124_regs.2.2.1 u124_regs.2.2.2 (hv := u124_vk)
    fun s hm hpc' hreg hP => ?_
  have hrdx : reg s.data .rdx = BitVec.ofNat 64 (j + 1) := (hm.regs .rdx _ u124_regs.2.1).trans (by
    show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
    rw [ap_add, hdx, add_ofNat])
  have hrbx : reg s.data .rbx = rowP P dim i + BitVec.ofNat 64 (136 + 8 * (j + 1)) :=
    (hm.regs .rbx _ u124_regs.1).trans (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rbx) = _
      rw [ap_add, hbx, ptr_add]
      exact congrArg (rowP P dim i + BitVec.ofNat 64 ·) (by omega))
  rw [u124_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rbx)) (.reg .r13)).eval (frameEnv m0 st.data) =
      decide (j + 1 = c2 (tL dim i)) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rbx)) (reg st.data .r13) = _
    simp only [CmpOp.apply, low_W64]
    rw [ap_add, hbx, h.r13, ptr_add, ptr_beq _ (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : j + 1 = c2 (tL dim i)
  · rw [decide_eq_true hfin] at hpc'
    simp only [↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := hpc'.trans (hp.label label_85_at)
      rax := by rw [hreg .rax (by simp), hax, hfin, spanW_eq_xp, length_partW2] })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨_, by omega, j + 1, rfl, { hP with
      pc := by rw [hpc', Nat.add_assoc, b124_next]
      rdx := hrdx
      rbx := hrbx
      rax := (hreg .rax (by simp)).trans hax
      jlt := by omega }⟩)

/-- **An iteration of the scalar loop** (`b125`, `b126`). -/
theorem sc2_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC2 k rt S σ0 dim m0 σ B P T i x j st) :
    Eventually (step1 Host.exe) (fun s => X2 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c2 (tL dim i) - j, ∃ j', n' = c2 (tL dim i) - j' ∧ SC2 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c2_le h.hL
  have hj := h.jlt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  refine h.frameV c (b125_in_code.trans hp.1 (by simp [b125])) u125.run (frameV_match h.rsp)
    (fun _ h => by rw [u125_exit] at h; cases h) h.pc u125_mem u125_regs.1 u125_regs.2 (hv := u125_vk)
    fun s hm hpc hreg hP => ?_
  rw [u125_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .bit .W64 (.reg .rcx) (.reg .rdx))).eval (frameEnv m0 st.data) = !x.testBit j by
    show (!(reg st.data .rcx).getLsbD ((reg st.data .rdx).toNat % 64)) = _
    rw [h.rcx, h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 64 by omega), BitVec.getLsbD_ofNat]
    simp [show j < 64 by omega]] at hpc
  by_cases hbit : x.testBit j
  · simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b126`: XOR in entry `j`.
    have hrow := row_bound hi (by omega) (j := 17 + j) (by omega)
    set a := P + BitVec.ofNat 64 (8 * aOf dim i + (136 + 8 * j)) with ha
    have hwf := window_wf hP.blkP hP.traj (o := 8 * aOf dim i + (136 + 8 * j)) (n := 8) (by omega)
    have hbxa : reg s.data .rbx = a := by rw [hreg .rbx (by simp), h.rbx, rowP_add]
    have hm0 : Match (Env.ofMachine s.data [(a, 8)]) (wordS .rbx) s.data :=
      match_vk (match_ofMachine (m := s.data) (regions := [(a, 8)]) (sregions := [8]) (known := [(.rbx, .ptr 0 0)])
        (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩ ⟨by
          show reg s.data .rbx = a + BitVec.ofInt 64 0
          rw [hbxa, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial) rfl rfl
    refine exec_at (b126_in_code.trans hp.1 (by simp [b126])) u126.run hwf
      (fun _ h => by rw [u126_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b125_next]) hm0 fun s2 hm2 hpc2 => ?_
    obtain ⟨hax2, hbx2, hk2⟩ := u126_regs
    have hreg2 : ∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg s2.data r = reg s.data r := fun r hr => hm2.regs r _ (hk2 r hr)
    have hP2 := hP.keep (hm2.dmem_eq hwf u126_mem) ((hreg2 .rsp (by simp)).trans hP.rsp) hm2.df
      (regs_sub hreg2) fun r hr j hj => lane_kept hm2 (u126_vk r hr) (by omega)
    have hword : (Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)]) = (partW dim i 2).getD j 0 :=
      load_word rfl (by rw [ha, ← rowP_add]; exact part2_word hP.sc hi hj)
    rw [u126_exit] at hpc2
    refine b124_2 hp c hP2 (hpc2.trans (hp.label label_97_at)) ((hreg2 .rdx (by simp)).trans ((hreg .rdx (by simp)).trans
      h.rdx)) ((hm2.regs .rbx _ hbx2).trans ?_) ((hm2.regs .rax _ hax2).trans ?_) hj
    · show a + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ha, ← rowP_add]
    · show BinOp.apply .xor .W64 (reg s.data .rax) ((Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)])) = _
      rw [ap_xor, hword, hreg .rax (by simp), h.rax, xp_succ, sw, ite_eq_left hbit]
  · simp only [hbit, Bool.not_false, ↓reduceIte] at hpc
    exact b124_2 hp c hP (hpc.trans (hp.label label_97_at)) ((hreg .rdx (by simp)).trans h.rdx)
      ((hreg .rbx (by simp)).trans h.rbx) (by
        rw [hreg .rax (by simp), h.rax, xp_succ, sw, ite_eq_right hbit]; exact BitVec.xor_zero.symm) hj

/-- **The scalar loop** runs to the sum. -/
theorem sc2_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC2 k rt S σ0 dim m0 σ B P T i x j st) : Eventually (step1 Host.exe) (X2 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ j, n = c2 (tL dim i) - j ∧ SC2 k rt S σ0 dim m0 σ B P T i x j s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ sc2_step hp c hI) ⟨j, rfl, h⟩

/-- **An iteration of the 4-wide loop** (`b120`). -/
theorem l42_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I42 k rt S σ0 dim m0 σ B P T i x cc st) :
    Eventually (step1 Host.exe) (fun s => A42 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < q4 (c2 (tL dim i)) - cc, ∃ c', n' = q4 (c2 (tL dim i)) - c' ∧ I42 k rt S σ0 dim m0 σ B P T i x c' s) st := by
  have hn := c2_le h.hL
  have hq0 : q4 (c2 (tL dim i)) ≤ c2 (tL dim i) := by unfold q4; omega
  have hlt := h.clt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  have hrow := row_bound hi (by omega) (j := 16 + cc + 4) (by omega)
  set a := P + BitVec.ofNat 64 (8 * aOf dim i + (136 + 8 * cc)) with ha
  let env := Env.ofMachine st.data [(a, 32)]
  have hwf := window_wf h.blkP h.traj (o := 8 * aOf dim i + (136 + 8 * cc)) (n := 32) (by omega)
  have hal : wide2.eval env = env.base 0 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 8)) =
      a + BitVec.ofInt 64 0
    rw [ap_add, ap_mul, h.rax, h.r14, mul8_ofNat, ha, rowP_add, addr_add, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, Nat.add_assoc]
  have hm : Match env (wideS wide2 0) st.data :=
    (match_ofMachine (m := st.data) (regions := [(a, 32)]) (sregions := [32]) (known := []) (labels := []) (bounds := [])
      (aliases := [(wide2, 0, 0)]) ⟨rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩)
      |>.withVReg .mm0 (vecOk_vin' rfl) |>.withVReg .mm1 (vecOk_vin' rfl) |>.withVReg .mm2 (vecOk_vin' rfl)
      |>.withVReg .mm11 (vecOk_vin' rfl) |>.withVReg .mm12 (vecOk_vin' rfl)
  refine exec_at (b120_in_code.trans hp.1 (by simp [b120])) u120.run hwf (fun _ h => by rw [u120_exit] at h; cases h)
    h.pc hm fun s hm' hpc' => ?_
  obtain ⟨h14, hk⟩ := u120_regs
  obtain ⟨h1, h2, hv⟩ := u120_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hvk : ∀ r ∈ [RegMm.mm0, .mm11, .mm12], ∀ j < 8,
      lane64 (s.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j := fun r hr j hj => lane_kept hm' (hv r hr) hj
  have hP := h.toP2.keep (hm'.dmem_eq hwf u120_mem) ((hreg .rsp (by simp)).trans h.rsp) hm'.df (regs_sub hreg)
    fun r hr j hj => hvk r (List.mem_cons_of_mem _ hr) j (by omega)
  have hacc : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j =
      lane64 (st.data.zmms.get512 .mm1) j ^^^ sw (partW dim i 2) x (cc + j) := by
    intro j hj
    rw [lane_lit hm' h1 (by omega), vlaneAt_map_range hj]
    show lane64 (env.zmms .mm1) j ^^^ (sel4 j).eval env = _
    rw [sel4_eval (X := BitVec.ofNat 64 x) (c := cc + j) (h.mm0 j hj) (h.mm2 j hj) (by omega) (h.mm11 j hj),
      BitVec.getLsbD_ofNat]
    simp only [show cc + j < 64 by omega, decide_true, Bool.true_and, sw]
    split
    · rw [load_at rfl (x := (partW dim i 2).getD (cc + j) 0) (by
        show W st.data.dmem (a + BitVec.ofNat 64 (8 * j)) _
        rw [ha, addr_add,
          show 8 * aOf dim i + (136 + 8 * cc) + 8 * j = 8 * aOf dim i + (136 + 8 * (cc + j)) by ring, ← rowP_add]
        exact part2_word h.sc hi (by omega))]
      rfl
    · rfl
  have hX : X4 s.data = xp (partW dim i 2) x (cc + 4) := by
    rw [xp_add4, ← h.acc]
    simp only [X4, hacc 0 (by decide), hacc 1 (by decide), hacc 2 (by decide), hacc 3 (by decide), Nat.add_zero]
    ac_rfl
  rw [u120_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .r14)))).eval env =
      !decide (q4 (c2 (tL dim i)) = 4 + cc) by
    show (!CmpOp.apply .eq .W64 (reg st.data .rdx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r14))) = _
    rw [h.rdx, ap_add, h.r14, add_ofNat, eq_ofNat (by omega) (by omega)]] at hpc'
  by_cases hfin : q4 (c2 (tL dim i)) = 4 + cc
  · rw [decide_eq_true hfin] at hpc'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := by rw [hpc', Nat.add_assoc, b120_next]
      acc := by rw [hX, hfin, Nat.add_comm] })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.not_false, ↓reduceIte] at hpc'
    have h4 := h.c4
    have hq4 : q4 (c2 (tL dim i)) % 4 = 0 := by unfold q4; omega
    exact .done _ (.inr ⟨_, by omega, cc + 4, rfl, { hP with
      pc := hpc'.trans (hp.label label_95_at)
      r14 := (hm'.regs .r14 _ h14).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r14) = _
        rw [ap_add, h.r14, add_ofNat, Nat.add_comm])
      rax := (hreg .rax (by simp)).trans h.rax
      rdx := (hreg .rdx (by simp)).trans h.rdx
      mm0 := fun j hj => (hvk .mm0 (by simp) j (by omega)).trans (h.mm0 j hj)
      mm2 := fun j hj => by
        rw [lane_lit hm' h2 (by omega), vlaneAt_map_range hj]
        show BinOp.apply .add .W64 (lane64 (env.zmms .mm12) j) (lane64 (env.zmms .mm2) j) = _
        rw [ap_add, show env.zmms = fun r => st.data.zmms.get512 r from rfl, h.mm12 j hj, h.mm2 j hj, add_ofNat]
        exact congrArg _ (by omega)
      acc := hX
      c4 := by omega
      clt := by omega }⟩)

/-- **The 4-wide loop** runs to `b121`. -/
theorem l42_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I42 k rt S σ0 dim m0 σ B P T i x cc st) : Eventually (step1 Host.exe) (A42 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ cc, n = q4 (c2 (tL dim i)) - cc ∧ I42 k rt S σ0 dim m0 σ B P T i x cc s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ l42_step hp c hI) ⟨cc, rfl, h⟩

/-- **`b121`**: the four lanes' XOR, then the scalar loop for the rest, or `b122` to the store. -/
theorem a42_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : A42 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X2 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c2_le h.hL
  have hq0 : q4 (c2 (tL dim i)) ≤ c2 (tL dim i) := by unfold q4; omega
  have hm : Match (frameEnv m0 st.data) redS st.data :=
    match_vk ((frame_match h.rsp).withVReg .mm1 (vecOk_vin' rfl)) rfl rfl
  refine h.frameV c (b121_in_code.trans hp.1 (by simp [b121])) u121.run hm (fun _ h => by rw [u121_exit] at h; cases h)
    h.pc u121_mem u121_regs.2.2.2.1 u121_regs.2.2.2.2 (hv := u121_vk) fun s hm' hpc hreg hP => ?_
  obtain ⟨hax, hbx, hdx, -, -⟩ := u121_regs
  have hrax : reg s.data .rax = xp (partW dim i 2) x (q4 (c2 (tL dim i))) :=
    (hm'.regs .rax _ hax).trans (red4_eval.trans h.acc)
  rw [u121_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .eq .W64 (.load 0 56 8) (.reg .r10))).eval (frameEnv m0 st.data) =
      !decide (c2 (tL dim i) = q4 (c2 (tL dim i))) by
    show (!CmpOp.apply .eq .W64 ((frameEnv m0 st.data).load 0 56 8) (reg st.data .r10)) = _
    rw [show (frameEnv m0 st.data).load 0 56 8 = _ from frame_load (o := 48) h.ps.head, h.r10,
      eq_ofNat (by omega) (by omega)]] at hpc
  by_cases hfin : c2 (tL dim i) = q4 (c2 (tL dim i))
  · rw [decide_eq_true hfin] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b122`: to the store.
    refine hP.frameV c (b122_in_code.trans hp.1 (by simp [b122])) u122.run (frameV_match hP.rsp)
      (fun _ h => by rw [u122_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b121_next]) u122_mem u122_regs.1
      u122_regs.2 (hv := u122_vk) fun s2 _ hpc2 hreg2 hP2 => ?_
    rw [u122_exit] at hpc2
    exact .done _ { hP2 with
      pc := hpc2.trans (hp.label label_85_at)
      rax := by rw [hreg2 .rax (by simp), hrax, ← hfin, spanW_eq_xp, length_partW2] }
  · rw [decide_eq_false hfin] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    exact sc2_loop hp c { hP with
      pc := hpc.trans (hp.label label_98_at)
      rdx := (hm'.regs .rdx _ hdx).trans h.r10
      rbx := (hm'.regs .rbx _ hbx).trans (frame_load (o := 32) h.ps.tail.tail.head)
      rax := hrax
      jlt := by omega }

/-- **`b119`**: the 4-wide loop's lanes, base and count, then its head at entry `0`. -/
theorem b119_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P2 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b119Offset))
    (hax : reg st.data .rax = BitVec.ofNat 64 0) (h14 : reg st.data .r14 = BitVec.ofNat 64 0)
    (hmm0 : lane64 (st.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x) (h4 : 4 ≤ q4 (c2 (tL dim i))) :
    Eventually (step1 Host.exe) (X2 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c2_le h.hL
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
  refine exec_at_ro (b119_in_code.trans hp.1 (by simp [b119])) u119.run hwf (fun _ h => by rw [u119_exit] at h; cases h)
    hpc hm fun s hm' hpc' => ?_
  obtain ⟨hax', hdx', hsp, hk⟩ := u119_regs
  obtain ⟨hv2, hv0, hv1⟩ := u119_vregs
  have hreg : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hP := h.keep (hm'.dmem_eq_ro hwf u119_mem) ((hm'.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (regs_sub hreg)
    fun r hr j hj => lane_kept' hm' rfl (u119_vk r hr) (by omega)
  have hr14 : (Sym.reg .r14).eval (roEnv st.data [(frameLo m0, 6648)] lanesTables) = BitVec.ofNat 64 0 := h14
  have h96 := h.s2.tail.tail.head
  rw [show min 16 (tL dim i) = 16 from hn.2.2.2.2] at h96
  simp only [PcOk, u119_exit] at hpc'
  refine (l42_loop hp c (cc := 0) { hP with
    pc := by rw [hpc', Nat.add_assoc, b119_next]
    r14 := (hreg .r14 (by simp)).trans h14
    rax := (hm'.regs .rax _ hax').trans (load_frame (o := 96) rfl h96)
    rdx := (hm'.regs .rdx _ hdx').trans (load_frame (o := 264) rfl h.s2.tail.tail.tail.head)
    mm0 := fun j hj => by
      rw [lane_lit hm' hv0 (by omega)]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact hmm0
    mm2 := fun j hj => by
      rw [lane_lit hm' hv2 (by omega)]
      match j, hj with
      | 0, _ => exact hr14
      | 1, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr14).trans (or_lane 0 (by omega) (by decide) 1 (by decide))
      | 2, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr14).trans (or_lane 0 (by omega) (by decide) 2 (by decide))
      | 3, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr14).trans (or_lane 0 (by omega) (by decide) 3 (by decide))
    acc := by
      have hl : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j = 0 := fun j hj => by
        rw [lane_lit hm' hv1 (by omega)]
        match j, hj with
        | 0, _ => exact hax
        | 1, _ | 2, _ | 3, _ => rfl
      simp only [X4, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), BitVec.xor_self]
      rfl
    c4 := rfl
    clt := by omega }).bind fun _ hA => a42_ok hp c hA

/-- **Part 2's head** (`b109`): the scalar path (`b110`) or the 4-wide one (`b112`, `b113`, `b119`), to the sum. -/
theorem head2_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H2 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X2 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c2_le h.hL
  refine h.frameV c (b109_in_code.trans hp.1 (by simp [b109])) u109.run (frameV_match h.rsp)
    (fun _ h => by rw [u109_exit] at h; cases h) h.pc u109_mem u109_regs.2.1 u109_regs.2.2 (hv := u109_vk)
    fun s hm hpc hreg hP => ?_
  have h112 : (frameEnv m0 st.data).load 0 120 8 = BitVec.ofNat 64 (8 * c2 (tL dim i) - 8) :=
    frame_load (o := 112) h.ps.tail.head
  have hrax : reg s.data .rax = BitVec.ofNat 64 (8 * c2 (tL dim i) - 8) := (hm.regs .rax _ u109_regs.1).trans h112
  rw [u109_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .ult .W64 (.load 0 120 8) (.lit 24))).eval (frameEnv m0 st.data) =
      !decide (8 * c2 (tL dim i) - 8 < 24) by
    show (!CmpOp.apply .ult .W64 ((frameEnv m0 st.data).load 0 120 8) (BitVec.ofNat 64 24)) = _
    rw [h112, ult_ofNat (by omega) (by omega)]] at hpc
  by_cases hs : 8 * c2 (tL dim i) - 8 < 24
  · rw [decide_eq_true hs] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b110`: the scalar loop from entry `0`.
    refine hP.frameV c (b110_in_code.trans hp.1 (by simp [b110])) u110.run (frameV_match hP.rsp)
      (fun _ h => by rw [u110_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b109_next]) u110_mem u110_regs.2.2.2.1
      u110_regs.2.2.2.2 (hv := u110_vk) fun s2 hm2 hpc2 hreg2 hP2 => ?_
    rw [u110_exit] at hpc2
    exact sc2_loop hp c (j := 0) { hP2 with
      pc := hpc2.trans (hp.label label_98_at)
      rdx := hm2.regs .rdx _ u110_regs.2.2.1
      rbx := (hm2.regs .rbx _ u110_regs.2.1).trans ((hreg .rdi (by simp)).trans h.rdi)
      rax := hm2.regs .rax _ u110_regs.1
      jlt := by omega }
  · rw [decide_eq_false hs] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    -- `b112`: the 16-wide loop never runs.
    refine hP.frameV c (b112_in_code.trans hp.1 (by simp [b112])) u112.run (frameV_match hP.rsp)
      (fun _ h => by rw [u112_exit] at h; cases h) (hpc.trans (hp.label label_88_at)) u112_mem u112_regs.1 u112_regs.2
      (hv := u112_vk) fun s2 hm2 hpc2 hreg2 hP2 => ?_
    have hmm0 : lane64 (s2.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x :=
      (lane_lit hm2 u112_vregs (j := 0) (by omega)).trans hP.rcx
    rw [u112_exit] at hpc2
    simp only [PcOk] at hpc2
    rw [show (SBool.not (.cmp .ult .W64 (.reg .rax) (.lit 120))).eval (frameEnv m0 s.data) = false by
      show (!CmpOp.apply .ult .W64 (reg s.data .rax) (BitVec.ofNat 64 120)) = _
      rw [hrax, ult_ofNat (by omega) (by omega), decide_eq_true (by omega)]; rfl] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    -- `b113`
    refine hP2.frameV c (b113_in_code.trans hp.1 (by simp [b113])) u113.run
      ((frameV_match hP2.rsp).withVReg .mm0 (vecOk_vin' rfl)) (fun _ h => by rw [u113_exit] at h; cases h)
      (by rw [hpc2, Nat.add_assoc, b112_next]) u113_mem u113_regs.2.1 u113_regs.2.2.2 (hv := u113_vk)
      fun s3 hm3 hpc3 _ hP3 => ?_
    rw [u113_exit] at hpc3
    exact b119_ok hp c hP3 (hpc3.trans (hp.label label_94_at)) (hm3.regs .rax _ u113_regs.1)
      (hm3.regs .r14 _ u113_regs.2.2.1) ((lane_kept hm3 u113_mm0 (by omega)).trans hmm0) (by unfold q4; omega)

/-- **`b108`**: sum `x` into word `512 + x` of the buffer, then the head at `x + 1`, or the copy. -/
theorem x2_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : X2 k rt S σ0 dim m0 σ B P T i x st) :
    Eventually (step1 Host.exe) (fun s => H2 k rt S σ0 dim m0 σ B P T i (x + 1) s ∨
      D2 k rt S σ0 dim m0 σ B P T i s) st := by
  have hx := h.xlt
  have hf := c.fbase_toNat
  have := c.rsp
  have hwf := slot_wf c h.traj (u := 512 + x) (by omega)
  have hm := slot_match (m0 := m0) h.rsp (r := .rbp) (o := 4536) (u := 512 + x) (x := x) (by norm_num) (by norm_num)
    h.rbp (by omega)
  refine exec_at (b108_in_code.trans hp.1 (by simp [b108])) u108.run hwf (fun _ h => by rw [u108_exit] at h; cases h)
    h.pc hm fun s hm' hpc' => ?_
  obtain ⟨hcx, hsp, hbp, hk⟩ := u108_regs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hs := same_r1 hm' hwf.toWFRo (a := fbase m0 + BitVec.ofNat 64 (440 + 8 * (512 + x))) (n := 8) rfl
    (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) (by rw [u108_mem]; decide)
  have hk' := hm'.kept_ro hwf.toWFRo
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hw : W s.data.dmem (fbase m0 + BitVec.ofNat 64 (440 + 8 * (512 + x))) ((tW dim i).getD (512 + x) 0) := by
    have := W_of_findWrite hm' (r := 1) (n := 8) (b := fbase m0 + BitVec.ofNat 64 (440 + 8 * (512 + x))) rfl (off := 0)
      (by omega) (v := .reg .rax) (by rw [u108_mem]; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (Sym.reg .rax).eval (slotEnv m0 st.data (512 + x)) = reg st.data .rax from rfl, h.rax,
      ← tW_getD (t := 2) (by omega) hx, show 256 * 2 + x = 512 + x by omega] at this
    exact this
  have hT := h.toTRow.store c (u := 512 + x) (by omega) hs hk' hrsp hm'.df
  have hB := h.buf.write c (u := 512 + x) (by omega) hs hw
  have hrs := h.rs.keep_buf c (u := 512 + x) (by omega) hs (by decide)
  have hps := h.ps.keep_buf c (u := 512 + x) (by omega) hs (by decide)
  have hs2 := h.s2.keep_buf c (u := 512 + x) (by omega) hs (by decide)
  rw [u108_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rbp)) (.lit 2048)).eval
      (slotEnv m0 st.data (512 + x)) = decide (x + 1 = 256) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rbp)) (BitVec.ofNat 64 2048) = _
    rw [ap_add, h.rbp, add_ofNat, eq_ofNat (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : x + 1 = 256
  · rw [decide_eq_true hfin] at hpc'
    simp only [↓reduceIte] at hpc'
    exact .done _ (.inr { hT with
      pc := hpc'.trans (hp.label label_47_at)
      buf := by rw [show 768 = 512 + (x + 1) by omega]; exact hB
      rs := hrs
      r12 := (hreg .r12 (by simp)).trans h.r12
      rsi := (hreg .rsi (by simp)).trans h.rsi
      r15 := (hreg .r15 (by simp)).trans h.r15 })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hT with
      pc := by rw [hpc', Nat.add_assoc, b108_next]
      buf := hB
      rs := hrs
      ps := hps
      s2 := hs2
      hL := h.hL
      xlt := by omega
      rcx := (hm'.regs .rcx _ hcx).trans (by
        show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
        rw [ap_add, h.rcx, add_ofNat])
      rbp := (hm'.regs .rbp _ hbp).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rbp) = _
        rw [ap_add, h.rbp, add_ofNat]
        exact congrArg _ (by omega))
      r10 := (hreg .r10 (by simp)).trans h.r10
      rdi := (hreg .rdi (by simp)).trans h.rdi
      r13 := (hreg .r13 (by simp)).trans h.r13
      r12 := (hreg .r12 (by simp)).trans h.r12
      rsi := (hreg .rsi (by simp)).trans h.rsi
      r15 := (hreg .r15 (by simp)).trans h.r15
      mm11 := fun j hj => (lane_kept hm' (u108_vk .mm11 (by simp)) (by omega)).trans (h.mm11 j hj)
      mm12 := fun j hj => (lane_kept hm' (u108_vk .mm12 (by simp)) (by omega)).trans (h.mm12 j hj) })

/-- **Part 2** from its head at sum `x` to the copy. -/
theorem part2_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H2 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st :=
  Sym.loop (fun n s => ∃ x, n = 256 - x ∧ H2 k rt S σ0 dim m0 σ B P T i x s)
    (fun _ _ ⟨x, hn, hI⟩ => (head2_ok hp c hI).bind fun _ hX => (x2_ok hp c hX).mono fun _ h' =>
      h'.elim (fun hH => .inr ⟨_, by have := hI.xlt; omega, x + 1, rfl, hH⟩) .inl) ⟨x, rfl, h⟩

end

end

end ProverAsm.Commit.X64.Standard
