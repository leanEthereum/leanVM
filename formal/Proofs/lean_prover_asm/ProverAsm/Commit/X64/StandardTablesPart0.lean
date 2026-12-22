module

public import ProverAsm.Commit.X64.StandardTablesRow

/-!
# `standard`'s tables' loop: part 0

Part 0 of row `i` is the span sums over its first `n = c0 L` entries past the first (`partW dim i 0`), for each `x`
below 256, into word `x` of the buffer. For each `x` (`H0`, `b63`): when `n ≤ 3`, the scalar loop (`b64`, then
`SC0`: `b79` tests bit `j` of `x`, `b80` XORs in entry `j`, `b78` steps); else `b66`, `b67`, `b73` set up the 4-wide
loop (`I40`, `b74`) over the first `q4 n` entries, `b75` folds its lanes and goes on with the scalar loop for the
rest, or `b76` to the store. `b62` (`X0`) stores the sum and goes to `x + 1`, or after `x = 255` to `b82` (`D0`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- Part 0's frame words that `b60` sets. -/
def p0Offs : List Nat := [32, 24, 80, 72, 208, 136]

/-- Their values: part 0's entries less one, its entries, its 4-wide entries and the entry after them, its entries,
the mask `2^62 - 4`. -/
def p0Vals (P : BitVec 64) (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (c0 (tL dim i) - 1), BitVec.ofNat 64 (c0 (tL dim i)), BitVec.ofNat 64 (q4 (c0 (tL dim i))),
    rowP P dim i + BitVec.ofNat 64 (8 + 8 * q4 (c0 (tL dim i))), BitVec.ofNat 64 (c0 (tL dim i)),
    BitVec.ofNat 64 4611686018427387900]

section
variable [Kraken.Labels] [Host]
variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P T : BitVec 64) (i : Nat)

/-- **Along part 0** of row `i`, at sum `x`: the buffer's first `x` words, the frame words of the row and of its
parts, the sum's registers, YMM11 and YMM12 the lanes `63` and `4`. -/
structure P0 (x : Nat) (d : MachineData) : Prop extends TRow rt S σ0 dim m0 σ B P T i d where
  buf : Buf d.dmem m0 dim i x
  rs : Slots d.dmem m0 rsOffs (rsVals dim i)
  ps : Slots d.dmem m0 p0Offs (p0Vals P dim i)
  s1 : 9 ≤ tL dim i → Slots d.dmem m0 s1Offs (s1Vals (tL dim i))
  s2 : 17 ≤ tL dim i → Slots d.dmem m0 s2Offs (s2Vals P dim i)
  hL : 1 ≤ tL dim i
  xlt : x < 256
  rcx : reg d .rcx = BitVec.ofNat 64 x
  r9 : reg d .r9 = BitVec.ofNat 64 (8 * x)
  rbx : reg d .rbx = BitVec.ofNat 64 (q4 (c0 (tL dim i)))
  r8 : reg d .r8 = rowP P dim i + BitVec.ofNat 64 (8 + 8 * c0 (tL dim i))
  r15 : reg d .r15 = rowP P dim i
  rsi : reg d .rsi = rowP P dim i + BitVec.ofNat 64 (8 + 8 * c0 (tL dim i))
  rbp : 9 ≤ tL dim i → reg d .rbp = BitVec.ofNat 64 (q4 (c1 (tL dim i)))
  mm11 : ∀ j < 4, lane64 (d.zmms.get512 .mm11) j = BitVec.ofNat 64 63
  mm12 : ∀ j < 4, lane64 (d.zmms.get512 .mm12) j = BitVec.ofNat 64 4

/-- **Part 0's head** (`b63`) at sum `x`. -/
structure H0 (x : Nat) (st : MachineState) : Prop extends P0 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b63Offset)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (c0 (tL dim i) - 1)

/-- **Sum `x` of part 0 found** (`b62`), in R12. -/
structure X0 (x : Nat) (st : MachineState) : Prop extends P0 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b62Offset)
  r12 : reg st.data .r12 = spanW (partW dim i 0) x

/-- **The scalar loop's head** (`b79`) at entry `j`, the XOR of the entries below in R12. -/
structure SC0 (x j : Nat) (st : MachineState) : Prop extends P0 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b79Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 j
  rdx : reg st.data .rdx = rowP P dim i + BitVec.ofNat 64 (8 + 8 * j)
  r12 : reg st.data .r12 = xp (partW dim i 0) x j
  jlt : j < c0 (tL dim i)

/-- **The 4-wide loop's head** (`b74`) at entry `c`: the lanes of YMM0 `x`, of YMM2 `c ..`, YMM1's XOR that of the
entries below. -/
structure I40 (x c : Nat) (st : MachineState) : Prop extends P0 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b74Offset)
  r13 : reg st.data .r13 = BitVec.ofNat 64 c
  mm0 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = BitVec.ofNat 64 x
  mm2 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm2) j = BitVec.ofNat 64 (c + j)
  acc : X4 st.data = xp (partW dim i 0) x c
  c4 : c % 4 = 0
  clt : c + 4 ≤ q4 (c0 (tL dim i))

/-- **After the 4-wide loop** (`b75`). -/
structure A40 (x : Nat) (st : MachineState) : Prop extends P0 rt S σ0 dim m0 σ B P T i x st.data where
  pc : st.pc = Host.addrOf (k + b75Offset)
  acc : X4 st.data = xp (partW dim i 0) x (q4 (c0 (tL dim i)))

/-- **Part 0 done** (`b82`): the buffer's first 256 words. -/
structure D0 (st : MachineState) : Prop extends TRow rt S σ0 dim m0 σ B P T i st.data where
  pc : st.pc = Host.addrOf (k + b82Offset)
  buf : Buf st.data.dmem m0 dim i 256
  rs : Slots st.data.dmem m0 rsOffs (rsVals dim i)
  ps : Slots st.data.dmem m0 p0Offs (p0Vals P dim i)
  s1 : 9 ≤ tL dim i → Slots st.data.dmem m0 s1Offs (s1Vals (tL dim i))
  s2 : 17 ≤ tL dim i → Slots st.data.dmem m0 s2Offs (s2Vals P dim i)
  hL : 1 ≤ tL dim i
  r15 : reg st.data .r15 = rowP P dim i
  rsi : reg st.data .rsi = rowP P dim i + BitVec.ofNat 64 (8 + 8 * c0 (tL dim i))
  rbp : 9 ≤ tL dim i → reg st.data .rbp = BitVec.ofNat 64 (q4 (c1 (tL dim i)))

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
  {σ : RtState} {B P T : BitVec 64} {i : Nat}

/-- The registers `P0` names. -/
abbrev p0Regs : List Reg64 := [.rcx, .r9, .rbx, .r8, .r15, .rsi, .rbp]

/-- **`P0` across a block that writes no memory** and keeps its registers and YMM11, YMM12. -/
theorem P0.keep {x : Nat} {d d' : MachineData} (h : P0 rt S σ0 dim m0 σ B P T i x d) (hd : d'.dmem = d.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) (hr : ∀ r ∈ p0Regs, reg d' r = reg d r)
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], ∀ j < 4, lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j) :
    P0 rt S σ0 dim m0 σ B P T i x d' :=
  { h.toTRow.same hd hrsp hdf with
    buf := hd ▸ h.buf
    rs := hd ▸ h.rs
    ps := hd ▸ h.ps
    s1 := fun hl => hd ▸ h.s1 hl
    s2 := fun hl => hd ▸ h.s2 hl
    hL := h.hL
    xlt := h.xlt
    rcx := (hr .rcx (by simp)).trans h.rcx
    r9 := (hr .r9 (by simp)).trans h.r9
    rbx := (hr .rbx (by simp)).trans h.rbx
    r8 := (hr .r8 (by simp)).trans h.r8
    r15 := (hr .r15 (by simp)).trans h.r15
    rsi := (hr .rsi (by simp)).trans h.rsi
    rbp := fun hl => (hr .rbp (by simp)).trans (h.rbp hl)
    mm11 := fun j hj => (hv .mm11 (by simp) j hj).trans (h.mm11 j hj)
    mm12 := fun j hj => (hv .mm12 (by simp) j hj).trans (h.mm12 j hj) }

/-- **A part-0 block from the frame** that writes no memory and keeps `P0`'s registers, YMM11 and YMM12. -/
theorem P0.frameV (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P0 rt S σ0 dim m0 σ B P T i x st.data) {b : List Directive} {off : Nat}
    (hb : b.IsInfixAt Host.prog (k + off)) {S0 S' : SState} {e : Exit} (hx : exec b S0 = some (S', e))
    (hm0 : Match (frameEnv m0 st.data) S0 st.data)
    (he : ∀ l, e ≠ .call l) (hpc : st.pc = Host.addrOf (k + off)) (hmem : S'.mem = [])
    (hsp : S'.reg .rsp = some (.ptr 0 8)) {l : List Reg64} (hk : ∀ r ∈ l, S'.reg r = some (.reg r))
    (hv : ∀ r ∈ [RegMm.mm11, .mm12], S'.vreg r = some (mkLanes 8 (Sym.vreg r)))
    {R : MachineState → Prop}
    (cont : ∀ st', Match (frameEnv m0 st.data) S' st'.data →
      PcOk (frameEnv m0 st.data) e (Host.addrOf (k + off + b.length)) st' →
      (∀ r ∈ l, reg st'.data r = reg st.data r) → P0 rt S σ0 dim m0 σ B P T i x st'.data →
      Eventually (step1 Host.exe) R st') (hl : p0Regs ⊆ l := by decide) :
    Eventually (step1 Host.exe) R st := by
  have hwf := frame_wf c h.traj
  refine exec_at hb hx hwf (fun l' hl' => absurd hl' (he l')) hpc hm0 fun st' hm' hpc' => ?_
  have hreg : ∀ r ∈ l, reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  refine cont st' hm' hpc' hreg (h.keep (hm'.dmem_eq hwf hmem) ((hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (fun r hr => hreg r (hl hr))
    fun r hr j hj => lane_kept hm' (hv r hr) (by omega))

omit [Host] in
/-- Row `i`'s entries up to `1 + j` are words of the vector. -/
theorem row_bound {dim i j : Nat} (hi : i < dim) (hd : dim < 64) (hj : j ≤ tL dim i) :
    aOf dim i + 1 + j ≤ nOf dim := by
  have h1 := aOf_succ dim i
  have h2 := aOf_mono dim (show i + 1 ≤ dim by omega)
  rw [aOf_self dim hd] at h2
  unfold tL at hj
  omega


omit [Host] in
theorem regs_sub {l l' : List Reg64} {f : Reg64 → Prop} (hk : ∀ r ∈ l', f r) (h : l ⊆ l' := by decide) :
    ∀ r ∈ l, f r := fun r hr => hk r (h hr)

omit [Host] in
theorem c0_le (L : Nat) : c0 L ≤ 8 ∧ c0 L ≤ L := by unfold c0; omega

omit [Host] in
theorem xp_add4 (ws : List (BitVec 64)) (x c : Nat) : xp ws x (c + 4) =
    xp ws x c ^^^ sw ws x c ^^^ sw ws x (c + 1) ^^^ sw ws x (c + 2) ^^^ sw ws x (c + 3) := by
  rw [show c + 4 = c + 3 + 1 from rfl, xp_succ, show c + 3 = c + 2 + 1 from rfl, xp_succ,
    show c + 2 = c + 1 + 1 from rfl, xp_succ, xp_succ]

omit [Host] in
/-- Entry `j` of part 0 in the vector. -/
theorem part0_word {d : DataMem} (h : Scaled d P dim dim 0) (hi : i < dim) {j : Nat} (hj : j < c0 (tL dim i)) :
    W d (rowP P dim i + BitVec.ofNat 64 (8 + 8 * j)) ((partW dim i 0).getD j 0) := by
  simpa using part_word h hi (t := 0) (j := j) (by rw [length_partW0]; exact hj)

omit [Host] in
theorem rowP_add (P : BitVec 64) (dim i n : Nat) :
    rowP P dim i + BitVec.ofNat 64 n = P + BitVec.ofNat 64 (8 * aOf dim i + n) := addr_add _ _ _

/-- **`b78`**: after entry `j` of the scalar loop, the next entry, or the sum found. -/
theorem b78_0 (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : P0 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b78Offset))
    (hax : reg st.data .rax = BitVec.ofNat 64 j)
    (hdx : reg st.data .rdx = rowP P dim i + BitVec.ofNat 64 (8 + 8 * j))
    (h12 : reg st.data .r12 = xp (partW dim i 0) x (j + 1)) (hj : j < c0 (tL dim i)) :
    Eventually (step1 Host.exe) (fun s => X0 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c0 (tL dim i) - j, ∃ j', n' = c0 (tL dim i) - j' ∧ SC0 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c0_le (tL dim i)
  have hq0 : q4 (c0 (tL dim i)) ≤ c0 (tL dim i) := by unfold q4; omega
  refine h.frameV c (b78_in_code.trans hp.1 (by simp [b78])) u78.run (frameV_match h.rsp)
    (fun _ h => by rw [u78_exit] at h; cases h) hpc u78_mem u78_regs.2.2.1 u78_regs.2.2.2 (hv := u78_vk)
    fun s hm hpc' hreg hP => ?_
  have hrax : reg s.data .rax = BitVec.ofNat 64 (j + 1) := (hm.regs .rax _ u78_regs.1).trans (by
    show BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1) = _
    rw [ap_add, hax, add_ofNat])
  have hrdx : reg s.data .rdx = rowP P dim i + BitVec.ofNat 64 (8 + 8 * (j + 1)) := (hm.regs .rdx _ u78_regs.2.1).trans (by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rdx) = _
    rw [ap_add, hdx, ptr_add]
    exact congrArg (rowP P dim i + BitVec.ofNat 64 ·) (by omega))
  rw [u78_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.reg .r8)).eval (frameEnv m0 st.data) =
      decide (j + 1 = c0 (tL dim i)) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rdx)) (reg st.data .r8) = _
    simp only [CmpOp.apply, low_W64]
    rw [ap_add, hdx, h.r8, ptr_add, ptr_beq _ (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : j + 1 = c0 (tL dim i)
  · simp only [hfin, decide_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := hpc'.trans (hp.label label_51_at)
      r12 := by rw [hreg .r12 (by simp), h12, hfin, spanW_eq_xp, length_partW0] })
  · simp only [hfin, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨_, by omega, j + 1, rfl, { hP with
      pc := by rw [hpc', Nat.add_assoc, b78_next]
      rax := hrax
      rdx := hrdx
      r12 := (hreg .r12 (by simp)).trans h12
      jlt := by omega }⟩)

/-- **An iteration of the scalar loop** (`b79`, `b80`): entry `j` XORed in where bit `j` of `x` is set. -/
theorem sc0_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC0 k rt S σ0 dim m0 σ B P T i x j st) :
    Eventually (step1 Host.exe) (fun s => X0 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < c0 (tL dim i) - j, ∃ j', n' = c0 (tL dim i) - j' ∧ SC0 k rt S σ0 dim m0 σ B P T i x j' s) st := by
  have hn := c0_le (tL dim i)
  have hq0 : q4 (c0 (tL dim i)) ≤ c0 (tL dim i) := by unfold q4; omega
  have hj := h.jlt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  refine h.frameV c (b79_in_code.trans hp.1 (by simp [b79])) u79.run (frameV_match h.rsp)
    (fun _ h => by rw [u79_exit] at h; cases h) h.pc u79_mem u79_regs.1 u79_regs.2 (hv := u79_vk)
    fun s hm hpc hreg hP => ?_
  rw [u79_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .bit .W64 (.reg .rcx) (.reg .rax))).eval (frameEnv m0 st.data) = !x.testBit j by
    show (!(reg st.data .rcx).getLsbD ((reg st.data .rax).toNat % 64)) = _
    rw [h.rcx, h.rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 64 by omega), BitVec.getLsbD_ofNat]
    simp [show j < 64 by omega]] at hpc
  by_cases hbit : x.testBit j
  · simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b80`: XOR in entry `j`.
    have hrow := row_bound hi (by omega) (j := j + 1) (by omega)
    set a := P + BitVec.ofNat 64 (8 * aOf dim i + (8 + 8 * j)) with ha
    have hwf := window_wf hP.blkP hP.traj (o := 8 * aOf dim i + (8 + 8 * j)) (n := 8) (by omega)
    have hdxa : reg s.data .rdx = a := by rw [hreg .rdx (by simp), h.rdx, rowP_add]
    have hm0 : Match (Env.ofMachine s.data [(a, 8)]) (wordS .rdx) s.data :=
      match_vk (match_ofMachine (m := s.data) (regions := [(a, 8)]) (sregions := [8]) (known := [(.rdx, .ptr 0 0)])
        (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩ ⟨by
          show reg s.data .rdx = a + BitVec.ofInt 64 0
          rw [hdxa, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial) rfl rfl
    refine exec_at (b80_in_code.trans hp.1 (by simp [b80])) u80.run hwf (fun _ h => by rw [u80_exit] at h; cases h)
      (by rw [hpc, Nat.add_assoc, b79_next]) hm0 fun s2 hm2 hpc2 => ?_
    obtain ⟨hdx2, h122, hk2⟩ := u80_regs
    have hreg2 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        reg s2.data r = reg s.data r := fun r hr => hm2.regs r _ (hk2 r hr)
    have hP2 := hP.keep (hm2.dmem_eq hwf u80_mem) ((hreg2 .rsp (by simp)).trans hP.rsp) hm2.df
      (regs_sub hreg2) fun r hr j hj => lane_kept hm2 (u80_vk r hr) (by omega)
    have hword : (Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)]) = (partW dim i 0).getD j 0 :=
      load_word rfl (by rw [ha, ← rowP_add]; exact part0_word hP.sc hi hj)
    rw [u80_exit] at hpc2
    refine b78_0 hp c hP2 (hpc2.trans (hp.label label_63_at)) ((hreg2 .rax (by simp)).trans ((hreg .rax (by simp)).trans
      h.rax)) ((hm2.regs .rdx _ hdx2).trans ?_) ((hm2.regs .r12 _ h122).trans ?_) hj
    · show a + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ha, ← rowP_add]
    · show BinOp.apply .xor .W64 (reg s.data .r12) ((Sym.load 0 0 8).eval (Env.ofMachine s.data [(a, 8)])) = _
      rw [ap_xor, hword, hreg .r12 (by simp), h.r12, xp_succ, sw, ite_eq_left hbit]
  · simp only [hbit, Bool.not_false, ↓reduceIte] at hpc
    exact b78_0 hp c hP (hpc.trans (hp.label label_63_at)) ((hreg .rax (by simp)).trans h.rax)
      ((hreg .rdx (by simp)).trans h.rdx) (by rw [hreg .r12 (by simp), h.r12, xp_succ, sw, ite_eq_right hbit]; exact BitVec.xor_zero.symm) hj

/-- **The scalar loop** runs to the sum. -/
theorem sc0_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x j : Nat} {st : MachineState}
    (h : SC0 k rt S σ0 dim m0 σ B P T i x j st) : Eventually (step1 Host.exe) (X0 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ j, n = c0 (tL dim i) - j ∧ SC0 k rt S σ0 dim m0 σ B P T i x j s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ sc0_step hp c hI) ⟨j, rfl, h⟩

/-- **An iteration of the 4-wide loop** (`b74`): entries `c .. c + 3` into YMM1's lanes. -/
theorem l40_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I40 k rt S σ0 dim m0 σ B P T i x cc st) :
    Eventually (step1 Host.exe) (fun s => A40 k rt S σ0 dim m0 σ B P T i x s ∨
      ∃ n' < q4 (c0 (tL dim i)) - cc, ∃ c', n' = q4 (c0 (tL dim i)) - c' ∧ I40 k rt S σ0 dim m0 σ B P T i x c' s) st := by
  have hn := c0_le (tL dim i)
  have hq0 : q4 (c0 (tL dim i)) ≤ c0 (tL dim i) := by unfold q4; omega
  have hlt := h.clt
  have hx := h.xlt
  have hl := c.dim_le
  have hi := h.lt
  have hrow := row_bound hi (by omega) (j := cc + 4) (by omega)
  set a := P + BitVec.ofNat 64 (8 * aOf dim i + (8 + 8 * cc)) with ha
  let env := Env.ofMachine st.data [(a, 32)]
  have hwf := window_wf h.blkP h.traj (o := 8 * aOf dim i + (8 + 8 * cc)) (n := 32) (by omega)
  have hal : wide0.eval env = env.base 0 + BitVec.ofInt 64 (-8) := by
    show BinOp.apply .add .W64 (reg st.data .r15) (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)) =
      a + BitVec.ofInt 64 (-8)
    have e : BitVec.ofNat 64 (8 * aOf dim i + (8 + 8 * cc)) =
        BitVec.ofNat 64 (8 * aOf dim i + 8 * cc) + BitVec.ofNat 64 8 := by
      rw [← BitVec.ofNat_add]; exact congrArg _ (by omega)
    rw [ap_add, ap_mul, h.r15, h.r13, mul8_ofNat, ha, rowP_add, e, BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hm : Match env (wideS wide0 (-8)) st.data :=
    (match_ofMachine (m := st.data) (regions := [(a, 32)]) (sregions := [32]) (known := []) (labels := []) (bounds := [])
      (aliases := [(wide0, 0, -8)]) ⟨rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩)
      |>.withVReg .mm0 (vecOk_vin' rfl) |>.withVReg .mm1 (vecOk_vin' rfl) |>.withVReg .mm2 (vecOk_vin' rfl)
      |>.withVReg .mm11 (vecOk_vin' rfl) |>.withVReg .mm12 (vecOk_vin' rfl)
  refine exec_at (b74_in_code.trans hp.1 (by simp [b74])) u74.run hwf (fun _ h => by rw [u74_exit] at h; cases h) h.pc hm
    fun s hm' hpc' => ?_
  obtain ⟨h13, hk⟩ := u74_regs
  obtain ⟨h1, h2, hv⟩ := u74_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hvk : ∀ r ∈ [RegMm.mm0, .mm11, .mm12], ∀ j < 8,
      lane64 (s.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j := fun r hr j hj => lane_kept hm' (hv r hr) hj
  have hP := h.toP0.keep (hm'.dmem_eq hwf u74_mem) ((hreg .rsp (by simp)).trans h.rsp) hm'.df (regs_sub hreg)
    fun r hr j hj => hvk r (List.mem_cons_of_mem _ hr) j (by omega)
  have hacc : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j =
      lane64 (st.data.zmms.get512 .mm1) j ^^^ sw (partW dim i 0) x (cc + j) := by
    intro j hj
    rw [lane_lit hm' h1 (by omega), vlaneAt_map_range hj]
    show lane64 (env.zmms .mm1) j ^^^ (sel4 j).eval env = _
    rw [sel4_eval (X := BitVec.ofNat 64 x) (c := cc + j) (h.mm0 j hj) (h.mm2 j hj) (by omega) (h.mm11 j hj),
      BitVec.getLsbD_ofNat]
    simp only [show cc + j < 64 by omega, decide_true, Bool.true_and, sw]
    split
    · rw [load_at rfl (x := (partW dim i 0).getD (cc + j) 0) (by
        show W st.data.dmem (a + BitVec.ofNat 64 (8 * j)) _
        rw [ha, addr_add,
          show 8 * aOf dim i + (8 + 8 * cc) + 8 * j = 8 * aOf dim i + (8 + 8 * (cc + j)) by ring, ← rowP_add]
        exact part0_word h.sc hi (by omega))]
      rfl
    · rfl
  have hX : X4 s.data = xp (partW dim i 0) x (cc + 4) := by
    rw [xp_add4, ← h.acc]
    simp only [X4, hacc 0 (by decide), hacc 1 (by decide), hacc 2 (by decide), hacc 3 (by decide), Nat.add_zero]
    ac_rfl
  rw [u74_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 4) (.reg .r13)))).eval env =
      !decide (q4 (c0 (tL dim i)) = 4 + cc) by
    show (!CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r13))) = _
    rw [h.rbx, ap_add, h.r13, add_ofNat, eq_ofNat (by omega) (by omega)]] at hpc'
  by_cases hfin : q4 (c0 (tL dim i)) = 4 + cc
  · simp only [hfin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hP with
      pc := by rw [hpc', Nat.add_assoc, b74_next]
      acc := by rw [hX, hfin, Nat.add_comm] })
  · simp only [hfin, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    have h4 := h.c4
    have hq4 : q4 (c0 (tL dim i)) % 4 = 0 := by unfold q4; omega
    exact .done _ (.inr ⟨_, by omega, cc + 4, rfl, { hP with
      pc := hpc'.trans (hp.label label_61_at)
      r13 := (hm'.regs .r13 _ h13).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .r13) = _
        rw [ap_add, h.r13, add_ofNat, Nat.add_comm])
      mm0 := fun j hj => (hvk .mm0 (by simp) j (by omega)).trans (h.mm0 j hj)
      mm2 := fun j hj => by
        rw [lane_lit hm' h2 (by omega), vlaneAt_map_range hj]
        show BinOp.apply .add .W64 (lane64 (env.zmms .mm12) j) (lane64 (env.zmms .mm2) j) = _
        rw [ap_add, show env.zmms = fun r => st.data.zmms.get512 r from rfl, h.mm12 j hj, h.mm2 j hj, add_ofNat]
        exact congrArg _ (by omega)
      acc := hX
      c4 := by omega
      clt := by omega }⟩)

/-- **The 4-wide loop** runs to `b75`. -/
theorem l40_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x cc : Nat} {st : MachineState}
    (h : I40 k rt S σ0 dim m0 σ B P T i x cc st) : Eventually (step1 Host.exe) (A40 k rt S σ0 dim m0 σ B P T i x) st :=
  Sym.loop (fun n s => ∃ cc, n = q4 (c0 (tL dim i)) - cc ∧ I40 k rt S σ0 dim m0 σ B P T i x cc s)
    (fun _ _ ⟨_, hn, hI⟩ => hn ▸ l40_step hp c hI) ⟨cc, rfl, h⟩

/-- **`b75`**: the four lanes' XOR, then the scalar loop for the entries past the 4-wide ones, or `b76` to the
store. -/
theorem a40_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : A40 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X0 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c0_le (tL dim i)
  have hq0 : q4 (c0 (tL dim i)) ≤ c0 (tL dim i) := by unfold q4; omega
  have hm : Match (frameEnv m0 st.data) redS st.data :=
    match_vk ((frame_match h.rsp).withVReg .mm1 (vecOk_vin' rfl)) rfl rfl
  refine h.frameV c (b75_in_code.trans hp.1 (by simp [b75])) u75.run hm (fun _ h => by rw [u75_exit] at h; cases h)
    h.pc u75_mem u75_regs.2.2.1 u75_regs.2.2.2.2.2 (hv := u75_vk) fun s hm' hpc hreg hP => ?_
  obtain ⟨hax, hdx, -, h12, -, -⟩ := u75_regs
  have hr12 : reg s.data .r12 = xp (partW dim i 0) x (q4 (c0 (tL dim i))) :=
    (hm'.regs .r12 _ h12).trans (red4_eval.trans h.acc)
  rw [u75_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .eq .W64 (.load 0 32 8) (.load 0 88 8))).eval (frameEnv m0 st.data) =
      !decide (c0 (tL dim i) = q4 (c0 (tL dim i))) by
    show (!CmpOp.apply .eq .W64 ((frameEnv m0 st.data).load 0 32 8) ((frameEnv m0 st.data).load 0 88 8)) = _
    rw [show (frameEnv m0 st.data).load 0 32 8 = _ from frame_load (o := 24) h.ps.tail.head,
      show (frameEnv m0 st.data).load 0 88 8 = _ from frame_load (o := 80) h.ps.tail.tail.head,
      eq_ofNat (by omega) (by omega)]] at hpc
  by_cases hfin : c0 (tL dim i) = q4 (c0 (tL dim i))
  · rw [decide_eq_true hfin] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b76`: to the store.
    refine hP.frameV c (b76_in_code.trans hp.1 (by simp [b76])) u76.run (frameV_match hP.rsp)
      (fun _ h => by rw [u76_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b75_next]) u76_mem u76_regs.1
      u76_regs.2 (hv := u76_vk) fun s2 _ hpc2 hreg2 hP2 => ?_
    rw [u76_exit] at hpc2
    exact .done _ { hP2 with
      pc := hpc2.trans (hp.label label_51_at)
      r12 := by rw [hreg2 .r12 (by simp), hr12, ← hfin, spanW_eq_xp, length_partW0] }
  · rw [decide_eq_false hfin] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    exact sc0_loop hp c { hP with
      pc := hpc.trans (hp.label label_64_at)
      rax := (hm'.regs .rax _ hax).trans (frame_load (o := 80) h.ps.tail.tail.head)
      rdx := (hm'.regs .rdx _ hdx).trans (frame_load (o := 72) h.ps.tail.tail.tail.head)
      r12 := hr12
      jlt := by omega }

/-- **`b73`**: the 4-wide loop's lanes (`.LCPI615_12`), then its head at entry `0`. -/
theorem b73_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P0 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b73Offset))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 0) (h13 : reg st.data .r13 = BitVec.ofNat 64 0)
    (hmm0 : lane64 (st.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x) (h4 : 4 ≤ q4 (c0 (tL dim i))) :
    Eventually (step1 Host.exe) (X0 k rt S σ0 dim m0 σ B P T i x) st := by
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
  refine exec_at_ro (b73_in_code.trans hp.1 (by simp [b73])) u73.run hwf (fun _ h => by rw [u73_exit] at h; cases h)
    hpc hm fun s hm' hpc' => ?_
  obtain ⟨hsp, hk⟩ := u73_regs
  obtain ⟨hv2, hv0, hv1⟩ := u73_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hP := h.keep (hm'.dmem_eq_ro hwf u73_mem) ((hm'.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm'.df (regs_sub hreg)
    fun r hr j hj => lane_kept' hm' rfl (u73_vk r hr) (by omega)
  have hr13 : (Sym.reg .r13).eval (roEnv st.data [(frameLo m0, 6648)] lanesTables) = BitVec.ofNat 64 0 := h13
  simp only [PcOk, u73_exit] at hpc'
  refine (l40_loop hp c (cc := 0) { hP with
    pc := by rw [hpc', Nat.add_assoc, b73_next]
    r13 := (hreg .r13 (by simp)).trans h13
    mm0 := fun j hj => by
      rw [lane_lit hm' hv0 (by omega)]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact hmm0
    mm2 := fun j hj => by
      rw [lane_lit hm' hv2 (by omega)]
      match j, hj with
      | 0, _ => exact hr13
      | 1, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr13).trans (or_lane 0 (by omega) (by decide) 1 (by decide))
      | 2, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr13).trans (or_lane 0 (by omega) (by decide) 2 (by decide))
      | 3, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr13).trans (or_lane 0 (by omega) (by decide) 3 (by decide))
    acc := by
      have hl : ∀ j < 4, lane64 (s.data.zmms.get512 .mm1) j = 0 := fun j hj => by
        rw [lane_lit hm' hv1 (by omega)]
        match j, hj with
        | 0, _ => exact h12
        | 1, _ | 2, _ | 3, _ => rfl
      simp only [X4, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), BitVec.xor_self]
      rfl
    c4 := rfl
    clt := by omega }).bind fun _ hA => a40_ok hp c hA

/-- **The 4-wide path** (`b66`, `b67`, `b73`) to the sum, part 0 of at least four entries. -/
theorem wide0_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : P0 rt S σ0 dim m0 σ B P T i x st.data) (hpc : st.pc = Host.addrOf (k + b66Offset))
    (hdx : reg st.data .rdx = BitVec.ofNat 64 (c0 (tL dim i) - 1)) (h4 : 4 ≤ c0 (tL dim i)) :
    Eventually (step1 Host.exe) (X0 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c0_le (tL dim i)
  refine h.frameV c (b66_in_code.trans hp.1 (by simp [b66])) u66.run (frameV_match h.rsp)
    (fun _ h => by rw [u66_exit] at h; cases h) hpc u66_mem u66_regs.1 u66_regs.2 (hv := u66_vk)
    fun s hm hpc' hreg hP => ?_
  have hmm0 : lane64 (s.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 x :=
    (lane_lit hm u66_vregs (j := 0) (by omega)).trans h.rcx
  rw [u66_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.not (.cmp .ult .W64 (.reg .rdx) (.lit 15))).eval (frameEnv m0 st.data) = false by
    show (!CmpOp.apply .ult .W64 (reg st.data .rdx) (BitVec.ofNat 64 15)) = _
    rw [hdx, ult_ofNat (by omega) (by omega), decide_eq_true (by omega)]; rfl] at hpc'
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
  -- `b67`
  refine hP.frameV c (b67_in_code.trans hp.1 (by simp [b67])) u67.run
    ((frameV_match hP.rsp).withVReg .mm0 (vecOk_vin' rfl)) (fun _ h => by rw [u67_exit] at h; cases h)
    (by rw [hpc', Nat.add_assoc, b66_next]) u67_mem u67_regs.1 u67_regs.2.2.2 (hv := u67_vk)
    fun s2 hm2 hpc2 _ hP2 => ?_
  rw [u67_exit] at hpc2
  exact b73_ok hp c hP2 (hpc2.trans (hp.label label_60_at)) (hm2.regs .r12 _ u67_regs.2.1)
    (hm2.regs .r13 _ u67_regs.2.2.1) ((lane_kept hm2 u67_mm0 (by omega)).trans hmm0) (by unfold q4; omega)

/-- **Part 0's head** (`b63`): the scalar path (`b64`) or the 4-wide one, to the sum. -/
theorem head0_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H0 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (X0 k rt S σ0 dim m0 σ B P T i x) st := by
  have hn := c0_le (tL dim i)
  have hL := h.hL
  have h1 : 1 ≤ c0 (tL dim i) := by unfold c0; omega
  refine h.frameV c (b63_in_code.trans hp.1 (by simp [b63])) u63.run (frameV_match h.rsp)
    (fun _ h => by rw [u63_exit] at h; cases h) h.pc u63_mem u63_regs.1 u63_regs.2 (hv := u63_vk)
    fun s hm hpc hreg hP => ?_
  rw [u63_exit] at hpc
  simp only [PcOk] at hpc
  rw [show (SBool.not (.cmp .ult .W64 (.reg .rdx) (.lit 3))).eval (frameEnv m0 st.data) =
      !decide (c0 (tL dim i) - 1 < 3) by
    show (!CmpOp.apply .ult .W64 (reg st.data .rdx) (BitVec.ofNat 64 3)) = _
    rw [h.rdx, ult_ofNat (by omega) (by omega)]] at hpc
  by_cases hs : c0 (tL dim i) - 1 < 3
  · rw [decide_eq_true hs] at hpc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    -- `b64`: the scalar loop from entry `0`.
    refine hP.frameV c (b64_in_code.trans hp.1 (by simp [b64])) u64.run (frameV_match hP.rsp)
      (fun _ h => by rw [u64_exit] at h; cases h) (by rw [hpc, Nat.add_assoc, b63_next]) u64_mem u64_regs.2.2.1
      u64_regs.2.2.2.2 (hv := u64_vk) fun s2 hm2 hpc2 hreg2 hP2 => ?_
    rw [u64_exit] at hpc2
    exact sc0_loop hp c (j := 0) { hP2 with
      pc := hpc2.trans (hp.label label_64_at)
      rax := hm2.regs .rax _ u64_regs.1
      rdx := (hm2.regs .rdx _ u64_regs.2.1).trans (by
        show BinOp.apply .add .W64 (reg s.data .r15) (BitVec.ofNat 64 8) = _
        rw [ap_add, hreg .r15 (by simp), h.r15])
      r12 := hm2.regs .r12 _ u64_regs.2.2.2.1
      jlt := by omega }
  · rw [decide_eq_false hs] at hpc
    simp only [Bool.not_false, ↓reduceIte] at hpc
    exact wide0_ok hp c hP (hpc.trans (hp.label label_54_at)) ((hreg .rdx (by simp)).trans h.rdx) (by omega)

/-- **`b62`**: sum `x` into the buffer, then the head at `x + 1`, or part 0 done. -/
theorem x0_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : X0 k rt S σ0 dim m0 σ B P T i x st) :
    Eventually (step1 Host.exe) (fun s => H0 k rt S σ0 dim m0 σ B P T i (x + 1) s ∨
      D0 k rt S σ0 dim m0 σ B P T i s) st := by
  have hx := h.xlt
  have hn := c0_le (tL dim i)
  have hf := c.fbase_toNat
  have := c.rsp
  have hwf := slot_wf c h.traj (u := x) (by omega)
  have hm := slot_match (m0 := m0) h.rsp (r := .r9) (o := 440) (u := x) (x := x) (by norm_num) (by norm_num) h.r9
    (by omega)
  refine exec_at (b62_in_code.trans hp.1 (by simp [b62])) u62.run hwf (fun _ h => by rw [u62_exit] at h; cases h)
    h.pc hm fun s hm' hpc' => ?_
  obtain ⟨hcx, hdx, hsp, h9, hk⟩ := u62_regs
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15],
      reg s.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hs := same_r1 hm' hwf.toWFRo (a := fbase m0 + BitVec.ofNat 64 (440 + 8 * x)) (n := 8) rfl
    (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) (by rw [u62_mem]; decide)
  have hk' := hm'.kept_ro hwf.toWFRo
  have hrsp : rspOf s.data = fbase m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hw : W s.data.dmem (fbase m0 + BitVec.ofNat 64 (440 + 8 * x)) ((tW dim i).getD x 0) := by
    have := W_of_findWrite hm' (r := 1) (n := 8) (b := fbase m0 + BitVec.ofNat 64 (440 + 8 * x)) rfl (off := 0)
      (by omega) (v := .reg .r12) (by rw [u62_mem]; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (Sym.reg .r12).eval (slotEnv m0 st.data x) = reg st.data .r12 from rfl, h.r12,
      ← tW_getD (t := 0) (by omega) hx, show 256 * 0 + x = x by omega] at this
    exact this
  have hT := h.toTRow.store c (u := x) (by omega) hs hk' hrsp hm'.df
  have hB := h.buf.write c (u := x) (by omega) hs hw
  have hrs := h.rs.keep_buf c (u := x) (by omega) hs (by decide)
  have hps := h.ps.keep_buf c (u := x) (by omega) hs (by decide)
  have hs1 := fun hl => (h.s1 hl).keep_buf c (u := x) (by omega) hs (by decide)
  have hs2 := fun hl => (h.s2 hl).keep_buf c (u := x) (by omega) hs (by decide)
  rw [u62_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .r9)) (.lit 2048)).eval (slotEnv m0 st.data x) =
      decide (x + 1 = 256) by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r9)) (BitVec.ofNat 64 2048) = _
    rw [ap_add, h.r9, add_ofNat, eq_ofNat (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)] at hpc'
  by_cases hfin : x + 1 = 256
  · rw [decide_eq_true hfin] at hpc'
    simp only [↓reduceIte] at hpc'
    exact .done _ (.inr { hT with
      pc := hpc'.trans (hp.label label_66_at)
      buf := hfin ▸ hB
      rs := hrs
      ps := hps
      s1 := hs1
      s2 := hs2
      hL := h.hL
      r15 := (hreg .r15 (by simp)).trans h.r15
      rsi := (hreg .rsi (by simp)).trans h.rsi
      rbp := fun hl => (hreg .rbp (by simp)).trans (h.rbp hl) })
  · rw [decide_eq_false hfin] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hT with
      pc := by rw [hpc', Nat.add_assoc, b62_next]
      rdx := (hm'.regs .rdx _ hdx).trans (load_frame (o := 32) rfl h.ps.head)
      buf := hB
      rs := hrs
      ps := hps
      s1 := hs1
      s2 := hs2
      hL := h.hL
      xlt := by omega
      rcx := (hm'.regs .rcx _ hcx).trans (by
        show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
        rw [ap_add, h.rcx, add_ofNat])
      r9 := (hm'.regs .r9 _ h9).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .r9) = _
        rw [ap_add, h.r9, add_ofNat]
        exact congrArg _ (by omega))
      rbx := (hreg .rbx (by simp)).trans h.rbx
      r8 := (hreg .r8 (by simp)).trans h.r8
      r15 := (hreg .r15 (by simp)).trans h.r15
      rsi := (hreg .rsi (by simp)).trans h.rsi
      rbp := fun hl => (hreg .rbp (by simp)).trans (h.rbp hl)
      mm11 := fun j hj => (lane_kept hm' (u62_vk .mm11 (by simp)) (by omega)).trans (h.mm11 j hj)
      mm12 := fun j hj => (lane_kept hm' (u62_vk .mm12 (by simp)) (by omega)).trans (h.mm12 j hj) })

/-- **Part 0** from its head at sum `x` to `b82`. -/
theorem part0_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {x : Nat} {st : MachineState}
    (h : H0 k rt S σ0 dim m0 σ B P T i x st) : Eventually (step1 Host.exe) (D0 k rt S σ0 dim m0 σ B P T i) st :=
  Sym.loop (fun n s => ∃ x, n = 256 - x ∧ H0 k rt S σ0 dim m0 σ B P T i x s)
    (fun _ _ ⟨x, hn, hI⟩ => (head0_ok hp c hI).bind fun _ hX => (x0_ok hp c hX).mono fun _ h' =>
      h'.elim (fun hH => .inr ⟨_, by have := hI.xlt; omega, x + 1, rfl, hH⟩) .inl) ⟨x, rfl, h⟩

end

end

end ProverAsm.Commit.X64.Standard
