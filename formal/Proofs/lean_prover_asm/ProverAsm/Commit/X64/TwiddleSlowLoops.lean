module

public import ProverAsm.Commit.X64.TwiddleSlowMath
public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.Tables

/-!
# `twiddle`'s loops from `2^24` on (x86-64)

From the 16-wide loop's head to the return, for a block of `2^24` or more. `Ctx` is what the entry
blocks leave: memory `d1` (the pushes done) holding the evaluations at `ev`, the constant pools
and the pushed RBX and R14; `Keep` what every block after them keeps: that memory, RSP, the
callee-saved registers they do not touch, and the block, `ev`, the row's first entry `rowv`
(`rowAt`) and `layer` in RDX, R8, R10 and R11.

- `exit_ok`: the return (`b3`), RAX the twiddle;
- the 16-wide loop (`I16`, `l16_step`, `loop16`): its accumulators' 16 lanes XOR to `xs i` after
  `i` entries;
- `b15`, `b16`, `b17` (`after16`): the 16 lanes' XOR, then the return, the scalar loop or the 4-wide
  loop;
- the 4-wide loop (`I4`, `l4_step`, `loop4`) and `b19`;
- the scalar loop (`Pre20`, `ISc`, `sc_step`, `scalar`): `b20`, then `b23`, `b24`, `b22`.
-/

namespace ProverAsm.Commit.X64.TwiddleSlow

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Runtime ProverAsm.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash

public section

/-- The row's offset in the evaluations. -/
@[expose] def st0 (dim layer : Nat) : Nat := evalStart dim (dim - layer - 1)

/-- The row's first entry past its first. -/
@[expose] def rowv (ev : BitVec 64) (dim layer : Nat) : BitVec 64 :=
  ev + BitVec.ofNat 64 (8 * (st0 dim layer + 1))

/-- The frame's base, 24 below the entry's RSP. -/
@[expose] def fbase (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 24

/-- **What the entry blocks leave**: memory `d1` with the evaluations at `ev`, the constant pools,
the pushed RBX and R14 in the frame, and the facts of the arguments. -/
structure Ctx [Kraken.Labels] (m0 : MachineData) (d1 : DataMem) (dim layer block : Nat) (ev : BitVec 64) :
    Prop where
  hdim : dim ≤ 63
  hl : layer < dim
  hb : block < 2 ^ layer
  h25 : 25 ≤ layer
  ks : KsAt d1 ev (nttEvals dim)
  hend : st0 dim layer + 1 + layer ≤ (nttEvals dim).length
  s24 : 24 ≤ (rspOf m0).toNat
  s8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  fmap : Mapped d1 (fbase m0) 32
  same : SameOutside m0.dmem d1 (scratch m0 24)
  kept : Kept m0.dmem d1
  rmap : Mapped m0.dmem (rspOf m0) 8
  rbx : ∀ i < 8, d1.get? (fbase m0 + BitVec.ofNat 64 (8 + i)) = some (byteOf (reg m0 .rbx) i)
  r14 : ∀ i < 8, d1.get? (fbase m0 + BitVec.ofNat 64 (16 + i)) = some (byteOf (reg m0 .r14) i)
  tab : ∀ t ∈ twiddleTables, BytesAt d1 (Kraken.label! t.1).toBitVec t.2 ∧
    Mapped d1 (Kraken.label! t.1).toBitVec t.2.length ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length

/-- **What every block from the 16-wide loop on keeps.** -/
structure Keep (m0 : MachineData) (d1 : DataMem) (dim layer block : Nat) (ev : BitVec 64) (d : MachineData) :
    Prop where
  mem : d.dmem = d1
  rsp : reg d .rsp = fbase m0
  rbp : reg d .rbp = reg m0 .rbp
  r12 : reg d .r12 = reg m0 .r12
  r13 : reg d .r13 = reg m0 .r13
  r15 : reg d .r15 = reg m0 .r15
  rdx : reg d .rdx = BitVec.ofNat 64 block
  r8 : reg d .r8 = ev
  r10 : reg d .r10 = rowv ev dim layer
  r11 : reg d .r11 = BitVec.ofNat 64 layer
  df : d.df = m0.df

/-- The contract's return, RAX the twiddle. -/
@[expose] def Done (m0 : MachineData) (dim layer block : Nat) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TwiddlePost dim layer block m0 st.data

section
variable [Kraken.Labels] {m0 : MachineData} {d1 : DataMem} {dim layer block : Nat} {ev : BitVec 64}

theorem Ctx.layer_le (c : Ctx m0 d1 dim layer block ev) : layer ≤ 62 := by
  have := c.hdim; have := c.hl; omega

theorem Ctx.block_lt (c : Ctx m0 d1 dim layer block ev) : block < 2 ^ 64 :=
  lt_of_lt_of_le c.hb (Nat.pow_le_pow_right (by decide) (by have := c.layer_le; omega))

theorem Ctx.ev_lt (c : Ctx m0 d1 dim layer block ev) : ev.toNat + 8 * (nttEvals dim).length ≤ 2 ^ 64 := by
  have := c.ks.1; unfold NoWrap at this; omega

theorem Ctx.fbase_toNat (c : Ctx m0 d1 dim layer block ev) : (fbase m0).toNat = (rspOf m0).toNat - 24 := by
  have := c.s24
  rw [fbase, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **Entry `j` of the row in memory**: the word at `rowv + 8 j` is `ewK j`'s. -/
theorem Ctx.row_word (c : Ctx m0 d1 dim layer block ev) {j : Nat} (hj : j < layer) :
    BytesAt d1 (rowv ev dim layer + BitVec.ofNat 64 (8 * j)) (wordBytes (ewK dim layer j).lane) := by
  have hend := c.hend
  rw [rowv, Sym.addr_add, show 8 * (st0 dim layer + 1) + 8 * j = 8 * (st0 dim layer + 1 + j) by ring]
  exact Twiddle.KsAt.word c.ks (by omega)

/-- **A row's entries loaded from an environment** whose region `r` starts at entry `i`. -/
theorem Ctx.load_row (c : Ctx m0 d1 dim layer block ev) {env : Env} {r i t : Nat}
    (hb : env.base r = rowv ev dim layer + BitVec.ofNat 64 (8 * i)) (hm : env.mem0 = d1) (ht : i + t < layer) :
    env.load r (8 * t) 8 = (ewK dim layer (i + t)).lane.toBitVec := by
  refine NativeRustcProverX64.Transcript.load_word ?_
  rw [hb, hm, Sym.addr_add, ← Nat.mul_add]
  exact c.row_word ht

theorem Ctx.row_toNat (c : Ctx m0 d1 dim layer block ev) {i : Nat} (hi : i < layer) :
    (rowv ev dim layer + BitVec.ofNat 64 (8 * i)).toNat = ev.toNat + 8 * (st0 dim layer + 1 + i) := by
  have := c.ev_lt; have := c.hend
  rw [rowv, Sym.addr_add, Sym.toNat_add_ofNat _ _ (by omega)]
  ring

/-- The `8 n` bytes of the row from entry `i` are mapped and do not wrap. -/
theorem Ctx.row_mapped (c : Ctx m0 d1 dim layer block ev) {i n : Nat} (hin : i + n ≤ layer) :
    Mapped d1 (rowv ev dim layer + BitVec.ofNat 64 (8 * i)) (8 * n) ∧
      NoWrap (rowv ev dim layer + BitVec.ofNat 64 (8 * i)) (8 * n) := by
  have := c.ev_lt; have := c.hend
  refine ⟨fun q hq => ?_, ?_⟩
  · have hw := c.row_word (j := i + q / 8) (by omega)
    have := hw (q % 8) (by rw [length_wordBytes]; omega)
    rw [Sym.addr_add] at this
    rw [Sym.addr_add, show 8 * i + q = 8 * (i + q / 8) + q % 8 by omega, this]
    rfl
  · unfold NoWrap
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.le_of_lt (BitVec.isLt _)
    · rw [c.row_toNat (by omega)]; omega

end

/-! ## The return -/

section
variable [Host] {k : Nat} {m0 : MachineData} {d1 : DataMem} {dim layer block : Nat} {ev : BitVec 64}

/-- **The return** (`b3`): from its address with RAX the twiddle, the contract's return. -/
theorem exit_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {st : MachineState}
    (hK : Keep m0 d1 dim layer block ev st.data) (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hrax : reg st.data .rax = (twiddleOf dim layer block).lane.toBitVec) :
    Eventually (step1 Host.exe) (Done m0 dim layer block) st := by
  have hfb := c.fbase_toNat
  have := c.s8
  let env := Env.ofMachine st.data [(fbase m0, 32)]
  have hwf : env.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hK.mem]; exact c.fmap,
    by show _ + 32 ≤ _; rw [hfb]; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env S3 st.data := match_ofMachine (sregions := [32]) (known := [(.rsp, .ptr 0 0)])
    (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
    ⟨by show reg st.data .rsp = fbase m0 + BitVec.ofInt 64 0
        rw [hK.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hb3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (by simp [b3])
  refine exec_at hb3 p3.run hwf (fun _ h => by rw [p3_exit] at h; cases h) hpc hm fun st' hm' hpc' => ?_
  rw [p3_exit] at hpc'
  obtain ⟨hrbx, hr14, hrsp, hkeep⟩ := p3_regs
  have hmem : st'.data.dmem = d1 := (hm'.dmem_eq hwf p3_mem).trans hK.mem
  have hk : ∀ r ∈ [Reg64.rax, .rbp, .r12, .r13, .r15], reg st'.data r = reg st.data r := fun r hr =>
    (hm'.regs r _ (hkeep r hr)).trans rfl
  have hb0 : env.base 0 = fbase m0 := rfl
  have hm0 : env.mem0 = d1 := hK.mem
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_, hm'.df.trans hK.df⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    refine NativeRustcProverX64.Transcript.Sample.load_retOf (r := 0) (off := 24) (fun i => ?_)
      (fun i hi => ?_) c.rmap
    · rw [hb0, fbase, ← Sym.addr_add]; bv_omega
    · rw [hm0]
      refine c.same _ fun h => ?_
      have hi' := Sym.toNat_add_ofNat (rspOf m0) i (by omega)
      unfold scratch at h
      have := c.s24
      rw [inRange_iff (by rw [show rspOf m0 - BitVec.ofNat 64 24 = fbase m0 from rfl, hfb]; omega),
        show rspOf m0 - BitVec.ofNat 64 24 = fbase m0 from rfl, hfb] at h
      omega
  · refine (hm'.regs .rsp _ hrsp).trans ?_
    show fbase m0 + BitVec.ofInt 64 32 = _
    rw [fbase]; bv_omega
  · exact (hk .rax (by simp)).trans hrax
  · intro p hp; rw [hmem]; exact c.same p hp
  · refine ⟨fun r hr => ?_, fun p hp => hmem ▸ c.kept p hp⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · rw [hm'.regs .rbx _ hrbx]
      exact NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by rw [hm0, hb0]; exact c.rbx i hi
    · exact (hk .rbp (by simp)).trans hK.rbp
    · exact (hk .r12 (by simp)).trans hK.r12
    · exact (hk .r13 (by simp)).trans hK.r13
    · rw [hm'.regs .r14 _ hr14]
      exact NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by rw [hm0, hb0]; exact c.r14 i hi
    · exact (hk .r15 (by simp)).trans hK.r15

end


/-! ## Vector registers -/

section
variable [Kraken.Labels]

/-- The atoms of a vector register are its lanes. -/
theorem vecOk_vin (d : MachineData) (rs : List (BitVec 64 × Nat)) (r : RegMm) :
    VecOk (Env.ofMachine d rs) (mkLanes 8 (Sym.vreg r)) (d.zmms.get512 r) := by
  intro j hj
  have hj : j < 8 := by have : 64 * j < 512 := hj; omega
  rw [vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  rfl

/-- The atoms of a vector register are its lanes, in any environment of its value. -/
theorem vecOk_vin' {env : Env} {r : RegMm} {x : BitVec 512} (h : env.zmms r = x) :
    VecOk env (mkLanes 8 (Sym.vreg r)) x := by
  intro j hj
  have hj : j < 8 := by have : 64 * j < 512 := hj; omega
  rw [vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  show _ = lane64 (env.zmms r) j
  rw [h]

/-- A vector register a block leaves as its atoms keeps its lanes. -/
theorem lane_kept {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {r : RegMm}
    (hm : Match (Env.ofMachine d rs) S d') (h : S.vreg r = some (mkLanes 8 (Sym.vreg r))) {j : Nat} (hj : j < 8) :
    lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j := by
  rw [hm.vregs r _ h j (show 64 * j < 512 by omega), vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  rfl

/-- Lane `j < n` of a vector register a block leaves as `mkLanes n f`. -/
theorem lane_of {env : Env} {d' : MachineData} {S : SState} {r : RegMm} {n : Nat} {f : Nat → Sym}
    (hm : Match env S d') (h : S.vreg r = some ((List.range n).map f)) {j : Nat} (hj : j < n) (h8 : j < 8) :
    lane64 (d'.zmms.get512 r) j = (f j).eval env := by
  rw [hm.vregs r _ h j (show 64 * j < 512 by omega), show (List.range n).map f = mkLanes n f from rfl,
    vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]

/-- Lane `j` of a literal list of lanes. -/
theorem lane_lit {env : Env} {d' : MachineData} {S : SState} {r : RegMm} {ls : List Sym}
    (hm : Match env S d') (h : S.vreg r = some ls) {j : Nat} (h8 : j < 8) :
    lane64 (d'.zmms.get512 r) j = (vlaneAt ls j).eval env := hm.vregs r _ h j (show 64 * j < 512 by omega)

end

/-! ## The 16-wide loop -/

/-- The XOR of lane `j` of the four accumulators. -/
@[expose] def q16 (d : MachineData) (j : Nat) : BitVec 64 :=
  lane64 (d.zmms.get512 .mm11) j ^^^ (lane64 (d.zmms.get512 .mm10) j ^^^
    (lane64 (d.zmms.get512 .mm9) j ^^^ lane64 (d.zmms.get512 .mm2) j))

/-- The XOR of the accumulators' 16 lanes, as `b15` folds them. -/
@[expose] def X16 (d : MachineData) : BitVec 64 := (q16 d 0 ^^^ q16 d 2) ^^^ (q16 d 1 ^^^ q16 d 3)

/-- `layer & ~15`. -/
@[expose] def n16 (layer : Nat) : Nat := layer / 16 * 16

/-- `layer & ~3`. -/
@[expose] def n4 (layer : Nat) : Nat := layer / 4 * 4

section
variable [Host] {k : Nat} {m0 : MachineData} {d1 : DataMem} {dim layer block : Nat} {ev : BitVec 64}

/-- What the 16-wide loop and the blocks up to `b17` keep besides `Keep`. -/
structure Mid (m0 : MachineData) (d1 : DataMem) (dim layer block : Nat) (ev : BitVec 64) (d : MachineData) :
    Prop extends Keep m0 d1 dim layer block ev d where
  rsi : reg d .rsi = BitVec.ofNat 64 layer
  rdi : reg d .rdi = BitVec.ofNat 64 (st0 dim layer)
  z0 : lane64 (d.zmms.get512 .mm0) 0 = BitVec.ofNat 64 block

variable (k m0 d1 dim layer block ev) in
/-- **The 16-wide loop's head after `i` entries.** -/
structure I16 (i : Nat) (st : MachineState) : Prop extends Mid m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b14Offset)
  rax : reg st.data .rax = rowv ev dim layer + BitVec.ofNat 64 96
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = BitVec.ofNat 64 (n16 layer)
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n16 layer)
  rbx : reg st.data .rbx = BitVec.ofNat 64 4611686018427387888
  z1 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm1) j = BitVec.ofNat 64 block
  z3 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm3) j = BitVec.ofNat 64 (i + j)
  z4 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm4) j = BitVec.ofNat 64 4
  z5 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm5) j = BitVec.ofNat 64 8
  z6 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm6) j = BitVec.ofNat 64 12
  z7 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm7) j = BitVec.ofNat 64 63
  z8 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm8) j = BitVec.ofNat 64 16
  acc : X16 st.data = xs dim layer block i
  i16 : i % 16 = 0
  lt : i + 16 ≤ n16 layer

variable (k m0 d1 dim layer block ev) in
/-- **After the 16-wide loop**, at `b15`: the accumulators' lanes XOR to `xs (n16 layer)`. -/
structure After16 (st : MachineState) : Prop extends Mid m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b15Offset)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (n16 layer)
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n16 layer)
  rbx : reg st.data .rbx = BitVec.ofNat 64 4611686018427387888
  acc : X16 st.data = xs dim layer block (n16 layer)

omit [Host] in
theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [h, this]

/-- The masked lane of the 16-wide loop: accumulator `k`'s lane `j` takes entry `i + 4 k + j`. -/
theorem sel16 (c : Ctx m0 d1 dim layer block ev) {env : Env} {d : MachineData} {i : Nat} (hI16 : i + 16 ≤ n16 layer)
    (hz : env.zmms = fun r => d.zmms.get512 r)
    (hb : env.base 0 = rowv ev dim layer + BitVec.ofNat 64 (8 * i)) (hmem : env.mem0 = d1)
    (z1 : ∀ j < 4, lane64 (d.zmms.get512 .mm1) j = BitVec.ofNat 64 block)
    (z7 : ∀ j < 4, lane64 (d.zmms.get512 .mm7) j = BitVec.ofNat 64 63)
    {cs : Sym} {j t : Nat} (hj : j < 4) (ht : t < 16) (hc : (cs.eval env) = BitVec.ofNat 64 (i + t)) :
    (selS .mm1 cs .mm7 j (.load 0 (8 * t) 8)).eval env = mw dim layer block (i + t) := by
  have hl := c.layer_le
  have hn : n16 layer ≤ layer := by unfold n16; omega
  rw [selS_eval env (X := BitVec.ofNat 64 block) (by rw [hz]; exact z1 j hj)
    (by rw [hc, BitVec.toNat_ofNat]; omega) (by rw [hz]; exact z7 j hj), hc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), BitVec.getLsbD_ofNat]
  simp only [show i + t < 64 by omega, decide_true, Bool.true_and, mw]
  split
  · show env.load 0 (8 * t) 8 = _
    exact c.load_row hb hmem (by omega)
  · rfl

/-- **An iteration of the 16-wide loop**: 16 more entries in the accumulators, back at the head or
after the loop. -/
theorem l16_step (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {i : Nat} {st : MachineState}
    (hI : I16 k m0 d1 dim layer block ev i st) :
    Eventually (step1 Host.exe) (fun st' => After16 k m0 d1 dim layer block ev st' ∨
      ∃ i', n16 layer - i' < n16 layer - i ∧ I16 k m0 d1 dim layer block ev i' st') st := by
  have hlay := c.layer_le
  have hn16 : n16 layer ≤ layer := by unfold n16; omega
  have hlt := hI.lt
  let env := Env.ofMachine st.data [(rowv ev dim layer + BitVec.ofNat 64 (8 * i), 128)]
  have hrm := c.row_mapped (i := i) (n := 16) (by omega)
  have hwf : env.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hI.mem]; exact hrm.1, hrm.2⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hb0 : env.base 0 = rowv ev dim layer + BitVec.ofNat 64 (8 * i) := rfl
  have hal : x16.eval env = env.base 0 + BitVec.ofInt 64 96 := by
    simp only [x16, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .rax + reg st.data .r14 * BitVec.ofNat 64 8 = _
    rw [hI.rax, hI.r14, hb0, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl]
    generalize rowv ev dim layer = R
    bv_omega
  have hm0 : Match env (init [128] (aliases := [(x16, 0, 96)])) st.data :=
    match_ofMachine (m := st.data) (regions := [(rowv ev dim layer + BitVec.ofNat 64 (8 * i), 128)])
      (sregions := [128]) (known := []) (labels := []) (bounds := []) (aliases := [(x16, 0, 96)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩
  have hm : Match env S16 st.data :=
    hm0 |>.withVReg .mm0 (vecOk_vin _ _ _) |>.withVReg .mm1 (vecOk_vin _ _ _) |>.withVReg .mm2 (vecOk_vin _ _ _)
      |>.withVReg .mm3 (vecOk_vin _ _ _) |>.withVReg .mm4 (vecOk_vin _ _ _) |>.withVReg .mm5 (vecOk_vin _ _ _)
      |>.withVReg .mm6 (vecOk_vin _ _ _) |>.withVReg .mm7 (vecOk_vin _ _ _) |>.withVReg .mm8 (vecOk_vin _ _ _)
      |>.withVReg .mm9 (vecOk_vin _ _ _) |>.withVReg .mm10 (vecOk_vin _ _ _) |>.withVReg .mm11 (vecOk_vin _ _ _)
  have hb14 : b14.IsInfixAt Host.prog (k + b14Offset) := b14_in_code.trans hp.1 (by simp [b14])
  refine exec_at hb14 l16.run hwf (fun _ h => by rw [l16_exit] at h; cases h) hI.pc hm fun st' hm' hpc' => ?_
  obtain ⟨hr14, hregs⟩ := l16_regs
  obtain ⟨h2, h9, h10, h11, h3, hv⟩ := l16_vregs
  have hk : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hregs r hr)
  have hmem : st'.data.dmem = d1 := (hm'.dmem_eq hwf l16_mem).trans hI.mem
  have hz : env.zmms = fun r => st.data.zmms.get512 r := rfl
  have hvk : ∀ r ∈ [RegMm.mm0, .mm1, .mm4, .mm5, .mm6, .mm7, .mm8], ∀ j < 8,
      lane64 (st'.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j :=
    fun r hr j hj => lane_kept hm' (hv r hr) hj
  -- The index of lane `j` of accumulator `k`.
  have hidx : ∀ (q : RegMm) (a : Nat), (∀ j < 4, lane64 (st.data.zmms.get512 q) j = BitVec.ofNat 64 a) →
      ∀ j < 4, (Sym.bin .add .W64 (.vreg .mm3 j) (.vreg q j)).eval env = BitVec.ofNat 64 (i + (a + j)) := by
    intro q a hq j hj
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hz, hI.z3 j hj, hq j hj, ← BitVec.ofNat_add, show i + j + a = i + (a + j) by omega]
  have hacc : ∀ j < 4, lane64 (st'.data.zmms.get512 .mm2) j =
        mw dim layer block (i + j) ^^^ lane64 (st.data.zmms.get512 .mm2) j ∧
      lane64 (st'.data.zmms.get512 .mm9) j =
        lane64 (st.data.zmms.get512 .mm9) j ^^^ mw dim layer block (i + (4 + j)) ∧
      lane64 (st'.data.zmms.get512 .mm10) j =
        lane64 (st.data.zmms.get512 .mm10) j ^^^ mw dim layer block (i + (8 + j)) ∧
      lane64 (st'.data.zmms.get512 .mm11) j =
        lane64 (st.data.zmms.get512 .mm11) j ^^^ mw dim layer block (i + (12 + j)) := by
    intro j hj
    have hs := fun {cs : Sym} {t : Nat} (ht : t < 16) (hc : cs.eval env = BitVec.ofNat 64 (i + t)) =>
      sel16 (env := env) (d := st.data) c hlt hz hb0 (by rw [Env.ofMachine_mem0, hI.mem]) hI.z1 hI.z7 (cs := cs)
        hj ht hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lane_of hm' h2 hj (by omega)]
      simp only [acc16]
      show (selS .mm1 (.vreg .mm3 j) .mm7 j (.load 0 (8 * j) 8)).eval env ^^^ lane64 (env.zmms .mm2) j = _
      rw [hs (cs := .vreg .mm3 j) (t := j) (by omega) (hI.z3 j hj)]
      rfl
    · rw [lane_of hm' h9 hj (by omega)]
      simp only [acc16]
      show lane64 (env.zmms .mm9) j ^^^ (selS .mm1 _ .mm7 j (.load 0 (32 + 8 * j) 8)).eval env = _
      rw [show 32 + 8 * j = 8 * (4 + j) by ring, hs (by omega) (hidx .mm4 4 hI.z4 j hj)]
      rfl
    · rw [lane_of hm' h10 hj (by omega)]
      simp only [acc16]
      show lane64 (env.zmms .mm10) j ^^^ (selS .mm1 _ .mm7 j (.load 0 (64 + 8 * j) 8)).eval env = _
      rw [show 64 + 8 * j = 8 * (8 + j) by ring, hs (by omega) (hidx .mm5 8 hI.z5 j hj)]
      rfl
    · rw [lane_of hm' h11 hj (by omega)]
      simp only [acc16]
      show lane64 (env.zmms .mm11) j ^^^ (selS .mm1 _ .mm7 j (.load 0 (96 + 8 * j) 8)).eval env = _
      rw [show 96 + 8 * j = 8 * (12 + j) by ring, hs (by omega) (hidx .mm6 12 hI.z6 j hj)]
      rfl
  -- The 16 lanes XOR to `xs (i + 16)`.
  have hX : X16 st'.data = xs dim layer block (i + 16) := by
    rw [xs_add, ← hI.acc]
    obtain ⟨a0, b0, c0, e0⟩ := hacc 0 (by decide)
    obtain ⟨a1, b1, c1, e1⟩ := hacc 1 (by decide)
    obtain ⟨a2, b2, c2, e2⟩ := hacc 2 (by decide)
    obtain ⟨a3, b3, c3, e3⟩ := hacc 3 (by decide)
    simp only [X16, q16, a0, b0, c0, e0, a1, b1, c1, e1, a2, b2, c2, e2, a3, b3, c3, e3]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
    ac_rfl
  -- The back edge or the exit.
  have hst : reg st'.data .r14 = BitVec.ofNat 64 (i + 16) := by
    rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ hr14]
    show BitVec.ofNat 64 16 + reg st.data .r14 = _
    rw [hI.r14, ← BitVec.ofNat_add, Nat.add_comm]
  have hmid : Mid m0 d1 dim layer block ev st'.data :=
    { mem := hmem
      df := hm'.df.trans hI.df
      rsp := (hk .rsp (by simp)).trans hI.rsp
      rbp := (hk .rbp (by simp)).trans hI.rbp
      r12 := (hk .r12 (by simp)).trans hI.r12
      r13 := (hk .r13 (by simp)).trans hI.r13
      r15 := (hk .r15 (by simp)).trans hI.r15
      rdx := (hk .rdx (by simp)).trans hI.rdx
      r8 := (hk .r8 (by simp)).trans hI.r8
      r10 := (hk .r10 (by simp)).trans hI.r10
      r11 := (hk .r11 (by simp)).trans hI.r11
      rsi := (hk .rsi (by simp)).trans hI.rsi
      rdi := (hk .rdi (by simp)).trans hI.rdi
      z0 := (hvk .mm0 (by simp) 0 (by decide)).trans hI.z0 }
  rw [l16_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc'
  change st'.pc = if (!(reg st.data .rcx == BitVec.ofNat 64 16 + reg st.data .r14)) = true then _ else _ at hpc'
  rw [hI.rcx, hI.r14, ← BitVec.ofNat_add, beq_ofNat (by unfold n16; omega) (by omega)] at hpc'
  by_cases hfin : n16 layer = 16 + i
  · simp only [hfin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine Eventually.done _ (.inl { hmid with
      pc := by rw [hpc', Nat.add_assoc, b14_next]
      rcx := (hk .rcx (by simp)).trans hI.rcx
      r9 := (hk .r9 (by simp)).trans hI.r9
      rbx := (hk .rbx (by simp)).trans hI.rbx
      acc := by rw [hX, hfin, Nat.add_comm] })
  · simp only [hfin, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    have h16 := hI.i16
    have hn : n16 layer % 16 = 0 := by unfold n16; omega
    refine Eventually.done _ (.inr ⟨i + 16, by omega, { hmid with
      pc := by rw [hpc']; exact hp.label label_11_at
      rax := (hk .rax (by simp)).trans hI.rax
      r14 := hst
      rcx := (hk .rcx (by simp)).trans hI.rcx
      r9 := (hk .r9 (by simp)).trans hI.r9
      rbx := (hk .rbx (by simp)).trans hI.rbx
      z1 := fun j hj => (hvk .mm1 (by simp) j (by omega)).trans (hI.z1 j hj)
      z3 := fun j hj => by
        rw [lane_of hm' h3 hj (by omega)]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hz, hI.z8 j hj, hI.z3 j hj, ← BitVec.ofNat_add, show 16 + (i + j) = i + 16 + j by omega]
      z4 := fun j hj => (hvk .mm4 (by simp) j (by omega)).trans (hI.z4 j hj)
      z5 := fun j hj => (hvk .mm5 (by simp) j (by omega)).trans (hI.z5 j hj)
      z6 := fun j hj => (hvk .mm6 (by simp) j (by omega)).trans (hI.z6 j hj)
      z7 := fun j hj => (hvk .mm7 (by simp) j (by omega)).trans (hI.z7 j hj)
      z8 := fun j hj => (hvk .mm8 (by simp) j (by omega)).trans (hI.z8 j hj)
      acc := hX
      i16 := by omega
      lt := by omega }⟩)

/-- **The 16-wide loop** runs to its end. -/
theorem loop16 (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {i : Nat} {st : MachineState}
    (hI : I16 k m0 d1 dim layer block ev i st) :
    Eventually (step1 Host.exe) (After16 k m0 d1 dim layer block ev) st :=
  Sym.loop (I := fun n st => ∃ i, n = n16 layer - i ∧ I16 k m0 d1 dim layer block ev i st)
    (fun _ _ ⟨_, hn, hI⟩ => Eventually.mono (l16_step hp c hI) fun _ h =>
      h.imp id fun ⟨i', hlt, hI'⟩ => ⟨_, hn ▸ hlt, i', rfl, hI'⟩) ⟨i, rfl, hI⟩


/-! ## The scalar loop -/

variable (k m0 d1 dim layer block ev) in
/-- **At `b20`**, the scalar loop's set-up, after `c` entries. -/
structure Pre20 (c : Nat) (st : MachineState) : Prop extends Keep m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b20Offset)
  rax : reg st.data .rax = xs dim layer block c
  rcx : reg st.data .rcx = BitVec.ofNat 64 c
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * c)
  rsi : reg st.data .rsi = BitVec.ofNat 64 layer
  rdi : reg st.data .rdi = BitVec.ofNat 64 (st0 dim layer)
  lt : c < layer

variable (k m0 d1 dim layer block ev) in
/-- **The scalar loop's head** (`b23`) after `c` entries. -/
structure ISc (c : Nat) (st : MachineState) : Prop extends Keep m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b23Offset)
  rax : reg st.data .rax = xs dim layer block c
  rcx : reg st.data .rcx = BitVec.ofNat 64 c
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * c)
  rsi : reg st.data .rsi = rowv ev dim layer + BitVec.ofNat 64 (8 * layer)
  lt : c < layer

/-- A block that runs without memory from a state of its own: its registers' and memory's facts. -/
theorem keep_of {d d' : MachineData} {S : SState} (hm : Match (Env.ofMachine d []) S d') (hS : S.mem = [])
    (hK : Keep m0 d1 dim layer block ev d)
    (hr : ∀ r ∈ [Reg64.rsp, .rbp, .r12, .r13, .r15, .rdx, .r8, .r10, .r11], S.reg r = some (.reg r)) :
    Keep m0 d1 dim layer block ev d' where
  mem := (hm.dmem_eq (Env.wf_nil d) hS).trans hK.mem
  df := hm.df.trans hK.df
  rsp := (hm.regs .rsp _ (hr .rsp (by simp))).trans hK.rsp
  rbp := (hm.regs .rbp _ (hr .rbp (by simp))).trans hK.rbp
  r12 := (hm.regs .r12 _ (hr .r12 (by simp))).trans hK.r12
  r13 := (hm.regs .r13 _ (hr .r13 (by simp))).trans hK.r13
  r15 := (hm.regs .r15 _ (hr .r15 (by simp))).trans hK.r15
  rdx := (hm.regs .rdx _ (hr .rdx (by simp))).trans hK.rdx
  r8 := (hm.regs .r8 _ (hr .r8 (by simp))).trans hK.r8
  r10 := (hm.regs .r10 _ (hr .r10 (by simp))).trans hK.r10
  r11 := (hm.regs .r11 _ (hr .r11 (by simp))).trans hK.r11

/-- The registers `Keep` names. -/
abbrev keepRegs : List Reg64 := [.rsp, .rbp, .r12, .r13, .r15, .rdx, .r8, .r10, .r11]

/-- **`b20`**: the end of the row in RSI, then the scalar loop's head. -/
theorem b20_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {n : Nat} {st : MachineState}
    (hP : Pre20 k m0 d1 dim layer block ev n st) :
    Eventually (step1 Host.exe) (ISc k m0 d1 dim layer block ev n) st := by
  have hl := c.layer_le
  have hend := c.hend
  have hb : b20.IsInfixAt Host.prog (k + b20Offset) := b20_in_code.trans hp.1 (by simp [b20])
  refine exec_at hb p20.run (Env.wf_nil st.data) (fun _ h => by rw [p20_exit] at h; cases h) hP.pc
    (match_nil st.data) fun st' hm' hpc' => ?_
  obtain ⟨-, hrsi, hk⟩ := p20_regs
  have hK := keep_of hm' p20_mem hP.toKeep fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by simp)
  refine Eventually.done _ { hK with
    pc := by rw [p20_exit] at hpc'; exact hpc'.trans (hp.label label_18_at)
    rax := (hm'.regs .rax _ (hk .rax (by simp))).trans hP.rax
    rcx := (hm'.regs .rcx _ (hk .rcx (by simp))).trans hP.rcx
    r9 := (hm'.regs .r9 _ (hk .r9 (by simp))).trans hP.r9
    rsi := by
      refine (hm'.regs .rsi _ hrsi).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 8 + (reg st.data .r8 + reg st.data .rdi * BitVec.ofNat 64 8 +
        reg st.data .rsi * BitVec.ofNat 64 8) = _
      rw [hP.r8, hP.rdi, hP.rsi, rowv, Sym.addr_add]
      generalize ev = E
      bv_omega
    lt := hP.lt }

omit [Host] in
theorem beq_row {R : BitVec 64} {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    (BitVec.ofNat 64 8 + (R + BitVec.ofNat 64 (8 * a)) == R + BitVec.ofNat 64 (8 * b)) = decide (a + 1 = b) := by
  by_cases h : a + 1 = b
  · subst h; simp only [decide_true, beq_iff_eq]; bv_omega
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h; bv_omega

/-- **`b22`**: one more entry, then the return or the scalar loop's head. -/
theorem b22_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {n : Nat} {st : MachineState}
    (hK : Keep m0 d1 dim layer block ev st.data) (hpc : st.pc = Host.addrOf (k + b22Offset))
    (hrax : reg st.data .rax = xs dim layer block (n + 1)) (hrcx : reg st.data .rcx = BitVec.ofNat 64 n)
    (hr9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n))
    (hrsi : reg st.data .rsi = rowv ev dim layer + BitVec.ofNat 64 (8 * layer)) (hlt : n < layer) :
    Eventually (step1 Host.exe) (fun st' => Done m0 dim layer block st' ∨
      ∃ n', layer - n' < layer - n ∧ ISc k m0 d1 dim layer block ev n' st') st := by
  have hl := c.layer_le
  have hb : b22.IsInfixAt Host.prog (k + b22Offset) := b22_in_code.trans hp.1 (by simp [b22])
  refine exec_at hb p22.run (Env.wf_nil st.data) (fun _ h => by rw [p22_exit] at h; cases h) hpc
    (match_nil st.data) fun st' hm' hpc' => ?_
  obtain ⟨hrcx', hr9', hk⟩ := p22_regs
  have hK' := keep_of hm' p22_mem hK fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by simp)
  have hrax' : reg st'.data .rax = xs dim layer block (n + 1) := (hm'.regs .rax _ (hk .rax (by simp))).trans hrax
  rw [p22_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc'
  change st'.pc = if (BitVec.ofNat 64 8 + reg st.data .r9 == reg st.data .rsi) = true then _ else _ at hpc'
  rw [hr9, hrsi, beq_row (by omega) (by omega)] at hpc'
  by_cases hfin : n + 1 = layer
  · simp only [hfin, decide_true, ↓reduceIte] at hpc'
    refine Eventually.mono (exit_ok hp c hK' (hpc'.trans (hp.label label_21_at)) ?_) fun _ h => .inl h
    rw [hrax', hfin]
    exact xs_layer c.hdim c.hl c.hb
  · simp only [hfin, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine Eventually.done _ (.inr ⟨n + 1, by omega, { hK' with
      pc := by rw [hpc', Nat.add_assoc, b22_next]
      rax := hrax'
      rcx := by
        refine (hm'.regs .rcx _ hrcx').trans ?_
        show reg st.data .rcx + BitVec.ofNat 64 1 = _
        rw [hrcx, ← BitVec.ofNat_add]
      r9 := by
        refine (hm'.regs .r9 _ hr9').trans ?_
        show BitVec.ofNat 64 8 + reg st.data .r9 = _
        rw [hr9, show 8 * (n + 1) = 8 * n + 8 by ring, ← Sym.addr_add]
        generalize rowv ev dim layer + BitVec.ofNat 64 (8 * n) = R
        bv_omega
      rsi := (hm'.regs .rsi _ (hk .rsi (by simp))).trans hrsi
      lt := by omega }⟩)

/-- **An iteration of the scalar loop**: entry `n` XORed in where bit `n` of the block is set. -/
theorem sc_step (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {n : Nat} {st : MachineState}
    (hI : ISc k m0 d1 dim layer block ev n st) :
    Eventually (step1 Host.exe) (fun st' => Done m0 dim layer block st' ∨
      ∃ n', layer - n' < layer - n ∧ ISc k m0 d1 dim layer block ev n' st') st := by
  have hl := c.layer_le
  have hblk := c.block_lt
  have hn := hI.lt
  have hn64 : n < 64 := by omega
  have hb : b23.IsInfixAt Host.prog (k + b23Offset) := b23_in_code.trans hp.1 (by simp [b23])
  refine exec_at hb p23.run (Env.wf_nil st.data) (fun _ h => by rw [p23_exit] at h; cases h) hI.pc
    (match_nil st.data) fun st' hm' hpc' => ?_
  have hk := p23_regs
  have hK := keep_of hm' p23_mem hI.toKeep fun r _ => hk r (mem_allRegs r)
  have hreg : ∀ r, reg st'.data r = reg st.data r := fun r => hm'.regs r _ (hk r (mem_allRegs r))
  rw [p23_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc'
  change st'.pc = if (!(reg st.data .rdx).getLsbD ((reg st.data .rcx).toNat % 64)) = true then _ else _ at hpc'
  rw [hI.rdx, hI.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n < 64 by omega), BitVec.getLsbD_ofNat] at hpc'
  by_cases hbit : block.testBit n
  · -- Bit `n` set: `b24` XORs in entry `n`, then `b22`.
    simp only [hbit, hn64, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc24 : st'.pc = Host.addrOf (k + b24Offset) := by rw [hpc', Nat.add_assoc, b23_next]
    have hb24 : b24.IsInfixAt Host.prog (k + b24Offset) := b24_in_code.trans hp.1 (by simp [b24])
    let env := Env.ofMachine st'.data [(rowv ev dim layer + BitVec.ofNat 64 (8 * n), 8)]
    have hrm := c.row_mapped (i := n) (n := 1) (by omega)
    have hwf : env.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hK.mem]; exact hrm.1, hrm.2⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm : Match env S24 st'.data := match_ofMachine (m := st'.data)
      (regions := [(rowv ev dim layer + BitVec.ofNat 64 (8 * n), 8)]) (sregions := [8])
      (known := [(.r9, .ptr 0 0)]) (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg st'.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n) + BitVec.ofInt 64 0
          rw [hreg, hI.r9, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      trivial trivial trivial
    refine exec_at hb24 p24.run hwf (fun _ h => by rw [p24_exit] at h; cases h) hpc24 hm fun st2 hm2 hpc2 => ?_
    obtain ⟨hrax2, hr92, hk2⟩ := p24_regs
    have hK2 : Keep m0 d1 dim layer block ev st2.data :=
      { mem := (hm2.dmem_eq hwf p24_mem).trans hK.mem
        df := hm2.df.trans hK.df
        rsp := (hm2.regs .rsp _ (hk2 .rsp (by simp))).trans hK.rsp
        rbp := (hm2.regs .rbp _ (hk2 .rbp (by simp))).trans hK.rbp
        r12 := (hm2.regs .r12 _ (hk2 .r12 (by simp))).trans hK.r12
        r13 := (hm2.regs .r13 _ (hk2 .r13 (by simp))).trans hK.r13
        r15 := (hm2.regs .r15 _ (hk2 .r15 (by simp))).trans hK.r15
        rdx := (hm2.regs .rdx _ (hk2 .rdx (by simp))).trans hK.rdx
        r8 := (hm2.regs .r8 _ (hk2 .r8 (by simp))).trans hK.r8
        r10 := (hm2.regs .r10 _ (hk2 .r10 (by simp))).trans hK.r10
        r11 := (hm2.regs .r11 _ (hk2 .r11 (by simp))).trans hK.r11 }
    rw [p24_exit] at hpc2
    refine b22_ok hp c hK2 (hpc2.trans (hp.label label_20_at)) ?_
      ((hm2.regs .rcx _ (hk2 .rcx (by simp))).trans ((hreg .rcx).trans hI.rcx)) ?_
      ((hm2.regs .rsi _ (hk2 .rsi (by simp))).trans ((hreg .rsi).trans hI.rsi)) hI.lt
    · refine (hm2.regs .rax _ hrax2).trans ?_
      show reg st'.data .rax ^^^ env.load 0 0 8 = _
      rw [hreg, hI.rax, xs_succ, show env.load 0 0 8 = env.load 0 (8 * 0) 8 from rfl,
        c.load_row (i := n) rfl (by rw [Env.ofMachine_mem0, hK.mem]) (by omega), Nat.add_zero, mw]
      simp only [hbit, ↓reduceIte]
    · refine (hm2.regs .r9 _ hr92).trans ?_
      show env.base 0 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  · -- Bit `n` clear: straight to `b22`.
    simp only [hbit, Bool.and_false, Bool.not_false, ↓reduceIte] at hpc'
    refine b22_ok hp c hK (hpc'.trans (hp.label label_20_at)) ?_ ((hreg .rcx).trans hI.rcx)
      ((hreg .r9).trans hI.r9) ((hreg .rsi).trans hI.rsi) hI.lt
    rw [hreg, hI.rax, xs_succ, mw]
    simp [hbit]

/-- **The scalar loop** runs to the return. -/
theorem scalar (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {n : Nat} {st : MachineState}
    (hP : Pre20 k m0 d1 dim layer block ev n st) : Eventually (step1 Host.exe) (Done m0 dim layer block) st :=
  eventually_trans _ _ _ _ (b20_ok hp c hP) fun _ hI =>
    Sym.loop (I := fun j st => ∃ n, j = layer - n ∧ ISc k m0 d1 dim layer block ev n st)
      (fun _ _ ⟨_, hj, hI⟩ => Eventually.mono (sc_step hp c hI) fun _ h =>
        h.imp id fun ⟨n', hlt, hI'⟩ => ⟨_, hj ▸ hlt, n', rfl, hI'⟩) ⟨n, rfl, hI⟩


/-! ## The 4-wide loop -/

/-- The XOR of the accumulator's 4 lanes, as `b19` folds them. -/
@[expose] def X4 (d : MachineData) : BitVec 64 :=
  (lane64 (d.zmms.get512 .mm1) 0 ^^^ lane64 (d.zmms.get512 .mm1) 2) ^^^
    (lane64 (d.zmms.get512 .mm1) 1 ^^^ lane64 (d.zmms.get512 .mm1) 3)

variable (k m0 d1 dim layer block ev) in
/-- **The 4-wide loop's head after `i` entries.** -/
structure I4 (i : Nat) (st : MachineState) : Prop extends Keep m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b18Offset)
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = BitVec.ofNat 64 (n4 layer)
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n4 layer)
  rsi : reg st.data .rsi = BitVec.ofNat 64 layer
  rdi : reg st.data .rdi = BitVec.ofNat 64 (st0 dim layer)
  z0 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = BitVec.ofNat 64 block
  z2 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm2) j = BitVec.ofNat 64 (i + j)
  z3 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm3) j = BitVec.ofNat 64 63
  z4 : ∀ j < 4, lane64 (st.data.zmms.get512 .mm4) j = BitVec.ofNat 64 4
  acc : X4 st.data = xs dim layer block i
  i4 : i % 4 = 0
  lt : i + 4 ≤ n4 layer

variable (k m0 d1 dim layer block ev) in
/-- **After the 4-wide loop**, at `b19`. -/
structure After4 (st : MachineState) : Prop extends Keep m0 d1 dim layer block ev st.data where
  pc : st.pc = Host.addrOf (k + b19Offset)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (n4 layer)
  r9 : reg st.data .r9 = rowv ev dim layer + BitVec.ofNat 64 (8 * n4 layer)
  rsi : reg st.data .rsi = BitVec.ofNat 64 layer
  rdi : reg st.data .rdi = BitVec.ofNat 64 (st0 dim layer)
  acc : X4 st.data = xs dim layer block (n4 layer)

/-- **An iteration of the 4-wide loop.** -/
theorem l4_step (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {i : Nat} {st : MachineState}
    (hI : I4 k m0 d1 dim layer block ev i st) :
    Eventually (step1 Host.exe) (fun st' => After4 k m0 d1 dim layer block ev st' ∨
      ∃ i', n4 layer - i' < n4 layer - i ∧ I4 k m0 d1 dim layer block ev i' st') st := by
  have hlay := c.layer_le
  have hn4 : n4 layer ≤ layer := by unfold n4; omega
  have hlt := hI.lt
  let env := Env.ofMachine st.data [(rowv ev dim layer + BitVec.ofNat 64 (8 * i), 32)]
  have hrm := c.row_mapped (i := i) (n := 4) (by omega)
  have hwf : env.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hI.mem]; exact hrm.1, hrm.2⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hb0 : env.base 0 = rowv ev dim layer + BitVec.ofNat 64 (8 * i) := rfl
  have hal : x4w.eval env = env.base 0 + BitVec.ofInt 64 0 := by
    simp only [x4w, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r10 + reg st.data .r14 * BitVec.ofNat 64 8 = _
    rw [hI.r10, hI.r14, hb0, show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl]
    generalize rowv ev dim layer = R
    bv_omega
  have hm0 : Match env (init [32] (aliases := [(x4w, 0, 0)])) st.data :=
    match_ofMachine (m := st.data) (regions := [(rowv ev dim layer + BitVec.ofNat 64 (8 * i), 32)])
      (sregions := [32]) (known := []) (labels := []) (bounds := []) (aliases := [(x4w, 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨hal, trivial⟩
  have hm : Match env S18 st.data :=
    hm0 |>.withVReg .mm0 (vecOk_vin _ _ _) |>.withVReg .mm1 (vecOk_vin _ _ _) |>.withVReg .mm2 (vecOk_vin _ _ _)
      |>.withVReg .mm3 (vecOk_vin _ _ _) |>.withVReg .mm4 (vecOk_vin _ _ _)
  have hb18 : b18.IsInfixAt Host.prog (k + b18Offset) := b18_in_code.trans hp.1 (by simp [b18])
  refine exec_at hb18 l4.run hwf (fun _ h => by rw [l4_exit] at h; cases h) hI.pc hm fun st' hm' hpc' => ?_
  obtain ⟨hr14, hregs⟩ := l4_regs
  obtain ⟨h1, h2, hv⟩ := l4_vregs
  have hk : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hregs r hr)
  have hmem : st'.data.dmem = d1 := (hm'.dmem_eq hwf l4_mem).trans hI.mem
  have hz : env.zmms = fun r => st.data.zmms.get512 r := rfl
  have hvk : ∀ r ∈ [RegMm.mm0, .mm3, .mm4], ∀ j < 8,
      lane64 (st'.data.zmms.get512 r) j = lane64 (st.data.zmms.get512 r) j :=
    fun r hr j hj => lane_kept hm' (hv r hr) hj
  have hacc : ∀ j < 4, lane64 (st'.data.zmms.get512 .mm1) j =
      lane64 (st.data.zmms.get512 .mm1) j ^^^ mw dim layer block (i + j) := by
    intro j hj
    rw [lane_of hm' h1 hj (by omega)]
    simp only [acc4]
    show lane64 (env.zmms .mm1) j ^^^ (selS .mm0 (.vreg .mm2 j) .mm3 j (.load 0 (8 * j) 8)).eval env = _
    have hc : (Sym.vreg .mm2 j).eval env = BitVec.ofNat 64 (i + j) := hI.z2 j hj
    rw [selS_eval env (X := BitVec.ofNat 64 block) (by rw [hz]; exact hI.z0 j hj)
      (by rw [hc, BitVec.toNat_ofNat]; omega) (by rw [hz]; exact hI.z3 j hj), hc, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), BitVec.getLsbD_ofNat]
    simp only [show i + j < 64 by omega, decide_true, Bool.true_and, mw]
    split
    · rw [show (Sym.load 0 (8 * j) 8).eval env = env.load 0 (8 * j) 8 from rfl,
        c.load_row hb0 (by rw [Env.ofMachine_mem0, hI.mem]) (by omega)]
      rfl
    · rfl
  have hX : X4 st'.data = xs dim layer block (i + 4) := by
    rw [xs_add, ← hI.acc]
    simp only [X4, hacc 0 (by decide), hacc 1 (by decide), hacc 2 (by decide), hacc 3 (by decide)]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Nat.add_zero]
    ac_rfl
  have hK : Keep m0 d1 dim layer block ev st'.data :=
    { mem := hmem
      df := hm'.df.trans hI.df
      rsp := (hk .rsp (by simp)).trans hI.rsp
      rbp := (hk .rbp (by simp)).trans hI.rbp
      r12 := (hk .r12 (by simp)).trans hI.r12
      r13 := (hk .r13 (by simp)).trans hI.r13
      r15 := (hk .r15 (by simp)).trans hI.r15
      rdx := (hk .rdx (by simp)).trans hI.rdx
      r8 := (hk .r8 (by simp)).trans hI.r8
      r10 := (hk .r10 (by simp)).trans hI.r10
      r11 := (hk .r11 (by simp)).trans hI.r11 }
  rw [l4_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc'
  change st'.pc = if (!(reg st.data .rcx == BitVec.ofNat 64 4 + reg st.data .r14)) = true then _ else _ at hpc'
  rw [hI.rcx, hI.r14, ← BitVec.ofNat_add, beq_ofNat (by unfold n4; omega) (by omega)] at hpc'
  by_cases hfin : n4 layer = 4 + i
  · simp only [hfin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine Eventually.done _ (.inl { hK with
      pc := by rw [hpc', Nat.add_assoc, b18_next]
      rcx := (hk .rcx (by simp)).trans hI.rcx
      r9 := (hk .r9 (by simp)).trans hI.r9
      rsi := (hk .rsi (by simp)).trans hI.rsi
      rdi := (hk .rdi (by simp)).trans hI.rdi
      acc := by rw [hX, hfin, Nat.add_comm] })
  · simp only [hfin, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    have h4 := hI.i4
    have hn : n4 layer % 4 = 0 := by unfold n4; omega
    refine Eventually.done _ (.inr ⟨i + 4, by omega, { hK with
      pc := by rw [hpc']; exact hp.label label_15_at
      r14 := by
        refine (hm'.regs .r14 _ hr14).trans ?_
        show BitVec.ofNat 64 4 + reg st.data .r14 = _
        rw [hI.r14, ← BitVec.ofNat_add, Nat.add_comm]
      rcx := (hk .rcx (by simp)).trans hI.rcx
      r9 := (hk .r9 (by simp)).trans hI.r9
      rsi := (hk .rsi (by simp)).trans hI.rsi
      rdi := (hk .rdi (by simp)).trans hI.rdi
      z0 := fun j hj => (hvk .mm0 (by simp) j (by omega)).trans (hI.z0 j hj)
      z2 := fun j hj => by
        rw [lane_of hm' h2 hj (by omega)]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hz, hI.z2 j hj, hI.z4 j hj, ← BitVec.ofNat_add, show i + j + 4 = i + 4 + j by omega]
      z3 := fun j hj => (hvk .mm3 (by simp) j (by omega)).trans (hI.z3 j hj)
      z4 := fun j hj => (hvk .mm4 (by simp) j (by omega)).trans (hI.z4 j hj)
      acc := hX
      i4 := by omega
      lt := by omega }⟩)

/-- **`b19`**: the 4 lanes' XOR, then the return or the scalar loop. -/
theorem b19_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {st : MachineState}
    (hA : After4 k m0 d1 dim layer block ev st) : Eventually (step1 Host.exe) (Done m0 dim layer block) st := by
  have hl := c.layer_le
  have hn4 : n4 layer ≤ layer := by unfold n4; omega
  have hb : b19.IsInfixAt Host.prog (k + b19Offset) := b19_in_code.trans hp.1 (by simp [b19])
  refine exec_at hb p19.run (Env.wf_nil st.data) (fun _ h => by rw [p19_exit] at h; cases h) hA.pc
    ((match_nil st.data).withVReg .mm1 (vecOk_vin _ _ _)) fun st' hm' hpc' => ?_
  have hk := p19_regs
  have hK := keep_of hm' p19_mem hA.toKeep fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by simp)
  have hrax : reg st'.data .rax = xs dim layer block (n4 layer) := by
    refine (hm'.regs .rax _ p19_rax).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [halves_eval]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact hA.acc
  rw [p19_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc'
  change st'.pc = if (reg st.data .r11 == reg st.data .rcx) = true then _ else _ at hpc'
  rw [hA.r11, hA.rcx, beq_ofNat (by omega) (by unfold n4; omega)] at hpc'
  by_cases hfin : layer = n4 layer
  · simp only [decide_eq_true hfin, ↓reduceIte] at hpc'
    refine exit_ok hp c hK (hpc'.trans (hp.label label_21_at)) ?_
    rw [hrax, ← hfin]; exact xs_layer c.hdim c.hl c.hb
  · simp only [decide_eq_false hfin, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact scalar hp c { hK with
      pc := by rw [hpc', Nat.add_assoc, b19_next]
      rax := hrax
      rcx := (hm'.regs .rcx _ (hk .rcx (by simp))).trans hA.rcx
      r9 := (hm'.regs .r9 _ (hk .r9 (by simp))).trans hA.r9
      rsi := (hm'.regs .rsi _ (hk .rsi (by simp))).trans hA.rsi
      rdi := (hm'.regs .rdi _ (hk .rdi (by simp))).trans hA.rdi
      lt := by omega }

/-- **The 4-wide loop**, then `b19`, to the return. -/
theorem loop4 (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {i : Nat} {st : MachineState}
    (hI : I4 k m0 d1 dim layer block ev i st) : Eventually (step1 Host.exe) (Done m0 dim layer block) st :=
  eventually_trans _ _ _ _
    (Sym.loop (Q := After4 k m0 d1 dim layer block ev)
      (I := fun n st => ∃ i, n = n4 layer - i ∧ I4 k m0 d1 dim layer block ev i st)
      (fun _ _ ⟨_, hn, hI⟩ => Eventually.mono (l4_step hp c hI) fun _ h =>
        h.imp id fun ⟨i', hlt, hI'⟩ => ⟨_, hn ▸ hlt, i', rfl, hI'⟩) ⟨i, rfl, hI⟩)
    fun _ hA => b19_ok hp c hA


/-! ## From the 16-wide loop to the 4-wide loop -/

omit [Host] in
theorem getElem?_flatMap_wordBytes : ∀ (ws : List UInt64) (t i : Nat), t < ws.length → i < 8 →
    (ws.flatMap wordBytes)[8 * t + i]? = some (byteOf (ws.getD t 0).toBitVec i)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, i, _, hi => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [length_wordBytes]; omega),
      NativeRustcProverX64.Transcript.wordBytes_toBitVec]
    simp [hi]
  | w :: ws, t + 1, i, h, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [length_wordBytes]; omega), length_wordBytes,
      show 8 * (t + 1) + i - 8 = 8 * t + i by omega, getElem?_flatMap_wordBytes ws t i (by simp at h; omega) hi]
    rfl

omit [Host] in
/-- **A word of a table of words**: its bytes in memory. -/
theorem bytesAt_word {d : DataMem} {a : BitVec 64} {ws : List UInt64} (h : BytesAt d a (ws.flatMap wordBytes))
    {t : Nat} (ht : t < ws.length) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (8 * t + i)) = some (byteOf (ws.getD t 0).toBitVec i) := by
  have he := getElem?_flatMap_wordBytes ws t i ht hi
  have hlen : 8 * t + i < (ws.flatMap wordBytes).length := by
    rw [List.length_flatMap]
    simp only [length_wordBytes, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  rw [h _ hlen, ← List.getElem?_eq_getElem hlen, he]

omit [Host] in
theorem vlaneAt_bc {v : Sym} {j : Nat} (hj : j < 4) : vlaneAt (bc v) j = v := by
  obtain _ | _ | _ | _ | j := j <;> first | rfl | omega

omit [Host] in
theorem and12 : ∀ l < 64, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 l) (BitVec.ofNat 64 12))
    (BitVec.ofNat 64 0) = decide (l % 16 < 4) := by decide

omit [Host] in
theorem rcx17 : ∀ l < 64, (BitVec.ofNat 64 12 + BitVec.ofNat 64 4611686018427387888) &&& BitVec.ofNat 64 l =
    BitVec.ofNat 64 (n4 l) := by decide

omit [Host] in
theorem or16 : ∀ l < 64, ∀ j < 4, BitVec.ofNat 64 (n16 l) ||| BitVec.ofNat 64 j = BitVec.ofNat 64 (n16 l + j) := by
  decide

/-- **`b17`**: the 4-wide loop's set-up. -/
theorem b17_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {st : MachineState}
    (hM : Mid m0 d1 dim layer block ev st.data) (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hrax : reg st.data .rax = xs dim layer block (n16 layer))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (n16 layer))
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 4611686018427387888) (h12 : 4 ≤ layer % 16) :
    Eventually (step1 Host.exe) (I4 k m0 d1 dim layer block ev (n16 layer)) st := by
  have hl := c.layer_le
  have hlab : ∀ t ∈ twiddleTables, BytesAt d1 (Kraken.label! t.1).toBitVec t.2 ∧
      Mapped d1 (Kraken.label! t.1).toBitVec t.2.length ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length := c.tab
  obtain ⟨b0, m0', w0⟩ := hlab (".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes) (by simp [twiddleTables])
  obtain ⟨b4, m4, w4⟩ := hlab (".LCPI638_4", wordBytes 63) (by simp [twiddleTables])
  obtain ⟨b1, m1, w1⟩ := hlab (".LCPI638_1", wordBytes 4) (by simp [twiddleTables])
  let L := fun l => (Kraken.label! l).toBitVec
  let env : Env := { Env.ofMachine st.data [(L ".LCPI638_0", 32), (L ".LCPI638_4", 8), (L ".LCPI638_1", 8)] with
    roRegions := [0, 1, 2] }
  have hwf : env.WFRo := Env.wf_of_ro
    ⟨⟨by rw [show env.mem0 = d1 from hM.mem]; exact m0', w0⟩, ⟨by rw [show env.mem0 = d1 from hM.mem]; exact m4, w4⟩,
      ⟨by rw [show env.mem0 = d1 from hM.mem]; exact m1, w1⟩, trivial⟩
    (fun r r' _ _ _ _ hro _ h1 _ => by
      match r, h1 with
      | 0, _ => exact absurd (by decide : (0 : Nat) ∈ [0, 1, 2]) hro
      | 1, _ => exact absurd (by decide : (1 : Nat) ∈ [0, 1, 2]) hro
      | 2, _ => exact absurd (by decide : (2 : Nat) ∈ [0, 1, 2]) hro
      | _ + 3, h1 => cases h1)
  have hm0 : Match env (initRo [0, 1, 2] [32, 8, 8] (labels := lcpi17)) st.data :=
    match_ofMachine_ro (ro := [0, 1, 2]) (sregions := [32, 8, 8]) (known := []) (labels := lcpi17) (bounds := [])
      (aliases := []) ⟨rfl, rfl, rfl, trivial⟩ trivial ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
  have hmem : env.mem0 = d1 := hM.mem
  have kb : ∀ (r : Nat) (l : Label) (ws : List UInt64), env.base r = (Kraken.label! l).toBitVec →
      BytesAt d1 (Kraken.label! l).toBitVec (ws.flatMap wordBytes) → ∀ t < ws.length, ∀ i < 8,
      env.mem0.get? (env.base r + BitVec.ofNat 64 (8 * t + i)) =
        some (byteOf ((Sym.lit (ws.getD t 0).toNat).eval env) i) := by
    intro r l ws hb hB t ht i hi
    rw [hmem, hb, bytesAt_word hB ht hi]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval]
  have b4' : BytesAt d1 (L ".LCPI638_4") ([63].flatMap wordBytes) := by simpa using b4
  have b1' : BytesAt d1 (L ".LCPI638_1") ([4].flatMap wordBytes) := by simpa using b1
  have hm : Match env S17 st.data :=
    hm0 |>.withKnownBytes (r := 0) (off := 0) (n := 8) (v := .lit 0) (kb 0 _ _ rfl b0 0 (by decide))
      |>.withKnownBytes (r := 0) (off := 8) (n := 8) (v := .lit 1) (kb 0 _ _ rfl b0 1 (by decide))
      |>.withKnownBytes (r := 0) (off := 16) (n := 8) (v := .lit 2) (kb 0 _ _ rfl b0 2 (by decide))
      |>.withKnownBytes (r := 0) (off := 24) (n := 8) (v := .lit 3) (kb 0 _ _ rfl b0 3 (by decide))
      |>.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .lit 63) (kb 1 _ _ rfl b4' 0 (by decide))
      |>.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .lit 4) (kb 2 _ _ rfl b1' 0 (by decide))
      |>.withVReg .mm0 (vecOk_vin' rfl)
  have hb17 : b17.IsInfixAt Host.prog (k + b17Offset) := b17_in_code.trans hp.1 (by simp [b17])
  refine Twiddle.exec_at_ro hb17 p17.run hwf (fun _ h => by rw [p17_exit] at h; cases h) hpc hm fun st' hm' hpc' => ?_
  obtain ⟨hrbx', hrcx', hr9', hr14', hk⟩ := p17_regs
  obtain ⟨hz0, hz1, hz2, hz3, hz4⟩ := p17_vregs
  have hreg : ∀ r ∈ [Reg64.rax, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r10, .r11, .r12, .r13, .r15],
      reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hn : n16 layer % 4 = 0 := by unfold n16; omega
  have hcx : reg st'.data .rcx = BitVec.ofNat 64 (n4 layer) := by
    refine (hm'.regs .rcx _ hrcx').trans ?_
    show (BitVec.ofNat 64 12 + reg st.data .rbx) &&& reg st.data .r11 = _
    rw [hrbx, hM.r11, rcx17 layer (by omega)]
  refine Eventually.done _ {
    mem := (hm'.dmem_eq_ro hwf p17_mem).trans hmem
    df := hm'.df.trans hM.df
    rsp := (hreg .rsp (by simp)).trans hM.rsp
    rbp := (hreg .rbp (by simp)).trans hM.rbp
    r12 := (hreg .r12 (by simp)).trans hM.r12
    r13 := (hreg .r13 (by simp)).trans hM.r13
    r15 := (hreg .r15 (by simp)).trans hM.r15
    rdx := (hreg .rdx (by simp)).trans hM.rdx
    r8 := (hreg .r8 (by simp)).trans hM.r8
    r10 := (hreg .r10 (by simp)).trans hM.r10
    r11 := (hreg .r11 (by simp)).trans hM.r11
    pc := by rw [p17_exit] at hpc'; rw [show st'.pc = _ from hpc', Nat.add_assoc, b17_next]
    r14 := (hm'.regs .r14 _ hr14').trans hrcx
    rcx := hcx
    r9 := by
      refine (hm'.regs .r9 _ hr9').trans ?_
      show reg st.data .r10 + ((BitVec.ofNat 64 12 + reg st.data .rbx) &&& reg st.data .r11) * BitVec.ofNat 64 8 = _
      rw [hrbx, hM.r11, rcx17 layer (by omega), hM.r10, ← BitVec.ofNat_mul, Nat.mul_comm]
    rsi := (hreg .rsi (by simp)).trans hM.rsi
    rdi := (hreg .rdi (by simp)).trans hM.rdi
    z0 := fun j hj => by
      rw [lane_lit hm' hz0 (by omega), vlaneAt_bc hj]
      exact hM.z0
    z2 := fun j hj => by
      rw [lane_lit hm' hz2 (by omega)]
      obtain _ | _ | _ | _ | j := j
      · show reg st.data .rcx = _; rw [hrcx, Nat.add_zero]
      · show reg st.data .rcx ||| BitVec.ofNat 64 1 = _; rw [hrcx, or16 layer (by omega) 1 (by decide)]
      · show reg st.data .rcx ||| BitVec.ofNat 64 2 = _; rw [hrcx, or16 layer (by omega) 2 (by decide)]
      · show reg st.data .rcx ||| BitVec.ofNat 64 3 = _; rw [hrcx, or16 layer (by omega) 3 (by decide)]
      · omega
    z3 := fun j hj => by rw [lane_lit hm' hz3 (by omega), vlaneAt_bc hj]; rfl
    z4 := fun j hj => by rw [lane_lit hm' hz4 (by omega), vlaneAt_bc hj]; rfl
    acc := by
      unfold X4
      rw [lane_lit hm' hz1 (by decide), lane_lit hm' hz1 (by decide), lane_lit hm' hz1 (by decide),
        lane_lit hm' hz1 (by decide)]
      show (reg st.data .rax ^^^ 0#64) ^^^ (0#64 ^^^ 0#64) = _
      rw [hrax]; simp
    i4 := hn
    lt := by unfold n4 n16 at *; omega }


/-- **After the 16-wide loop**: `b15` XORs the 16 lanes; the return, or `b16` and the scalar loop or
`b17` and the 4-wide loop. -/
theorem after16_ok (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {st : MachineState}
    (hA : After16 k m0 d1 dim layer block ev st) : Eventually (step1 Host.exe) (Done m0 dim layer block) st := by
  have hl := c.layer_le
  have hn16 : n16 layer ≤ layer := by unfold n16; omega
  have hb : b15.IsInfixAt Host.prog (k + b15Offset) := b15_in_code.trans hp.1 (by simp [b15])
  have hm : Match (Env.ofMachine st.data []) S15 st.data :=
    match_nil st.data |>.withVReg .mm0 (vecOk_vin _ _ _) |>.withVReg .mm2 (vecOk_vin _ _ _)
      |>.withVReg .mm9 (vecOk_vin _ _ _) |>.withVReg .mm10 (vecOk_vin _ _ _) |>.withVReg .mm11 (vecOk_vin _ _ _)
  refine exec_at hb p15.run (Env.wf_nil st.data) (fun _ h => by rw [p15_exit] at h; cases h) hA.pc hm
    fun st' hm' hpc' => ?_
  have hk := p15_regs
  have hK := keep_of hm' p15_mem hA.toKeep fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by simp)
  have hreg : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg st'.data r = reg st.data r := fun r hr => hm'.regs r _ (hk r hr)
  have hrax : reg st'.data .rax = xs dim layer block (n16 layer) := by
    refine (hm'.regs .rax _ p15_rax).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [halves_eval]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact hA.acc
  have hM : Mid m0 d1 dim layer block ev st'.data :=
    { hK with
      rsi := (hreg .rsi (by simp)).trans hA.rsi
      rdi := (hreg .rdi (by simp)).trans hA.rdi
      z0 := (lane_kept hm' p15_mm0 (by decide)).trans hA.z0 }
  rw [p15_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc'
  change st'.pc = if (reg st.data .r11 == reg st.data .rcx) = true then _ else _ at hpc'
  rw [hA.r11, hA.rcx, beq_ofNat (by omega) (by omega)] at hpc'
  by_cases hfin : layer = n16 layer
  · simp only [decide_eq_true hfin, ↓reduceIte] at hpc'
    refine exit_ok hp c hK (hpc'.trans (hp.label label_21_at)) ?_
    rw [hrax, ← hfin]; exact xs_layer c.hdim c.hl c.hb
  · simp only [decide_eq_false hfin, Bool.false_eq_true, ↓reduceIte] at hpc'
    -- `b16`: the test of `layer & 12`.
    have hpc16 : st'.pc = Host.addrOf (k + b16Offset) := by rw [hpc', Nat.add_assoc, b15_next]
    have hb16 : b16.IsInfixAt Host.prog (k + b16Offset) := b16_in_code.trans hp.1 (by simp [b16])
    refine exec_at hb16 p16.run (Env.wf_nil st'.data) (fun _ h => by rw [p16_exit] at h; cases h) hpc16
      ((match_nil st'.data).withVReg .mm0 (vecOk_vin _ _ _)) fun st2 hm2 hpc2 => ?_
    have hk2 := p16_regs
    have hreg2 : ∀ r, reg st2.data r = reg st'.data r := fun r => hm2.regs r _ (hk2 r (mem_allRegs r))
    have hM2 : Mid m0 d1 dim layer block ev st2.data :=
      { mem := (hm2.dmem_eq (Env.wf_nil _) p16_mem).trans hM.mem
        df := hm2.df.trans hM.df
        rsp := (hreg2 _).trans hM.rsp
        rbp := (hreg2 _).trans hM.rbp
        r12 := (hreg2 _).trans hM.r12
        r13 := (hreg2 _).trans hM.r13
        r15 := (hreg2 _).trans hM.r15
        rdx := (hreg2 _).trans hM.rdx
        r8 := (hreg2 _).trans hM.r8
        r10 := (hreg2 _).trans hM.r10
        r11 := (hreg2 _).trans hM.r11
        rsi := (hreg2 _).trans hM.rsi
        rdi := (hreg2 _).trans hM.rdi
        z0 := (lane_kept hm2 p16_mm0 (by decide)).trans hM.z0 }
    rw [p16_exit] at hpc2
    simp only [PcOk, SBool.eval, Sym.eval] at hpc2
    change st2.pc = if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st'.data .r11) (BitVec.ofNat 64 12))
      (BitVec.ofNat 64 0) = true then _ else _ at hpc2
    rw [hM.r11, and12 layer (by omega)] at hpc2
    by_cases h12 : layer % 16 < 4
    · -- Bits 2 and 3 clear: the scalar loop from `n16 layer`.
      simp only [h12, decide_true, ↓reduceIte] at hpc2
      exact scalar hp c { hM2.toKeep with
        pc := hpc2.trans (hp.label label_17_at)
        rax := (hreg2 _).trans hrax
        rcx := (hreg2 _).trans ((hreg .rcx (by simp)).trans hA.rcx)
        r9 := (hreg2 _).trans ((hreg .r9 (by simp)).trans hA.r9)
        rsi := hM2.rsi
        rdi := hM2.rdi
        lt := by omega }
    · simp only [h12, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      exact eventually_trans _ _ _ _ (b17_ok hp c hM2 (by rw [hpc2, Nat.add_assoc, b16_next])
        ((hreg2 _).trans hrax) ((hreg2 _).trans ((hreg .rcx (by simp)).trans hA.rcx))
        ((hreg2 _).trans ((hreg .rbx (by simp)).trans hA.rbx)) (by omega)) fun _ hI => loop4 hp c hI

/-- **From the 16-wide loop's head to the return.** -/
theorem from16 (hp : Placed code k) (c : Ctx m0 d1 dim layer block ev) {i : Nat} {st : MachineState}
    (hI : I16 k m0 d1 dim layer block ev i st) : Eventually (step1 Host.exe) (Done m0 dim layer block) st :=
  eventually_trans _ _ _ _ (loop16 hp c hI) fun _ hA => after16_ok hp c hA

end

end

end ProverAsm.Commit.X64.TwiddleSlow
