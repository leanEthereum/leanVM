module

public import ProverAsm.Commit.X64.StandardBase
public import ProverAsm.Commit.X64.StandardMath
public import NativeRustcProverX64.Transcript.Proof.SampleInv
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard

/-!
# `standard`'s entry: the frame, then the basis's `malloc`

`b0` pushes the six callee-saved registers, probes and reserves the 6584 bytes of the frame and checks
`dim < 64`; `b1` stores `dim` and checks `dim ≠ 0`; `b2` calls `malloc(8 dim)` through its GOT slot. They
run in one environment of the entry state (`envAt`): region 0 the frame, 6640 bytes below the entry's RSP and
the return address, region 1 `malloc`'s GOT slot (read-only, its word `malloc`'s address).

`entry_ok` takes the run to `malloc`'s return (`AfterMalloc1`): the frame holds `dim` at RSP and the pushed
registers above, R12 is `8 dim`, R15 the result's address, RAX the block or `0`.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-! ## Words in memory -/

/-- The 8 bytes at `a` hold `x`. -/
def W (d : DataMem) (a x : BitVec 64) : Prop := ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

/-- The frame's base, RSP after the prologue: 6632 bytes below the entry's RSP. -/
def fbase (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 6632

/-- The pushed registers, at the frame's top. -/
structure Pushed (m0 : MachineData) (d : DataMem) : Prop where
  rbx : W d (fbase m0 + BitVec.ofNat 64 6584) (reg m0 .rbx)
  r12 : W d (fbase m0 + BitVec.ofNat 64 6592) (reg m0 .r12)
  r13 : W d (fbase m0 + BitVec.ofNat 64 6600) (reg m0 .r13)
  r14 : W d (fbase m0 + BitVec.ofNat 64 6608) (reg m0 .r14)
  r15 : W d (fbase m0 + BitVec.ofNat 64 6616) (reg m0 .r15)
  rbp : W d (fbase m0 + BitVec.ofNat 64 6624) (reg m0 .rbp)

/-! ## The entry -/

/-- At the entry: region 0 the frame from 6640 below RSP, region 1 `malloc`'s GOT slot. -/
def entryS : SState :=
  (initRo [1] [6648, 8] [(.rsp, .ptr 0 6640)] [("malloc@GOTPCREL", 1)]).withKnownBytes 1 0 8 (.label "malloc")

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec b1 (after b0 entryS)
sym_part e2 := exec b2 (after b1 (after b0 entryS))

public section

theorem e0_after : after b0 entryS = e0.out := by rw [after, e0.run]
theorem e1_after : after b1 (after b0 entryS) = e1.out := by rw [after, e1.run]

theorem e0_exit : e0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.lit 64))) label_103 := by decide +kernel
theorem e1_exit : e1.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) label_17 := by
  decide +kernel
theorem e2_exit : e2.exit = .call "malloc" := by decide +kernel

theorem e2_regs : e2.out.reg .rdi = some (.bin .mul .W64 (.reg .rsi) (.lit 8)) ∧
    e2.out.reg .r12 = some (.bin .mul .W64 (.reg .rsi) (.lit 8)) ∧ e2.out.reg .r15 = some (.reg .rdi) ∧
    e2.out.reg .rsp = some (.ptr 0 0) ∧ e2.out.reg .rbx = some (.reg .rbx) ∧ e2.out.reg .rbp = some (.reg .rbp) ∧
    e2.out.reg .r13 = some (.reg .r13) ∧ e2.out.reg .r14 = some (.reg .r14) := by decide +kernel

theorem e2_mem : e2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rsi⟩, ⟨0, 16, 8, .lit 8⟩, ⟨0, 2496, 8, .lit 0⟩,
    ⟨0, 6592, 8, .reg .rbx⟩, ⟨0, 6600, 8, .reg .r12⟩, ⟨0, 6608, 8, .reg .r13⟩, ⟨0, 6616, 8, .reg .r14⟩,
    ⟨0, 6624, 8, .reg .r15⟩, ⟨0, 6632, 8, .reg .rbp⟩] := by decide +kernel

end

/-! ## Facts about blocks and calls -/

public section

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A word a block wrote**: the 8 bytes from `off` of region `r` all from one write of `v`. -/
theorem W_of_findWrite (hm : Match env S m) {r off n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n))
    (hn : off + 8 ≤ n) {v : Sym} (hw : ∀ i < 8, findWrite r (off + i) S.mem = some (v, i)) :
    W m.dmem (b + BitVec.ofNat 64 off) (v.eval env) := by
  intro i hi
  rw [addr_add, hm.mem r b n hb (off + i) (by omega)]
  unfold memByte
  rw [hw i hi]

/-- Memory after a block whose writes are all in region 0 below `L`: the same as before outside its first `L`
bytes. -/
theorem same_of_writes (hm : Match env S m) (hwf : env.WFRo) {b : BitVec 64} {n L : Nat}
    (hb : env.regions[0]? = some (b, n)) (hL : b.toNat + L ≤ 2 ^ 64)
    (h : S.mem.all (fun w => w.r == 0 && w.off + w.n ≤ L) = true) :
    SameOutside env.mem0 m.dmem (InRange b L) := by
  intro p hp
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ => hp ?_
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨hr0, hle⟩ := this
  rw [hr0, hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [inRange_iff hL]
  omega

end

/-- A word kept where memory is the same. -/
theorem W_keep {d d' : DataMem} {R : BitVec 64 → Prop} {a x : BitVec 64} (h : W d a x) (hs : SameOutside d d' R)
    (hR : ∀ i < 8, ¬ R (a + BitVec.ofNat 64 i)) : W d' a x := fun i hi => (hs _ (hR i hi)).trans (h i hi)

/-- The `j'` bytes below `a - j`, part of the `S + 8` from `a - S`, are mapped. -/
theorem mapped_sub {d : DataMem} {a : BitVec 64} {S j k : Nat} (h : Mapped d (a - BitVec.ofNat 64 S) (S + 8))
    (hj : j ≤ S) (hk : k ≤ j + 8) : Mapped d (a - BitVec.ofNat 64 j) k := by
  intro i hi
  have := h (S - j + i) (by omega)
  rwa [show a - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - j + i) = a - BitVec.ofNat 64 j + BitVec.ofNat 64 i by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a.isLt
    omega] at this

/-- A byte at or above RSP is none of the `S` bytes below it. -/
theorem not_scratch_of_ge {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (hp : (rspOf m).toNat ≤ p.toNat) : ¬ scratch m S p := by
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; have := (rspOf m).isLt; omega), toNat_sub_of_le hS]
  omega

/-- A byte `j ≤ S` below RSP is one of the `S` bytes below it. -/
theorem scratch_of_sub {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (hp1 : (rspOf m).toNat - S ≤ p.toNat) (hp2 : p.toNat < (rspOf m).toNat) : scratch m S p := by
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; have := (rspOf m).isLt; omega), toNat_sub_of_le hS]
  omega

end

/-! ## The contract's hypotheses and goal -/

@[expose] public section
variable [Kraken.Labels]

/-- **`standard`'s entry state**: `StandardPre`, and the facts `StandardPre` does not state yet (the statement's
next round adds them): the direction flag clear and RSP `8` modulo `16` at the entry, as the System V ABI has
them, and room for the frame. -/
structure Env0 (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) : Prop where
  pre : StdPre rt S σ0 dim m0
  df : m0.df = false
  align : (rspOf m0).toNat % 16 = 8
  hS : 6648 ≤ S

/-- What the run reaches: `standard`'s return, or a stop entry. -/
def Goal (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ StandardPost rt S σ0 dim m0 st.data) ∨ AtStop st

/-- A block `malloc` returned, from the runtime at `σc`, as the run keeps it: none (`p = 0`), or `n` bytes at `p`
that were the runtime's or unmapped at the entry, aligned as `malloc` aligns, now live. -/
def MallocRes (σ0 σc σ : RtState) (m0 : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  (p = 0 ∧ σ.live = σc.live) ∨
    (p ≠ 0 ∧ NoWrap p n ∧ (∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (p + BitVec.ofNat 64 i)).isNone) ∧
      MallocAligned n p ∧ σ.live = (p, n) :: σc.live)

variable [Host]

/-- **At the basis's `malloc`'s return** (`b3`), with the runtime at `σ`. -/
structure AM1 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData)
    (st : MachineState) (σ : RtState) : Prop where
  pc : st.pc = Host.addrOf (k + b3Offset)
  rsp : rspOf st.data = fbase m0
  traj : Traj rt S σ0 m0 σ st.data.dmem
  hdim : W st.data.dmem (fbase m0) (BitVec.ofNat 64 dim)
  pushed : Pushed m0 st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * dim)
  r15 : reg st.data .r15 = reg m0 .rdi
  rbx : reg st.data .rbx = reg m0 .rbx
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  r14 : reg st.data .r14 = reg m0 .r14
  df : st.data.df = false
  res : MallocRes σ0 σ0 σ m0 (reg st.data .rax) (8 * dim)

end

/-! ## The entry to the basis's `malloc` -/

public section
variable [Host] {k : Nat}

omit [Host] in
/-- The pushes' words in the frame: offsets `6592 ..` of region 0. -/
theorem e2_pushes : ∀ i < 8, findWrite 0 (8 + i) e2.out.mem = some (.reg .rsi, i) ∧
    findWrite 0 (6592 + i) e2.out.mem = some (.reg .rbx, i) ∧ findWrite 0 (6600 + i) e2.out.mem = some (.reg .r12, i) ∧
    findWrite 0 (6608 + i) e2.out.mem = some (.reg .r13, i) ∧ findWrite 0 (6616 + i) e2.out.mem = some (.reg .r14, i) ∧
    findWrite 0 (6624 + i) e2.out.mem = some (.reg .r15, i) ∧
    findWrite 0 (6632 + i) e2.out.mem = some (.reg .rbp, i) := by
  decide +kernel

omit [Host] in
theorem e2_mem_frame : e2.out.mem.all (fun w => w.r == 0 && w.off + w.n ≤ 6640) = true := by decide +kernel

/-- **From the entry to `malloc(8 dim)`'s return.** -/
theorem entry_ok (hp : Placed code k) {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}
    (c : Env0 rt S σ0 dim m0) {Sm : Nat} (hmal : MallocSpec rt Sm) (hSm : 6648 + Sm ≤ S)
    {R : MachineState → Prop} (cont : ∀ st σ, AM1 k rt S σ0 dim m0 st σ → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Kraken.label! standardLabel⟩ := by
  obtain ⟨⟨hrt, hout, -, hreg, hrsi, hd1, hd63⟩, hdf, -, hS⟩ := c
  have he : Entry rt S σ0 m0 :=
    ⟨hrt, (hreg.1 _ List.mem_cons_self), hout⟩
  have hstk := hrt.1
  set R0 := rspOf m0 with hR0def
  have hR0 : S ≤ R0.toNat := hstk.1
  have hR8 : R0.toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hRR : (rspOf m0).toNat = R0.toNat := rfl
  have hfr : (R0 - BitVec.ofNat 64 6640).toNat = R0.toNat - 6640 := toNat_sub_of_le (by omega)
  have hF : (fbase m0).toNat = R0.toNat - 6632 := toNat_sub_of_le (by omega)
  have got := hrt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])
  have hgo := hrt.2.2.2.2.2 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine m0 [(R0 - BitVec.ofNat 64 6640, 6648), (gotAddr "malloc", 8)] (fun _ => 0)
    (Host.addrOf (k + b3Offset)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨mapped_sub hstk.2.2 (by omega) (by omega), by show (R0 - _).toNat + 6648 ≤ _; omega⟩,
      ⟨got.1.1, got.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    match r, r', h1, h2 with
    | 0, 1, h1, h2 =>
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      refine apart_of_not_inRange (by show (R0 - _).toNat + 6648 ≤ _; omega) got.2.1 (by decide) (by decide) fun i hi hin => hgo i hi ?_
      exact inRange_sub_mono (by omega) (by omega) (by omega) hin
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => exact (hro (by show (1 : Nat) ∈ [1]; decide)).elim
    | 0, _ + 2, _, h2 => simp [env] at h2
    | _ + 2, _, h1, _ => simp [env] at h1
  have hm : Match env entryS m0 := by
    refine (match_ofMachine_ro (m := m0) (regions := [(R0 - BitVec.ofNat 64 6640, 6648), (gotAddr "malloc", 8)])
      (ret := (Host.addrOf (k + b3Offset)).toBitVec) (ro := [1]) (sregions := [6648, 8]) (known := [(.rsp, .ptr 0 6640)])
      (labels := [("malloc@GOTPCREL", 1)]) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show R0 = R0 - BitVec.ofNat 64 6640 + BitVec.ofInt 64 6640; bv_omega, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial).withKnownBytes ?_
    intro i hi
    show m0.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! "malloc").toBitVec i)
    rw [Nat.zero_add]
    exact bytes_of_wordOf got.1.1 got.1.2 i hi
  have hlbl : Kraken.label! standardLabel = Host.addrOf (k + b0Offset) := hp.label entry_at
  rw [hlbl]
  -- `b0`: the prologue; `dim < 64`.
  refine exec_then_ro (b0_in_code.trans hp.1 (by simp [b0])) e0.run hwf
    (fun _ h => by rw [e0_exit] at h; cases h) hm fun s0 hm0 hpc0 => ?_
  rw [e0_exit] at hpc0
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc0
  have hsi : env.regs .rsi = BitVec.ofNat 64 dim := by
    show reg m0 .rsi = _
    apply BitVec.eq_of_toNat_eq; rw [hrsi, BitVec.toNat_ofNat]; omega
  have hpc0 : s0.pc = Host.addrOf (k + b1Offset) := by
    rw [hpc0, hsi, Nat.add_assoc, b0_next]
    simp [BitVec.ult]
    omega
  -- `b1`: `dim ≠ 0`.
  refine exec_at_ro (b1_in_code.trans hp.1 (by simp [b1])) e1.run hwf
    (fun _ h => by rw [e1_exit] at h; cases h) hpc0 (by rw [e0_after]; exact hm0) fun s1 hm1 hpc1 => ?_
  rw [e1_exit] at hpc1
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc1
  have hpc1 : s1.pc = Host.addrOf (k + b2Offset) := by
    have hne : ¬ BitVec.ofNat 64 dim = BitVec.ofNat 64 0 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    rw [hpc1, hsi, Nat.add_assoc, b1_next, BitVec.and_self]
    simp only [beq_iff_eq, hne, ↓reduceIte]
  -- `b2`: the call.
  refine exec_at_ro (b2_in_code.trans hp.1 (by simp [b2])) e2.run hwf
    (fun _ _ => by show (Host.addrOf (k + b3Offset)).toBitVec = _; rw [Nat.add_assoc, b2_next]) hpc1 (by rw [e1_after]; exact hm1) fun s2 hm2 hpc2 => ?_
  rw [e2_exit] at hpc2
  obtain ⟨hdi, h12, h15, hsp, hbx, hbp, h13, h14⟩ := e2_regs
  have hsame2 := same_of_writes hm2 hwf rfl (by rw [hfr]; omega) e2_mem_frame
  have hkept2 := hm2.kept_ro hwf
  have hrsp2 : rspOf s2.data = R0 - BitVec.ofNat 64 6640 := by
    refine (hm2.regs .rsp _ hsp).trans ?_
    show R0 - BitVec.ofNat 64 6640 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hW : ∀ p, InRange (R0 - BitVec.ofNat 64 6640) 6640 p → scratch m0 S p := fun p h =>
    inRange_sub_mono (by omega) (by omega) (by omega) h
  have ht2 : Traj rt S σ0 m0 σ0 s2.data.dmem :=
    traj_write (traj_entry hrt) he hsame2 hkept2 fun p h => .inl (hW p h)
  have hn : (reg s2.data .rdi).toNat = 8 * dim := by
    rw [show reg s2.data .rdi = _ from hm2.regs .rdi _ hdi]
    show (reg m0 .rsi * BitVec.ofNat 64 8).toNat = _
    rw [show reg m0 .rsi = BitVec.ofNat 64 dim from hsi, BitVec.toNat_mul, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  refine call_then hpc2 (hmal σ0) ⟨rtPre_call ht2 he (S' := Sm) (c := 6640) (by omega) (by omega) hrsp2,
    by rw [hn]; omega, (hm2.df).trans hdf⟩ fun s3 hpc3 hrsp3 ⟨⟨σ, hal⟩, hdf3⟩ => ?_
  have hpost := hal.1
  -- The frame's words: written by the block, kept by `malloc`.
  have hkeep : ∀ (o : Nat), o + 8 ≤ 6632 → ∀ i < 8,
      ¬ (σ0.own (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        scratch s2.data Sm (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ False ∨
        (s2.data.dmem.get? (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isNone) := by
    intro o ho i hi h
    have hpn : (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R0.toNat - 6632 + o + i := by
      rw [addr_add, Sym.toNat_add_ofNat _ _ (by omega), hF]; omega
    have hsc : scratch m0 S (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      scratch_of_sub hR0 (by omega) (by omega)
    rcases h with h | h | h | h
    · exact ht2.not_own_scratch he hsc h
    · exact not_scratch_of_ge (by rw [hrsp2, hfr]; omega) (by rw [hrsp2, hfr, hpn]; omega) h
    · exact h
    · have := hstk.2.2 ((fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (R0 - BitVec.ofNat 64 S)).toNat)
        (by rw [BitVec.toNat_sub, hpn, toNat_sub_of_le hR0]; omega)
      rw [show R0 - BitVec.ofNat 64 S + BitVec.ofNat 64 ((fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i -
          (R0 - BitVec.ofNat 64 S)).toNat) = fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
      have := hkept2 _ this
      simp_all
  have hb0 : env.regions[0]? = some (R0 - BitVec.ofNat 64 6640, 6648) := rfl
  have hfb : ∀ o, R0 - BitVec.ofNat 64 6640 + BitVec.ofNat 64 (8 + o) = fbase m0 + BitVec.ofNat 64 o := fun o => by
    rw [fbase, ← addr_add]; congr 1; bv_omega
  have wslot : ∀ o (v : Sym), o + 8 ≤ 6632 → (∀ i < 8, findWrite 0 (8 + o + i) e2.out.mem = some (v, i)) →
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) (v.eval env) := fun o v ho hw =>
    W_keep (by rw [← hfb]; exact W_of_findWrite hm2 hb0 (by omega) hw) hpost.2.2.2.1 (hkeep o ho)
  have hsv : ∀ r, calleeSaved r = true → reg s3.data r = reg s2.data r := hpost.1.1
  refine cont s3 σ {
    pc := by rw [hpc3, Nat.add_assoc, b2_next]
    rsp := by rw [hrsp3, hrsp2, fbase]; bv_omega
    traj := traj_rt ht2 he (by omega) (by omega) hrsp2 hpost (fun b hb => by
      rcases hal.2.1 with ⟨-, h⟩ | ⟨-, -, -, h⟩ <;> rw [h] <;> simp [hb]) hal.2.2
    hdim := by
      have := wslot 0 (.reg .rsi) (by omega) fun i hi => (e2_pushes i hi).1
      rwa [BitVec.add_zero, show (Sym.reg .rsi).eval env = BitVec.ofNat 64 dim from hsi] at this
    pushed := ⟨wslot 6584 _ (by omega) fun i hi => (e2_pushes i hi).2.1,
      wslot 6592 _ (by omega) fun i hi => (e2_pushes i hi).2.2.1,
      wslot 6600 _ (by omega) fun i hi => (e2_pushes i hi).2.2.2.1,
      wslot 6608 _ (by omega) fun i hi => (e2_pushes i hi).2.2.2.2.1,
      wslot 6616 _ (by omega) fun i hi => (e2_pushes i hi).2.2.2.2.2.1,
      by
        have := wslot 6624 _ (by omega) fun i hi => (e2_pushes i hi).2.2.2.2.2.2
        exact this⟩
    r12 := by
      refine (hsv .r12 rfl).trans ((hm2.regs .r12 _ h12).trans ?_)
      show reg m0 .rsi * BitVec.ofNat 64 8 = _
      rw [show reg m0 .rsi = BitVec.ofNat 64 dim from hsi, ← BitVec.ofNat_mul, Nat.mul_comm]
    r15 := (hsv .r15 rfl).trans ((hm2.regs .r15 _ h15).trans rfl)
    rbx := (hsv .rbx rfl).trans ((hm2.regs .rbx _ hbx).trans rfl)
    rbp := (hsv .rbp rfl).trans ((hm2.regs .rbp _ hbp).trans rfl)
    r13 := (hsv .r13 rfl).trans ((hm2.regs .r13 _ h13).trans rfl)
    r14 := (hsv .r14 rfl).trans ((hm2.regs .r14 _ h14).trans rfl)
    df := hdf3
    res := by
      rw [hn] at hal
      rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hh, hal', hl⟩
      · exact .inl ⟨h0, hl⟩
      · refine .inr ⟨h0, hh.2.1, fun i hi => ?_, hal', hl⟩
        rcases (hh.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unmapped_of_kept ht2.kept h)
        · exact h.elim }

end

end ProverAsm.Commit.X64.Standard
