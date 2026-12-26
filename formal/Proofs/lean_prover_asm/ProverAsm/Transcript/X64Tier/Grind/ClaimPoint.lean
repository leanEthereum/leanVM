module

public import ProverAsm.Transcript.X64Tier.GrindClaim
public import Elf.X64.Sym.Cfg.Step1
public import ProverAsm.Runtime.Reduce
public import ProverAsm.Runtime.Bytes

/-!
# The grind closure on the pool's machine: its segments' ends

On the pool's machine (`Safe`) other claims write `best` while a claim runs, so a claim is a run of segments, and each access to
`best` ends one (`SegEnd`): the loads at directives 20 and 40 and the `lock cmpxchg` at 46. `Pt` names the points at which a
segment begins, `AtPt` says what the machine holds there, and `PtFact` the numbers: the task, the value of `best` that the claim
read (`u`), the segments that are left. `best` only gets smaller, so a value read stays an upper bound.

- `Nx`: what a segment gives: `best` is as it was or a hit of the claim, no hit is lost (`Pend`), and the budget holds. A failed
  exchange read a smaller `best`, so there are at most `513` of them.
- `load_step`, `cas_step`: the three atomic instructions, one machine step each.
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Transcript

@[expose] public section

/-! ## The points and their numbers -/

/-- Where a segment begins: the entry; after the load of `best` for task `i`, which read `u`; before a try to put the hit `i` into
`best`, last seen as `u`; after a try that succeeded; the return. -/
inductive Pt
  | ent
  | scan (i u : Nat)
  | hit (i u : Nat)
  | won (i : Nat)
  | out

/-- The numbers at a point of a claim of `start .. stop`, `best` at `v`, with `left` segments to go. -/
def PtFact (pred : Nat → Bool) (start stop : Nat) : Pt → Nat → Nat → Prop
  | .ent, _, left => 1100 ≤ left
  | .scan i u, v, left => start ≤ i ∧ i < stop ∧ v ≤ u ∧ u < 2 ^ 64 ∧ stop - i + 514 ≤ left
  | .hit i u, v, left => start ≤ i ∧ i < stop ∧ pred i = true ∧ v ≤ u ∧ u < 2 ^ 64 ∧ min u 512 + 2 ≤ left
  | .won i, v, left => start ≤ i ∧ i < stop ∧ v ≤ i ∧ 1 ≤ left
  | .out, _, _ => True

/-- The tasks that a claim at a point has still to answer for: a hit among them may be below `best`. -/
def Pend (start stop : Nat) : Pt → Nat → Prop
  | .ent, j => start ≤ j ∧ j < stop
  | .scan i _, j => i ≤ j ∧ j < stop
  | .hit i _, j => i ≤ j ∧ j < stop
  | .won _, _ => False
  | .out, _ => False

/-- **A segment's effect** from the point `pt` with `best` at `v` to `pt'` with `best` at `v'`, `left` segments to go. -/
structure Nx (pred : Nat → Bool) (start stop : Nat) (pt : Pt) (v : Nat) (pt' : Pt) (v' left : Nat) : Prop where
  fact : PtFact pred start stop pt' v' left
  le : v' ≤ v
  val : v' = v ∨ start ≤ v' ∧ v' < stop ∧ pred v' = true
  pend : ∀ j, Pend start stop pt j → pred j = true → v' ≤ j ∨ Pend start stop pt' j

/-- What `best` holds during a dispatch: nothing found (`usize::MAX`), or a task of the window. -/
def BestOk (v : Nat) : Prop := v = usizeMax ∨ v < 512

end

public section

/-- **A smaller `best`**, another claim's, keeps the numbers of a point. -/
theorem PtFact.mono {pred : Nat → Bool} {start stop v v' left : Nat} {pt : Pt} (h : PtFact pred start stop pt v left)
    (hv : v' ≤ v) : PtFact pred start stop pt v' left := by
  cases pt with
  | hit i u => exact ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans hv h.2.2.2.1, h.2.2.2.2⟩
  | out => trivial
  | _ => simp only [PtFact] at h ⊢; omega

section
variable {pred : Nat → Bool} {start stop v left i u : Nat}

theorem nx_ent (h : PtFact pred start stop .ent v (left + 1)) (hs : start < stop) (h5 : stop ≤ 512) (hv : v < 2 ^ 64) :
    Nx pred start stop .ent v (.scan start v) v left := by
  simp only [PtFact] at h
  exact ⟨by simp only [PtFact]; omega, Nat.le_refl _, .inl rfl, fun j hj _ => .inr hj⟩

/-- `best` is at or below the task: no later task counts. -/
theorem nx_below (h : PtFact pred start stop (.scan i u) v (left + 1)) (hu : u ≤ i) :
    Nx pred start stop (.scan i u) v .out v left := by
  simp only [PtFact] at h
  exact ⟨trivial, Nat.le_refl _, .inl rfl, fun j hj _ => .inl (by simp only [Pend] at hj; omega)⟩

/-- A miss at the last task. -/
theorem nx_last (hm : pred i = false) (hl : i + 1 = stop) : Nx pred start stop (.scan i u) v .out v left :=
  ⟨trivial, Nat.le_refl _, .inl rfl, fun j hj hp => by
    simp only [Pend] at hj
    obtain rfl : j = i := by omega
    rw [hm] at hp
    cases hp⟩

/-- A miss, and `best` read again for the next task. -/
theorem nx_miss (h : PtFact pred start stop (.scan i u) v (left + 1)) (hm : pred i = false) (hl : i + 1 ≠ stop)
    (hv : v < 2 ^ 64) : Nx pred start stop (.scan i u) v (.scan (i + 1) v) v left := by
  simp only [PtFact] at h
  refine ⟨by simp only [PtFact]; omega, Nat.le_refl _, .inl rfl, fun j hj hp => .inr ?_⟩
  simp only [Pend] at hj ⊢
  have : j ≠ i := fun e => by rw [e, hm] at hp; cases hp
  omega

/-- A hit, and `best` read again before the exchange. -/
theorem nx_hit (h : PtFact pred start stop (.scan i u) v (left + 1)) (hm : pred i = true) (hv : v < 2 ^ 64) :
    Nx pred start stop (.scan i u) v (.hit i v) v left := by
  simp only [PtFact] at h
  exact ⟨by simp only [PtFact]; refine ⟨h.1, h.2.1, hm, ?_⟩; omega, Nat.le_refl _, .inl rfl, fun j hj _ => .inr hj⟩

/-- The exchange succeeds: `best` was the value read. -/
theorem nx_won (h : PtFact pred start stop (.hit i u) v (left + 1)) (he : v = u) :
    Nx pred start stop (.hit i u) v (.won i) (min u i) left := by
  simp only [PtFact] at h
  refine ⟨by simp only [PtFact]; omega, by omega, ?_, fun j hj _ => .inl (by simp only [Pend] at hj; omega)⟩
  rcases Nat.le_total u i with hu | hu
  · exact .inl (by omega)
  · rw [Nat.min_eq_right hu]
    exact .inr ⟨h.1, h.2.1, h.2.2.1⟩

/-- The exchange fails: `best` is below the value read. -/
theorem nx_lost (h : PtFact pred start stop (.hit i u) v (left + 1)) (he : v ≠ u) (hv : BestOk v) :
    Nx pred start stop (.hit i u) v (.hit i v) v left := by
  simp only [PtFact] at h
  have hm : usizeMax = 2 ^ 64 - 1 := rfl
  have : v < 512 := hv.resolve_left (by omega)
  exact ⟨by simp only [PtFact]; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; omega, Nat.le_refl _, .inl rfl, fun j hj _ => .inr hj⟩

theorem nx_ret : Nx pred start stop (.won i) v .out v left :=
  ⟨trivial, Nat.le_refl _, .inl rfl, fun _ hj _ => hj.elim⟩

end

end

/-! ## The machine at a point -/

@[expose] public section

/-- The frame's base in a claim entered with the registers `R`: the 64 bytes below the return address. -/
def fr (R : Reg64s) : BitVec 64 := R.get64 .rsp - BitVec.ofNat 64 64

/-- The frame's words that the closure reads back: the pushed registers and the return address `ra`. -/
def saves (R : Reg64s) (ra : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, R.get64 .rbx), (24, R.get64 .r12), (32, R.get64 .r13), (40, R.get64 .r14), (48, R.get64 .r15), (56, R.get64 .rbp), (64, ra)]

/-- They are in memory. -/
def Fr (R : Reg64s) (ra : BitVec 64) (d : DataMem) : Prop :=
  ∀ p ∈ saves R ra, WordAt d (fr R + BitVec.ofNat 64 p.1) 8 p.2.toNat

/-- The registers that the loop keeps: RBX the end of the range, R15 `best`, R13 `ctx`, RBP all ones. -/
structure Rg (e : GrindEnv) (R : Reg64s) (m : MachineData) : Prop where
  df : m.df = false
  rsp : m.regs.get64 .rsp = fr R + 8#64
  best : m.regs.get64 .r15 = e.best
  ctx : m.regs.get64 .r13 = e.ctx
  hi : m.regs.get64 .rbx = R.get64 .rdx
  ones : m.regs.get64 .rbp = BitVec.ofNat 64 18446744073709551615

/-- **The machine at a point** of a claim entered with the registers `R` and the return address `ra`, the code placed at `k`. -/
def AtPt [Host] (k : Nat) (e : GrindEnv) (R : Reg64s) (ra : BitVec 64) : Pt → MachineState → Prop
  | .ent, st => st.pc = Host.addrOf k ∧ st.data.regs = R ∧ st.data.df = false ∧ word st.data.dmem (R.get64 .rsp) = ra
  | .scan i u, st => st.pc = Host.addrOf (k + 21) ∧ Rg e R st.data ∧ Fr R ra st.data.dmem ∧
      st.data.regs.get64 .r12 = BitVec.ofNat 64 i ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 i ∧
      st.data.regs.get64 .rax = BitVec.ofNat 64 u
  | .hit i u, st => (st.pc = Host.addrOf (k + 41) ∨ st.pc = Host.addrOf (k + 47) ∧ st.data.status.zf = false) ∧
      Rg e R st.data ∧ Fr R ra st.data.dmem ∧ st.data.regs.get64 .r12 = BitVec.ofNat 64 i ∧
      st.data.regs.get64 .rax = BitVec.ofNat 64 u
  | .won _, st => (st.pc = Host.addrOf (k + 47) ∧ st.data.status.zf = true) ∧ Rg e R st.data ∧ Fr R ra st.data.dmem
  | .out, st => st.pc = Int64.ofBitVec ra ∧ rspOf st.data = R.get64 .rsp + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = R.get64 g) ∧ st.data.df = false

/-! ## The atomic instructions -/

/-- `movq (%r15), %rax`, at directives 20 and 40. -/
def loadD : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem casAddr))))

/-- `lock cmpxchgq %rcx, (%r15)`, at directive 46. -/
def casD : Directive := .instr (.regular .W64 .W64 (.lock (.cmpxchg casSrc) casAddr))

/-- The states at them: R15 the word's address, all else as it is. -/
def atomS : SState := initRo [] [8] [(.r15, .ptr 0 0)] [] []

/-- The state after the load. -/
def loadS : SState := (stepAt FiatShamirProverFiatShamirStateClosure0.code 20 atomS).getD (init [])

/-- The states after the exchange, if it succeeds and if not, and the condition. -/
def casR : SState × SState × SBool := (stepCmpxchg casD atomS).getD (init [], init [], .lit false)

theorem loadD_at : FiatShamirProverFiatShamirStateClosure0.code[20]? = some loadD ∧ FiatShamirProverFiatShamirStateClosure0.code[40]? = some loadD := by decide +kernel

theorem casD_at : FiatShamirProverFiatShamirStateClosure0.code[46]? = some casD := by decide +kernel

theorem loadS_eq : stepAt FiatShamirProverFiatShamirStateClosure0.code 20 atomS = some loadS ∧ stepAt FiatShamirProverFiatShamirStateClosure0.code 40 atomS = some loadS := by decide +kernel

theorem casR_eq : stepCmpxchg casD atomS = some (casR.1, casR.2.1, casR.2.2) := by decide +kernel

/-- Each register but the one with index `x` is as it was: its atom, or R15 the word's address. -/
def keeps (S : SState) (x : Nat) : Bool :=
  [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all fun r =>
    r.idx == x || S.reg r == some (if r.idx = 15 then .ptr 0 0 else .reg r)

theorem loadS_ok : keeps loadS 0 = true ∧ loadS.reg .rax = some (.load 0 0 8) ∧ loadS.mem = [] := by decide +kernel

theorem casR_ok : (keeps casR.1 16 = true ∧ casR.1.mem = [⟨0, 0, 8, .reg .rcx⟩] ∧ casR.1.flags.zf = some (.lit true)) ∧
    (keeps casR.2.1 0 = true ∧ casR.2.1.reg .rax = some (.load 0 0 8) ∧ casR.2.1.mem = [] ∧
      casR.2.1.flags.zf = some (.lit false)) ∧ casR.2.2 = .cmp .eq .W64 (.reg .rax) (.load 0 0 8) := by decide +kernel

theorem atomS_addr : atomS.addr casAddr = some (.ptr 0 0) := by decide +kernel

end

@[expose] public section

variable [Host] {k : Nat} {best : BitVec 64} {v : Nat} {st : MachineState}

/-- The word's region alone. -/
abbrev atomE (best : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(best, 8)] (fun _ => 0) 0 with roRegions := [] }

omit [Host] in
theorem add_ofInt0 (a : BitVec 64) : a + BitVec.ofInt 64 0 = a := by
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
theorem atomE_wf {d : MachineData} (hm : Mapped d.dmem best 8) (hn : NoWrap best 8) : (atomE best d).WFRo :=
  Env.wf_of_ro ⟨⟨hm, hn⟩, trivial⟩ fun r r' b b' n n' _ hne hb hb' => by
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, r' + 1, _, hb' => cases hb'
    | r + 1, _, hb, _ => cases hb

theorem atomE_match {d : MachineData} (h : d.regs.get64 .r15 = best) : Match (atomE best d) atomS d :=
  match_ofMachine_ro (known := [(.r15, .ptr 0 0)]) ⟨rfl, trivial⟩
    ⟨h.trans (add_ofInt0 best).symm, trivial⟩ trivial trivial trivial

theorem keeps_reg {d d' : MachineData} {S : SState} {x : Nat} (hS : keeps S x = true) (h15 : d.regs.get64 .r15 = best)
    (hm : Match (atomE best d) S d') (r : Reg64) (hr : r.idx ≠ x) : d'.regs.get64 r = d.regs.get64 r := by
  have h := List.all_eq_true.mp hS r (by cases r <;> simp)
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rw [hm.regs r _ (h.resolve_left hr)]
  split
  · rename_i h'
    have : r = .r15 := by cases r <;> first | rfl | exact absurd h' (by decide)
    rw [this, h15]
    exact add_ofInt0 best
  · rfl

omit [Host] in
theorem idx_ne {r : Reg64} (h : r ≠ .rax) : r.idx ≠ 0 := by
  cases r <;> first | exact absurd rfl h | decide

omit [Host] in
theorem load_best [Kraken.Labels] {d : MachineData} (h : WordAt d.dmem best 8 v) :
    (atomE best d).load 0 0 8 = BitVec.ofNat 64 v :=
  load8 (r := 0) (off := 0) (env := atomE best d) (w0 h)

/-- An instruction whose operand is `(%r15)`, in one of the atomic forms, is about to access `best` as a whole. -/
theorem atomicAt (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) {i : Nat} {ins : Instr} (hi : FiatShamirProverFiatShamirStateClosure0.code[i]? = some (.instr ins))
    (hpc : st.pc = Host.addrOf (k + i))
    (hf : ∀ p, operandAddr .W64 casAddr st.data.regs p = best → AtomicForm ins st.data.regs p best 8)
    (h15 : st.data.regs.get64 .r15 = best) : AtomicAt Host.exe [(best, 8)] st := by
  have hd : Host.prog[k + i]? = some (.instr ins) := hp.1.getElem?_of hi rfl
  refine ⟨k + i, ins, Host.layout.size (k + i), by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hpc.symm,
    (best, 8), List.mem_cons_self, hf _ ?_⟩
  exact ((atomE_match h15).addr atomS_addr _).trans (add_ofInt0 best)

/-- **The load of `best`** (directives 20 and 40): one atomic machine step that puts the word into RAX. -/
theorem load_step (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) {i : Nat} (hi : i = 20 ∨ i = 40) (hpc : st.pc = Host.addrOf (k + i))
    (h15 : st.data.regs.get64 .r15 = best) (hw : WordAt st.data.dmem best 8 v) (hn : NoWrap best 8) :
    AtomicAt Host.exe [(best, 8)] st ∧ step1 Host.exe st fun st' => st'.pc = Host.addrOf (k + i + 1) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧ st'.data.regs.get64 .rax = BitVec.ofNat 64 v ∧
      ∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r := by
  have hc : FiatShamirProverFiatShamirStateClosure0.code[i]? = some loadD := by rcases hi with rfl | rfl; exacts [loadD_at.1, loadD_at.2]
  have hs : stepAt FiatShamirProverFiatShamirStateClosure0.code i atomS = some loadS := by rcases hi with rfl | rfl; exacts [loadS_eq.1, loadS_eq.2]
  refine ⟨atomicAt hp hc hpc (fun _ h => ⟨rfl, h⟩) h15, ?_⟩
  have hwf := atomE_wf (d := st.data) hw.1 hn
  have hdp : [loadD].IsInfixAt Host.prog (k + i) := List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact hp.1.getElem?_of hc rfl
  obtain ⟨d, pc⟩ := st
  subst hpc
  unfold stepAt at hs
  rw [hc] at hs
  simp only [loadD] at hs
  split at hs
  · rename_i S' hS
    cases hs
    refine step1_mono (stepOp_step1 hdp hwf (atomE_match h15) hS nofun) fun st' h => ?_
    obtain ⟨hm, hpc'⟩ := h
    exact ⟨hpc', hm.dmem_eq_ro hwf loadS_ok.2.2, hm.df,
      (hm.regs .rax _ loadS_ok.2.1).trans (load_best hw), fun r hr => keeps_reg loadS_ok.1 h15 hm r (idx_ne hr)⟩
  · cases hs

/-- **The exchange** (directive 46), RAX at `u` and RCX at `x`: one atomic machine step. If `best` holds `u` it takes `x` and ZF is
set; else RAX takes the word, memory is as it was and ZF is clear. -/
theorem cas_step (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hpc : st.pc = Host.addrOf (k + 46)) (h15 : st.data.regs.get64 .r15 = best)
    {u : Nat} (hu : u < 2 ^ 64) (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 u) (hw : WordAt st.data.dmem best 8 v)
    (hn : NoWrap best 8) :
    AtomicAt Host.exe [(best, 8)] st ∧ step1 Host.exe st fun st' => st'.pc = Host.addrOf (k + 47) ∧ st'.data.df = st.data.df ∧
      ((v = u ∧ st'.data.status.zf = true ∧ WordAt st'.data.dmem best 8 (st.data.regs.get64 .rcx).toNat ∧
          SameOutside st.data.dmem st'.data.dmem (InRange best 8) ∧
          ∀ r, st'.data.regs.get64 r = st.data.regs.get64 r) ∨
        (v ≠ u ∧ st'.data.status.zf = false ∧ st'.data.dmem = st.data.dmem ∧ st'.data.regs.get64 .rax = BitVec.ofNat 64 v ∧
          ∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r)) := by
  refine ⟨atomicAt hp casD_at hpc (fun _ h => ⟨rfl, h⟩) h15, ?_⟩
  have hwf := atomE_wf (d := st.data) hw.1 hn
  have hdp : [casD].IsInfixAt Host.prog (k + 46) := List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact hp.1.getElem?_of casD_at rfl
  have hv := wordAt_lt hw
  have hc : casR.2.2.eval (atomE best st.data) = (BitVec.ofNat 64 u == BitVec.ofNat 64 v) := by
    rw [casR_ok.2.2]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, load_best hw]
    rw [show (atomE best st.data).regs .rax = _ from hax]
  obtain ⟨d, pc⟩ := st
  subst hpc
  refine step1_mono (step1_of_interp hdp (ok_lockCmpxchgFork ⟨Host.addrOf (k + 46), Host.addrOf (k + 46 + 1)⟩ hwf
    (atomE_match h15) casR_eq).all) fun st' h => ?_
  obtain ⟨h, hpc'⟩ := h
  rcases h with ⟨hm, hq⟩ | ⟨hm, hq⟩
  · have hvu : v = u := by
      rw [hc, beq_iff_eq] at hq
      have := congrArg BitVec.toNat hq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
      exact this.symm
    refine ⟨hpc', hm.df, .inl ⟨hvu, hm.flags.2.1 _ casR_ok.1.2.2, ?_, ?_, fun r => keeps_reg casR_ok.1.1 h15 hm r (by cases r <;> decide)⟩⟩
    · refine wordAt_of_bytes fun i hi => ?_
      rw [hm.mem 0 best 8 rfl i hi, casR_ok.1.2.1]
      simp [memByte, findWrite, hi]
      rfl
    · refine (hm.sameOutside_within hwf (lim := [(0, 0, 8)]) (by decide +kernel)).mono fun a h => ?_
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      cases hb
      unfold InRange
      unfold NoWrap at hn
      rw [BitVec.toNat_sub]
      simp only at h1 h2
      omega
  · have hvu : v ≠ u := fun he => by
      rw [hc, he, beq_self_eq_true] at hq
      cases hq
    exact ⟨hpc', hm.df, .inr ⟨hvu, hm.flags.2.1 _ casR_ok.2.1.2.2.2, hm.dmem_eq_ro hwf casR_ok.2.1.2.2.1,
      (hm.regs .rax _ casR_ok.2.1.2.1).trans (load_best hw),
      fun r hr => keeps_reg casR_ok.2.1.1 h15 hm r (idx_ne hr)⟩⟩

end

end ProverAsm.Transcript.X64Tier.GrindClaim
