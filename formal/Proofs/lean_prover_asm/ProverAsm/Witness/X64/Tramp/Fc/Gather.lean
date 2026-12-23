module

public import ProverAsm.Witness.X64.Tramp.Fc.GatherOuter
public meta import ProverAsm.Witness.X64.Tramp.Fc.GatherOuter
public import ProverAsm.Witness.X64.Tramp.Fc.Stops
public meta import ProverAsm.Witness.X64.Tramp.Fc.Stops
public import ProverAsm.Runtime.LibcWitness.Heap
public import Elf.X64.Sym.Div

/-!
# The column's gather

After the inputs' allocation (directive `52`), `from_committed`'s trampoline reads its
environment's closure `c` (frame word `72`): the committed column's words `cm` and its length
`len`, and `n` (through `&n`, the closure's word `16`). It checks `25 n ≤ len` (`slice_index_fail`
otherwise) and `n ≠ 0` (`panic_fmt`), divides `25 n` by `n` for `chunks_exact` (a 32- or 64-bit
`div`, `step_div`), checks that block `t` (RBX) is inside a slot (`512 t + 512 ≤ n`,
`slice_index_fail` otherwise), and gathers the lanes (`gOuter_spec`).

- `G0Ok m c np inp cm n len t`: the machine state at `52`;
- `gather_spec`: the machine reaches the gather's end (`120`) with word `l` of input `i` the
  column's word `l n + 512 t + i`, memory outside the inputs as it was, the callee-saved registers
  and the direction flag kept; or a stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop WordAt)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)

@[expose] public section

/-- The gather's start, after the inputs' allocation. -/
def gStart : Nat := 52

/-- The gather's template: region 0 the frame's first `80` bytes (RSP), region 1 the closure's
three words (through the frame word `72`), region 2 `n` (through the closure's word `16`), all
read only. -/
def g0T : Tpl where
  sizes := [80, 24, 8]
  ro := [0, 1, 2]
  regs := [(.rsp, .ptr 0 0)]
  aliases := [(.load 0 72 8, 1, 0), (.load 1 16 8, 2, 0)]

/-- The state after a `div`: RAX and RDX the quotient and the remainder (ghosts 91 and 92). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 91))).setReg .rdx (some (.var 92))).setFlags unknownFlags

end

set_option Elab.async false

public section

sym_walk wG1 := run code (jumpTable code) [69, 78, 915, 921] gStart g0T.S

sym_walk wG2a := run code (jumpTable code) [giAt, gEnd, 915] 70 (divS wG1.S3)

sym_walk wG2b := run code (jumpTable code) [giAt, gEnd, 915] 79 (divS wG1.S2)

end

/-- `n`, `n` at the closure's word `16`. -/
@[expose] public def nS : Sym := .load 2 0 8

/-- `25 n` as the code forms it: `(n + 4 n) + 4 (n + 4 n)`. -/
@[expose] public def n25S : Sym :=
  .bin .add .W64 (.bin .add .W64 nS (.bin .mul .W64 nS (.lit 4)))
    (.bin .mul .W64 (.bin .add .W64 nS (.bin .mul .W64 nS (.lit 4))) (.lit 4))

/-- The registers at the inner loop's head for lane `0`. -/
@[expose] public def At103 (S : SState) : Bool :=
  S.reg .rax == some (.bin .mul .W64 nS (.lit 8)) && S.reg .rcx == some nS &&
    S.reg .rdx == some (.load 0 32 8) && S.reg .r9 == some (.load 0 32 8) &&
    S.reg .rsi == some (.bin .sub .W64 (.bin .sub .W64 n25S (.var 92)) nS) &&
    S.reg .rdi == some (.lit 1) && S.reg .r10 == some (.lit 0) &&
    S.reg .r8 == some (.bin .add .W64 (.load 0 64 8) (.load 1 0 8)) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r ↦ S.reg r == some (.reg r)) &&
    S.reg .rsp == some (.ptr 0 0) && S.mem.isEmpty

theorem wG1_leaves : ∃ c1 c2 c3 c4 c5 c6 c7 c8,
    run code (jumpTable code) [69, 78, 915, 921] gStart g0T.S =
      some [⟨c1, wG1.S0, .at 915⟩, ⟨c2, wG1.S1, .at 921⟩, ⟨[c3, c4, c5], wG1.S2, .at 78⟩,
        ⟨[c6, c7, c8], wG1.S3, .at 69⟩] ∧
      c3 = (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 n25S nS) (.lit 32)) (.lit 0), true) := by
  exact ⟨_, _, _, _, _, _, _, _, wG1, rfl⟩

theorem wG1_S2 : wG1.S2.reg .rax = some (.un .trunc .W32 n25S) ∧ wG1.S2.reg .rcx = some nS ∧
    wG1.S2.reg .rdx = some (.lit 0) ∧ wG1.S2.mem = [] ∧ wG1.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem wG1_S3 : wG1.S3.reg .rax = some n25S ∧ wG1.S3.reg .rcx = some nS ∧
    wG1.S3.reg .rdx = some (.lit 0) ∧ wG1.S3.mem = [] ∧ wG1.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem wG1_stops : wG1.S0.reg .rsp = some (.ptr 0 0) ∧ wG1.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem wG2a_leaves : ∃ c1 c2 c3 c4,
    run code (jumpTable code) [giAt, gEnd, 915] 70 (divS wG1.S3) =
      some [⟨c1, wG2a.S0, .at 915⟩, ⟨c2, wG2a.S1, .at 915⟩, ⟨c3, wG2a.S2, .at giAt⟩,
        ⟨[c4], wG2a.S3, .at gEnd⟩] ∧
      c4 = (.or (.cmp .ult .W64 nS (.bin .sub .W64 n25S (.var 92)))
        (.cmp .eq .W64 nS (.bin .sub .W64 n25S (.var 92))), false) := by
  exact ⟨_, _, _, _, wG2a, rfl⟩

theorem wG2b_leaves : ∃ c1 c2 c3 c4,
    run code (jumpTable code) [giAt, gEnd, 915] 79 (divS wG1.S2) =
      some [⟨[c1], wG2b.S0, .at gEnd⟩, ⟨c2, wG2b.S1, .at 915⟩, ⟨c3, wG2b.S2, .at 915⟩,
        ⟨c4, wG2b.S3, .at giAt⟩] ∧
      c1 = (.and (.not (.cmp .ult .W64 nS (.bin .sub .W64 n25S (.var 92))))
        (.not (.cmp .eq .W64 nS (.bin .sub .W64 n25S (.var 92)))), true) := by
  exact ⟨_, _, _, _, wG2b, rfl⟩

theorem wG2_at : At103 wG2a.S2 = true ∧ At103 wG2b.S3 = true := by decide +kernel

theorem wG2_rsp : wG2a.S0.reg .rsp = some (.ptr 0 0) ∧ wG2a.S1.reg .rsp = some (.ptr 0 0) ∧
    wG2b.S1.reg .rsp = some (.ptr 0 0) ∧ wG2b.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem code_69 : code[69]? = some (divDir .W64 .rcx) := by decide +kernel
theorem code_78 : code[78]? = some (divDir .W32 .rcx) := by decide +kernel

section
variable [Kraken.Labels]

/-- The gather's ghosts: the quotient `25` and the remainder `0` of the `div`. -/
@[expose] public def g0Vars (x : Nat) : BitVec 64 := if x = 91 then 25#64 else 0

/-- The gather's environment. -/
@[expose] public def g0Env (m : MachineData) (c np : BitVec 64) : Env :=
  g0T.env m [(rspOf m, 80), (c, 24), (np, 8)] g0Vars

/-- **The gather's start** (directive `52`): the frame's first 80 bytes, and the 8 bytes below RSP;
the frame's words `72` (the closure `c`), `64` (`4096 t + 24`) and `32` (the inputs); the closure's
words (the column `cm`, its length `len`, `&n`) and `n`; RBX the task `t`; block `t` inside a slot;
the inputs' 102400 bytes and the column's `25 n` words mapped, not wrapping, apart. -/
public structure G0Ok (m : MachineData) (c np inp cm : BitVec 64) (n len t : Nat) : Prop where
  frame : Mapped m.dmem (rspOf m) 80
  frameNoWrap : NoWrap (rspOf m) 80
  below : Mapped m.dmem (rspOf m - 8#64) 8
  belowNoWrap : NoWrap (rspOf m - 8#64) 8
  w72 : WordAt m.dmem (rspOf m + 72#64) 8 c.toNat
  w64 : WordAt m.dmem (rspOf m + 64#64) 8 (4096 * t + 24)
  w32 : WordAt m.dmem (rspOf m + 32#64) 8 inp.toNat
  cMap : Mapped m.dmem c 24
  cNoWrap : NoWrap c 24
  wc0 : WordAt m.dmem c 8 cm.toNat
  wc8 : WordAt m.dmem (c + 8#64) 8 len
  wc16 : WordAt m.dmem (c + 16#64) 8 np.toNat
  npNoWrap : NoWrap np 8
  wn : WordAt m.dmem np 8 n
  rbx : m.regs.get64 .rbx = BitVec.ofNat 64 t
  t : 512 * (t + 1) ≤ n
  inpMap : Mapped m.dmem inp 102400
  inpNoWrap : inp.toNat + 102400 ≤ 2 ^ 64
  colMap : Mapped m.dmem cm (200 * n)
  colNoWrap : cm.toNat + 200 * n ≤ 2 ^ 64
  apart : Apart inp 102400 cm (200 * n)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem g0_wf {m : MachineData} {c np inp cm : BitVec 64} {n len t : Nat}
    (h : G0Ok m c np inp cm n len t) : (g0Env m c np).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro _ hb _ ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨h.frame, h.frameNoWrap⟩
    · exact ⟨h.cMap, h.cNoWrap⟩
    · exact ⟨h.wn.1, h.npNoWrap⟩
  · rcases r with _ | _ | _ | r
    · exact absurd (by simp [g0T]) hro
    · exact absurd (by simp [g0T]) hro
    · exact absurd (by simp [g0T]) hro
    · simp at hb

/-- The gather's loads: the closure, `4096 t + 24`, the inputs, the column, its length, `&n`,
`n`. -/
theorem g0_loads {m : MachineData} {c np inp cm : BitVec 64} {n len t : Nat}
    (h : G0Ok m c np inp cm n len t) :
    (g0Env m c np).load 0 72 8 = c ∧ (g0Env m c np).load 0 64 8 = BitVec.ofNat 64 (4096 * t + 24) ∧
      (g0Env m c np).load 0 32 8 = inp ∧ (g0Env m c np).load 1 0 8 = cm ∧
      (g0Env m c np).load 1 8 8 = BitVec.ofNat 64 len ∧ (g0Env m c np).load 1 16 8 = np ∧
      (g0Env m c np).load 2 0 8 = BitVec.ofNat 64 n := by
  refine ⟨?_, load_of_wordAt h.w64, ?_, ?_, load_of_wordAt h.wc8, ?_, ?_⟩
  · rw [load_of_wordAt h.w72]; simp
  · rw [load_of_wordAt h.w32]; simp
  · rw [load_of_wordAt (env := g0Env m c np) (r := 1) (off := 0)
      (by show WordAt m.dmem (c + BitVec.ofNat 64 0) 8 _; simpa using h.wc0)]; simp
  · rw [load_of_wordAt h.wc16]; simp
  · exact load_of_wordAt (env := g0Env m c np) (r := 2) (off := 0)
      (by show WordAt m.dmem (np + BitVec.ofNat 64 0) 8 _; simpa using h.wn)

theorem g0_match {m : MachineData} {c np inp cm : BitVec 64} {n len t : Nat}
    (h : G0Ok m c np inp cm n len t) : Match (g0Env m c np) g0T.S m := by
  obtain ⟨l72, -, -, -, -, l16, -⟩ := g0_loads h
  refine Tpl.match_of (by simp [RegionsOk, g0T]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [g0T] at hp) (fun p hp ↦ by simp [g0T] at hp) (fun p hp ↦ ?_)
    (fun w hw ↦ by simp [g0T] at hw) (fun p hp ↦ by simp [g0T] at hp)
  · simp only [g0T, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m + BitVec.ofInt 64 0
    simp
  · simp only [g0T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show (g0Env m c np).load 0 72 8 = c + BitVec.ofInt 64 0
      rw [l72]; simp
    · show (g0Env m c np).load 1 16 8 = np + BitVec.ofInt 64 0
      rw [l16]; simp

/-- `25 n`, the code's sum. -/
theorem n25_eval {env : Env} {n : Nat} (hn : nS.eval env = BitVec.ofNat 64 n) :
    n25S.eval env = BitVec.ofNat 64 (25 * n) := by
  simp only [n25S, Sym.eval, BinOp.apply, low_W64, ext_W64] at hn ⊢
  rw [hn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl]
  omega

end

section
variable [Host] {k : Nat}

theorem single_infix {code' : List Directive} {k' i : Nat} {d : Directive}
    (hc : code'.IsInfixAt Host.prog k') (h : code'[i]? = some d) : [d].IsInfixAt Host.prog (k' + i) := by
  rw [List.isInfixAt_iff_getElem?] at hc ⊢
  intro j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp h
  rw [Nat.add_zero, hc i hi, hd]
  rfl

/-- The gather's end, from lane `0`'s start or a stop. -/
@[expose] public def GatherPost (m : MachineData) (inp cm : BitVec 64) (n t : Nat)
    (k : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + gEnd) ∧ GCellsFrom st.data.dmem m.dmem inp cm n t 0 ∧
    SameOutside m.dmem st.data.dmem (InRange inp 102400) ∧
    (∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = m.regs.get64 r) ∧
    Kept m.dmem st.data.dmem ∧ st.data.df = m.df) ∨ AtStop st

/-- A leaf at a stop call, RSP the start's and memory kept. -/
theorem g0_stop (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    {c np inp cm : BitVec 64} {n len t : Nat} (h : G0Ok m c np inp cm n len t) {S : SState}
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {st : MachineState}
    (hm : Match (g0Env m c np) S st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (GatherPost m inp cm n t k) st := by
  have hr : rspOf st.data = rspOf m := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]; show rspOf m + BitVec.ofInt 64 0 = _; simp
  obtain ⟨d, pc⟩ := st
  simp only at hpc hr
  subst hpc
  refine (stop_at hp hi (m := d) (by rw [hr]; exact fun j hj ↦ hm.kept_ro (g0_wf h) _ (h.below j hj))
    (by rw [hr]; exact h.belowNoWrap)).mono fun st hs ↦ .inr hs

/-- The inner loop's head for lane `0`, from a leaf whose state has `At103`. -/
theorem g0_go {m : MachineData} {c np inp cm : BitVec 64} {n len t : Nat}
    (h : G0Ok m c np inp cm n len t) {S : SState} (hS : At103 S = true) {d : MachineData}
    (hm : Match (g0Env m c np) S d) :
    GOOk d inp cm n t 0 ∧ d.dmem = m.dmem ∧
      ∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15], d.regs.get64 r = m.regs.get64 r := by
  obtain ⟨-, l64, l32, l10, -, -, l20⟩ := g0_loads h
  have hn25 : 25 * n < 2 ^ 64 := by have := h.colNoWrap; have := h.t; omega
  have hnS : nS.eval (g0Env m c np) = BitVec.ofNat 64 n := l20
  simp only [At103, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrax, hrcx⟩, hrdx⟩, hr9⟩, hrsi⟩, hrdi⟩, hr10⟩, hr8⟩, hkeep⟩, hrsp⟩, hmem⟩ := hS
  have hd : d.dmem = m.dmem := hm.dmem_eq_ro (g0_wf h) hmem
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, h.t, by rw [hd]; exact h.inpMap,
    h.inpNoWrap, by rw [hd]; exact h.colMap, h.colNoWrap, h.apart⟩, hd, fun r hr ↦ ?_⟩
  · rw [hm.regs .r9 _ hr9]; show (g0Env m c np).load 0 32 8 = _; rw [l32]; simp
  · rw [hm.regs .rdx _ hrdx]; show (g0Env m c np).load 0 32 8 = _; rw [l32]; simp
  · rw [hm.regs .r8 _ hr8]
    show (g0Env m c np).load 0 64 8 + (g0Env m c np).load 1 0 8 = _
    rw [l64, l10, gSrc, BitVec.add_comm]
    congr 2
    omega
  · rw [hm.regs .r10 _ hr10]; rfl
  · rw [hm.regs .rax _ hrax]
    show nS.eval (g0Env m c np) * BitVec.ofNat 64 8 = _
    rw [hnS, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [hm.regs .rcx _ hrcx]; exact hnS
  · rw [hm.regs .rsi _ hrsi]
    show n25S.eval (g0Env m c np) - g0Vars 92 - nS.eval (g0Env m c np) = _
    rw [n25_eval hnS, hnS]
    show BitVec.ofNat 64 (25 * n) - 0 - BitVec.ofNat 64 n = _
    have h1 : 25 * n % 2 ^ 64 = 25 * n := Nat.mod_eq_of_lt hn25
    have h2 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h0, h1, h2]
    omega
  · rw [hm.regs .rdi _ hrdi]; rfl
  · rcases List.mem_cons.mp hr with rfl | hr'
    · rw [hm.regs .rbx _ (hkeep .rbx (by simp))]; rfl
    rcases List.mem_cons.mp hr' with rfl | hr''
    · rw [hm.regs .rsp _ hrsp]; show rspOf m + BitVec.ofInt 64 0 = _; simp <;> rfl
    · rw [hm.regs r _ (hkeep r (List.mem_cons_of_mem _ hr''))]
      rfl

omit [Host] in
/-- The low `w` bits of a value below `2 ^ w`. -/
theorem low_toNat (w : Width) (x : BitVec 64) : (low w x).toNat = x.toNat % 2 ^ w.bits := by
  simp [low, BitVec.toNat_setWidth]

omit [Host] in
/-- The path of the 32-bit `div`: `25 n` and `n` fit in 32 bits. -/
theorem lt32_of_shr {n : Nat} (h25 : 25 * n < 2 ^ 64)
    (h : BitVec.ushiftRight (BitVec.ofNat 64 (25 * n) ||| BitVec.ofNat 64 n)
      (shiftCount .W64 32#64) = 0#64) :
    25 * n < 2 ^ 32 := by
  have hs : shiftCount .W64 32#64 = 32 := by decide
  rw [hs] at h
  change (BitVec.ofNat 64 (25 * n) ||| BitVec.ofNat 64 n) >>> 32 = 0#64 at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at this
  have h1 : 25 * n ≤ 25 * n ||| n := Nat.left_le_or
  rw [Nat.shiftRight_eq_div_pow] at this
  have h2 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
  omega

/-- **The gather**: from directive `52`, the machine reaches the gather's end with the block's
inputs gathered from the column, or a stop entry. -/
public theorem gather_spec (hp : Placed code k) {m : MachineData} {c np inp cm : BitVec 64}
    {n len t : Nat} (h : G0Ok m c np inp cm n len t) :
    Eventually (step1 Host.exe) (GatherPost m inp cm n t k) ⟨m, Host.addrOf (k + gStart)⟩ := by
  obtain ⟨-, -, -, -, -, -, l20⟩ := g0_loads h
  have hnS : nS.eval (g0Env m c np) = BitVec.ofNat 64 n := l20
  have hn25 : 25 * n < 2 ^ 64 := by have := h.colNoWrap; have := h.t; omega
  have hn0 : 512 ≤ n := by have := h.t; omega
  have hwf := g0_wf h
  have hv91 : (g0Env m c np).vars 91 = 25#64 := rfl
  have hv92 : (g0Env m c np).vars 92 = 0#64 := rfl
  -- At the inner loop's head: the lanes, from lane `0`.
  have h103 : ∀ {S : SState}, At103 S = true → ∀ st : MachineState,
      Match (g0Env m c np) S st.data → st.pc = Host.addrOf (k + giAt) →
      Eventually (step1 Host.exe) (GatherPost m inp cm n t k) st := by
    intro S hS st hm hpc
    obtain ⟨hgo, hd, hkeep⟩ := g0_go h hS hm
    obtain ⟨d, pc⟩ := st
    simp only at hpc hd hkeep hgo
    subst hpc
    refine (gOuter_spec hp 24 (by omega) hgo).mono fun st ⟨hpc2, hc2, hs2, hr2, hk2, hd2⟩ ↦
      .inl ⟨hpc2, by rw [← hd]; exact hc2, fun a ha ↦ ?_, fun r hr ↦ (hr2 r hr).trans (hkeep r hr),
        by rw [← hd]; exact hk2, hd2.trans (hm.df.trans rfl)⟩
    rw [hs2 a fun h' ↦ ha (region_inp h.inpNoWrap h'), hd]
  -- The gather's end before lane `0`: `n ≤ 25 n` refutes it.
  have hle : (SBool.or (.cmp .ult .W64 nS (.bin .sub .W64 n25S (.var 92)))
      (.cmp .eq .W64 nS (.bin .sub .W64 n25S (.var 92)))).eval (g0Env m c np) = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [hnS, n25_eval hnS, hv92]
    have : BitVec.ofNat 64 (25 * n) - 0#64 = BitVec.ofNat 64 (25 * n) := BitVec.sub_zero _
    rw [this]
    have hlt : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (25 * n)) = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
      omega
    rw [hlt]; rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, hw1, hc3⟩ := wG1_leaves
  subst hc3
  refine walk_then hp hw1 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl (g0_match h)
    ⟨fun st hl ↦ g0_stop hp (by decide) h wG1_stops.1 hl.1 hl.2.2,
      fun st hl ↦ g0_stop hp (by decide) h wG1_stops.2 hl.1 hl.2.2, fun st hl ↦ ?_,
      fun st hl ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    obtain ⟨hm, ⟨hcs, -⟩, hpc⟩ := hl
    obtain ⟨d0, pc0⟩ := st
    simp only [Stop.Ok] at hpc hm
    subst hpc
    obtain ⟨hrax, hrcx, hrdx, -, -⟩ := wG1_S2
    have h32 : 25 * n < 2 ^ 32 := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq] at hcs
      rw [n25_eval hnS, hnS] at hcs
      exact lt32_of_shr hn25 hcs
    have erax : d0.regs.get64 .rax = BitVec.ofNat 64 (25 * n) := by
      rw [hm.regs .rax _ hrax]
      show UnOp.apply .trunc .W32 (n25S.eval (g0Env m c np)) = _
      rw [n25_eval hnS]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [show Width.W32.bits = 32 from rfl]
      rw [Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (by omega)]
    have ercx : d0.regs.get64 .rcx = BitVec.ofNat 64 n := by rw [hm.regs .rcx _ hrcx]; exact hnS
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 91) (j := 92)
      (single_infix hp.1 code_78) hm ?_ ?_ ?_ ?_) fun s hs ↦ ?_
    · rw [hm.regs .rdx _ hrdx]; rfl
    · rw [ercx]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [low_toNat] at this
      simp at this
      omega
    · rw [hv91, erax, ercx]
      apply BitVec.eq_of_toNat_eq
      simp only [udivW, low_toNat, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl,
        Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
      rw [Nat.mul_div_cancel _ (by omega)]
    · rw [hv92, erax, ercx]
      apply BitVec.eq_of_toNat_eq
      simp only [umodW, low_toNat, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
      rw [Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mul_mod_left]
    obtain ⟨hps, hms⟩ := hs
    obtain ⟨d1, d2, d3, d4, hw2, hd1⟩ := wG2b_leaves
    subst hd1
    refine walk_then hp hw2 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms ⟨fun st hl ↦ ?_,
        fun st hl ↦ g0_stop hp (by decide) h wG2_rsp.2.2.1 hl.1 hl.2.2,
        fun st hl ↦ g0_stop hp (by decide) h wG2_rsp.2.2.2 hl.1 hl.2.2,
        fun st hl ↦ h103 wG2_at.2 st hl.1 hl.2.2, trivial⟩
    exfalso
    obtain ⟨-, ⟨hcs, -⟩, -⟩ := hl
    simp only [SBool.eval] at hcs hle
    rcases Bool.or_eq_true_iff.mp hle with h' | h' <;> simp [h'] at hcs
  · -- The 64-bit `div`.
    obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨d0, pc0⟩ := st
    simp only [Stop.Ok] at hpc hm
    subst hpc
    obtain ⟨hrax, hrcx, hrdx, -, -⟩ := wG1_S3
    have erax : d0.regs.get64 .rax = BitVec.ofNat 64 (25 * n) := by
      rw [hm.regs .rax _ hrax]; exact n25_eval hnS
    have ercx : d0.regs.get64 .rcx = BitVec.ofNat 64 n := by rw [hm.regs .rcx _ hrcx]; exact hnS
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 91) (j := 92)
      (single_infix hp.1 code_69) hm ?_ ?_ ?_ ?_) fun s hs ↦ ?_
    · rw [hm.regs .rdx _ hrdx]; rfl
    · rw [ercx, low_W64]
      intro h0
      have := congrArg BitVec.toNat h0
      simp at this
      omega
    · rw [hv91, erax, ercx]
      apply BitVec.eq_of_toNat_eq
      simp only [udivW, low_W64, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mul_div_cancel _ (by omega)]
    · rw [hv92, erax, ercx]
      apply BitVec.eq_of_toNat_eq
      simp only [umodW, low_W64, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hn25, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mul_mod_left]
    obtain ⟨hps, hms⟩ := hs
    obtain ⟨d1, d2, d3, d4, hw2, hd4⟩ := wG2a_leaves
    subst hd4
    refine walk_then hp hw2 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms
      ⟨fun st hl ↦ g0_stop hp (by decide) h wG2_rsp.1 hl.1 hl.2.2,
        fun st hl ↦ g0_stop hp (by decide) h wG2_rsp.2.1 hl.1 hl.2.2,
        fun st hl ↦ h103 wG2_at.1 st hl.1 hl.2.2, fun st hl ↦ ?_, trivial⟩
    exfalso
    obtain ⟨-, ⟨hcs, -⟩, -⟩ := hl
    rw [hle] at hcs
    cases hcs

end

end ProverAsm.Witness.X64.Tramp.Fc
