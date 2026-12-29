module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# Inline pool dispatches: `POOL`'s setup at `POOL`'s test (x86-64)

A dispatch whose caller has not set the pool up yet (`ProveStateUninit`'s path: `POOL`'s `Once`
word not `0`, `PoolUninit`) takes the slow path at `POOL`'s test: it calls
`OnceLock<&Pool>::initialize` (`poolInitLabel`, `PoolInitSpec`) and jumps back to the lock, right
after the test. `init_step` runs it, for any contract of the call (`CallOrStop`):

- the walk from `POOL`'s test (`onceS`: region `0` the frame, RSP its `16`, region `1` `POOL`'s `12`
  bytes, read-only): each leaf the call's (`initLeaf`: the return address pushed at region `0`'s
  `8`, nothing else written, the registers `kr` kept) or one with `POOL` initialized (`cOnce` false),
  which `PoolUninit` refutes (`initOk`);
- the call, under its contract, with its precondition from the facts at the call's entry
  (`AtSetupCall`);
- the walk from the call's return to the lock (`jmpOk`: one leaf, nothing written, `kr` kept).

The end: at the lock's directive, RSP region `0`'s `16`, memory, the registers `kr` and the
direction flag the call's return's.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load)

@[expose] public section

/-- At `POOL`'s test before the pool's setup: region `0` the frame's `fsz` bytes (RSP its `16`), `1`
`POOL`'s `12` bytes (read-only). -/
def onceS (fsz : Nat) : SState := initRo [1] [fsz, 12] [(.rsp, .ptr 0 16)] [(poolLabel, 1)]

/-- **The setup's call leaf**: `l` called, returning to `back`; the return address pushed at region
`0`'s `8`, nothing else written; `kr` kept. -/
def initLeaf (l : Label) (kr : List Reg64) (back : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .call l back) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S && keepsAll lf.S kr

/-- **`POOL`'s test's leaves before the setup**: each at a cut or the setup's call, and each the
call's leaf or one with `POOL` initialized (`cOnce` false), which `PoolUninit` refutes. -/
def initOk (l : Label) (kr : List Reg64) (back : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ (stopIsAt lf.stop || decide (lf.stop = .call l back)) &&
    (initLeaf l kr back lf || decide ((cOnce, false) ∈ lf.conds))

/-- **The jump back's one leaf**: at `s`, RSP region `0`'s `16`, nothing written, `kr` kept. -/
def jmpOk (s : Nat) (kr : List Reg64) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .at s) &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && writesIn [] lf.S && keepsAll lf.S kr
  | _ => false

/-- A word's test `x & x = 0` at width 32: its low `32` bits zero. -/
theorem eq32_and_self (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 ^ 32 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self, low_ext, low_zero]
  by_cases h : x.toNat % 2 ^ 32 = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    exact h
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [toNat_low] at this
    exact h this

section
variable [Host]

/-- **At the setup's entry**, called from the frame at `base` (RSP its `16` before the call) with
data `d0`: RSP `base + 8`, the return address `back` pushed there, memory `d0`'s but the frame's
lowest `16` bytes, the registers `kr` and the direction flag `d0`'s. -/
structure AtSetupCall (k back : Nat) (base : BitVec 64) (kr : List Reg64) (d0 m : MachineData) :
    Prop where
  rsp : rspOf m = base + 8#64
  ret : WordAt m.dmem (base + 8#64) 8 (Host.addrOf (k + back)).toBitVec.toNat
  retA : retOf m = Host.addrOf (k + back)
  kept : Kept d0.dmem m.dmem
  same : SameOutside d0.dmem m.dmem (InRange base 16)
  regs : ∀ r ∈ kr, reg m r = reg d0 r
  df : m.df = d0.df

end

end

public section

variable [Host] {code : List Directive} {k : Nat}

/-- **`POOL`'s setup**: from `POOL`'s test (`s`) with `POOL` not initialized, under the setup's
contract (`P`, `Q`, stopping in `Stp`, keeping the frame mapped), to a stop in `Stp` or the lock's directive `s'`
after the
jump back from `back`, memory and the registers `kr` the call's return's. -/
theorem init_step (hp : Placed code k) {jt : List (Nat × Nat)} {cuts cuts' : List Nat}
    {s back s' fsz : Nat} {l : Label} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS fsz) = some lv) (hok : initOk l kr back lv = true)
    (hw' : run code jt cuts' back (callS fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    {Stp : MachineState → Prop} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : CallOrStop Stp (Kraken.label! l) P Q) {base : BitVec 64}
    (hQk : ∀ m m', Q m m' → ∀ q, InRange base fsz q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (h16 : 16 ≤ fsz) (hnw : NoWrap base fsz) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = base + 16#64)
    (hmap : Mapped st.data.dmem base fsz) (hPnw : NoWrap (addrOf poolLabel) 12)
    (hPmap : Mapped st.data.dmem (addrOf poolLabel) 12) (hap : Apart base fsz (addrOf poolLabel) 12)
    (hun : PoolUninit st.data.dmem)
    (hpre : ∀ m, AtSetupCall k back base kr st.data m → P m) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ m m', AtSetupCall k back base kr st.data m ∧
      Q m m' ∧ st'.pc = Host.addrOf (k + s') ∧ rspOf st'.data = base + 16#64 ∧
      (∀ q, st'.data.dmem.get? q = m'.dmem.get? q) ∧ (∀ r ∈ kr, reg st'.data r = reg m' r) ∧
      st'.data.df = m'.df) st := by
  -- The test's environment: the frame, `POOL`'s `12` bytes, the call's return address.
  set env : Env := { Env.ofMachine st.data [(base, fsz), (addrOf poolLabel, 12)] (fun _ ↦ 0)
    (Host.addrOf (k + back)).toBitVec with roRegions := [1] } with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmap, hnw⟩, ⟨hPmap, hPnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1
    cases h2
    exact hap
  have hm0 : Match env (onceS fsz) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st.data = base + BitVec.ofInt 64 16
    exact hrsp
  -- `POOL`'s `Once` word is not `0`: the test takes the setup's call.
  have hLonce : cOnce.eval env = true := by
    have hl : env.load 1 8 4 = BitVec.ofNat 64 3 := eval_load (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 3
      exact hun)
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = true
    rw [hl]
    decide
  have hret : ∀ lf ∈ lv, lf.stop.RetOk env k := fun lf hlf ↦ by
    have h1 := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1.1 with h | h
    · exact retOk_of_stopIsAt h
    · rw [h]; rfl
  refine walk_cases hp hw hwf hret hpc hm0 fun lf hlf st1 h1 ↦ ?_
  obtain ⟨hm1, hcs, hpc1⟩ := h1
  have hg := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok lf hlf)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
  rcases hg.2 with hg | hbad
  swap
  · have h := mem_of_allOf hcs hbad
    simp only at h
    rw [hLonce] at h
    cases h
  simp only [initLeaf, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hstop, hrsp1⟩, hmem⟩, hwi⟩, hkeep⟩ := hg
  rw [hstop] at hpc1
  obtain ⟨hpcl, hret1⟩ := hpc1
  have hb0 : env.regions[0]? = some (base, fsz) := rfl
  -- Memory: the return address at region `0`'s `8`, else as before.
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange base 16) := fun q hq ↦ by
    by_cases hin : InRange base fsz q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm1.mem 0 base fsz hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm1 hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hretw := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm1.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by omega)
      (wroteAt_get (by rw [hmem]; decide)))
  have hrspm : rspOf st1.data = base + 8#64 := (hm1.regs .rsp _ hrsp1).trans (by
    show base + BitVec.ofInt 64 8 = base + 8#64
    rfl)
  have hA : AtSetupCall k back base kr st.data st1.data :=
    ⟨hrspm, hretw, hret1, hm1.kept_ro hwf, hs,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr, hm1.df⟩
  obtain ⟨dm, pcm⟩ := st1
  have hpc0 : pcm = Kraken.label! l := hpcl
  subst hpc0
  refine Eventually.bind (hspec dm (hpre dm hA)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hq⟩ | hstop2
  swap
  · exact .done _ (.inl hstop2)
  -- The jump back to the lock.
  have hkm : Mapped st2.data.dmem base fsz := fun i hi ↦ hQk _ _ hq _ (inRange_of_lt _ hi) (hA.kept _ (hmap i hi))
  have hrsp2' : rspOf st2.data = base + 16#64 := by
    rw [hrsp2, hA.rsp, BitVec.add_assoc]
    rfl
  set env' : Env := Env.ofMachine st2.data [(base, fsz)] with henv'
  have hwf' : env'.WFRo := (Env.wf_of (env := env') ⟨⟨hkm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm2 : Match env' (callS fsz) st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st2.data .rsp = base + BitVec.ofInt 64 16
    exact hrsp2', trivial⟩ trivial trivial trivial
  obtain ⟨lf', rfl⟩ : ∃ lf', lv' = [lf'] := by
    match lv', hok' with
    | [lf'], _ => exact ⟨lf', rfl⟩
    | [], h' => simp [jmpOk] at h'
    | _ :: _ :: _, h' => simp [jmpOk] at h'
  simp only [jmpOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨-, hstop'⟩, hrsp'⟩, hwi'⟩, hkeep'⟩ := hok'
  refine walk_cases hp hw' hwf' (fun lf hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop']; trivial)
    (hpc2.trans hA.retA) hm2 fun lf hlf st3 h3 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc3⟩ := h3
  rw [hstop'] at hpc3
  refine .done _ (.inr ⟨dm, st2.data, hA, hq, hpc3, ?_, fun q ↦ ?_, fun r hr ↦ ?_, hm3.df⟩)
  · exact (hm3.regs .rsp _ hrsp').trans (by
      show base + BitVec.ofInt 64 16 = base + 16#64
      rfl)
  · exact get?_of_unwritten hm3 hwf' hwi' fun r hr ↦ by cases hr
  · exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep' hr

end

#guard_axioms init_step

end ProverX64V3Clmul.DispKit
