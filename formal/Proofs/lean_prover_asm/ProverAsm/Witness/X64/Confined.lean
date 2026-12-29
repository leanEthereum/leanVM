module

public import ProverAsm.Runtime.RegsIn

/-!
# Confined runs of the witness's functions

A walk (`walk_thenRun`) and a call of `memcpy` (`memcpy_run`) as steps inside a segment (`RunStepIn`), and the bytes
of a part of a
region (`inRange_sub`).
-/

namespace ProverAsm.Witness.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-- A part of a region: its bytes are the region's. -/
theorem inRange_sub {a : BitVec 64} {o n N i : Nat} (h : o + n ≤ N) (hN : N ≤ 2 ^ 64) (hi : i < n) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_ofNat (by omega) hN

/-- A byte of a part of a region is the region's. -/
theorem inRange_part {a q : BitVec 64} {o n N : Nat} (h : o + n ≤ N) (hN : N ≤ 2 ^ 64) (hq : InRange
    (a + BitVec.ofNat 64 o) n q) :
    InRange a N q := by
  have := inRange_sub (a := a) h hN (i := (q - (a + BitVec.ofNat 64 o)).toNat) hq
  rwa [BarFix.at_off] at this

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop}

/-- A run of the code within `Rd` and `Wr` is a run inside a segment. -/
theorem toRun {st : MachineState} {P : MachineState → Prop} (h : Eventually (step1Acc Rd Wr Host.exe) P st) :
    Eventually (RunStepIn Host.exe rt Rd Wr) P st :=
  h.of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-- `walk_thenIn` inside a segment, whose steps may also be calls of `memcpy`. -/
theorem walk_thenRun {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
        (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hin : EnvIn Rd Wr env) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually (RunStepIn Host.exe rt Rd Wr) R st') lv) :
    Eventually (RunStepIn Host.exe rt Rd Wr) R st :=
  Cfg.walk_thenR (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) hp hw hwf hret (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    (fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) hpc hm cont

/-- **A call of `memcpy`**, one step inside a segment that may read its source and write its destination and its
stack. -/
theorem memcpy_run {S : Nat} (hb : rt.budget ≤ S) {st : MachineState} (hpc : st.pc = Kraken.label! "memcpy")
    (h : MemcpyPre st.data ∧ StackOk st.data S ∧ st.data.df = false)
    (hrd : ∀ q, InRange (reg st.data .rsi) (reg st.data .rdx).toNat q → Rd q)
    (hwr : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q → Wr q)
    (hs : ∀ q, scratchRet st.data S q → Rd q ∧ Wr q) :
    Eventually (RunStepIn Host.exe rt Rd Wr)
      (RetOf (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) st.data) st :=
  .step _ _ (.inr (.inl ⟨S, hb, hpc, h.1, h.2.1, h.2.2, fun q hq ↦ hq.elim (hrd q) fun h ↦ (hs q h).1,
    fun q hq ↦ hq.elim (hwr q) fun h ↦ (hs q (BarFix.toRet h)).2, fun _ h ↦ h⟩)) fun _ h ↦ .done _ h

/-- `memcpy_run` at a walk's leaf that calls it. -/
theorem memcpy_leaf {S k i : Nat} {env : Env} (hb : rt.budget ≤ S) {st : MachineState} (hpc : Stop.Ok env k st
    (.call "memcpy" i))
    (h : MemcpyPre st.data ∧ StackOk st.data S ∧ st.data.df = false)
    (hrd : ∀ q, InRange (reg st.data .rsi) (reg st.data .rdx).toNat q → Rd q)
    (hwr : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q → Wr q)
    (hs : ∀ q, scratchRet st.data S q → Rd q ∧ Wr q) {P : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      UpToScratch S MemcpyPost st.data st'.data ∧ st'.data.df = false →
          Eventually (RunStepIn Host.exe rt Rd Wr) P st') :
    Eventually (RunStepIn Host.exe rt Rd Wr) P st :=
  (memcpy_run hb hpc.1 h hrd hwr hs).bindR fun st' h' ↦ cont st' (h'.1.trans hpc.2) h'.2.1 h'.2.2

/-- A run within `Rd` and `Wr` is one within larger sets. -/
theorem run_mono {Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q)
    {P : MachineState → Prop} {st : MachineState} (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) :
    Eventually (RunStepIn Host.exe rt Rd' Wr') P st :=
  h.of_imp fun _ _ h ↦ runStepIn_mono hRd hWr h

end

end

end ProverAsm.Witness.X64
