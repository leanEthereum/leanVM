module

public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcProverX64.Transcript.Code.Bcmp
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Bcmp

/-!
# A cut proof of a counted loop of the pinned assembly: `bcmp`

`bcmp(a, b, n)` of the pinned x86-64 assembly (`transcript-x86_64.s`), at `n = 4`: a byte loop, one
head (directive 5, `.LBcmp_2`), two exits (a byte differs, RAX 1; the end, RAX 0). The cuts are the
entry (`Cut.entry`: the frame, the two arrays as regions 1 and 2 at RDI and RSI) and the head (RAX
the counter, ghost 18, below 4, the bound that places the indexed loads).

- `wEntry`, `wHead`: the walks from each cut, the leaves checked by the kernel (`sym_walk`);
- `head_step`: from the head, the machine reaches the exit, or the head again with a smaller
  measure `4 - counter` (`At.walk`, `At.next`, `At.exit`, each edge one `decide +kernel`);
- `bcmp_spec`: from the entry, with `n = 4`, the machine reaches the exit (`At.entry`, the walk from
  the entry, `Cfg.spec`). The exit: the return address, RSP past it, the callee-saved registers and
  the mapped bytes kept, memory as it was, RAX 0 or 1.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Bcmp

open NativeRustcProverX64.Transcript.Bcmp

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

/-- The entry: no frame beyond the return address; `a` at RDI and `b` at RSI, four bytes each. -/
def entry : Cut := Cut.entry 0 [(5, 4), (4, 4)]

/-- The loop head: RAX the counter (ghost 18), below 4; RCX holds the byte read, unlisted; the other
registers as at the entry. -/
def head : Cut where
  i := 5
  rs := [(17, 8), (5, 4), (4, 4)]
  regs := (entry.regs.filter (·.1 ≠ .rcx)).map (fun p => if p.1 = .rax then (.rax, .var 18) else p)
  words := entry.words
  bounds := [(.var 18, 4)]

/-- No write leaves the registers' frame: nothing is written. -/
def X : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- At the entry, the length is 4. -/
def Pe : (Nat → BitVec 64) → MachineData → Prop := fun g _ => g 3 = 4

/-- At the head, the length is 4 and the counter is below it. -/
def Ph : (Nat → BitVec 64) → MachineData → Prop := fun g _ => g 3 = 4 ∧ (g 18).toNat < 4

sym_walk wEntry := run code (jumpTable code) [5] entry.i entry.S

sym_walk wHead := run code (jumpTable code) [5] head.i head.S

/-- The back edge: the counter is one more. -/
def step : List (Nat × Sym) := [(18, .bin .add .W64 (.var 18) (.lit 1))]

section
variable [Host]

theorem gOf_step {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    gOf step (head.envAt k g d) 18 = g 18 + 1 := by
  simp [step, gOf, sv, Sym.eval, BinOp.apply]
  rfl

/-- The exit: the return address, RSP past it, the callee-saved registers and the mapped bytes
kept, memory as it was, RAX 0 or 1. -/
def Done (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem (fun _ => False) ∧
    (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1)

/-- An exit leaf: `At.exit`, RAX the literal `v`. -/
theorem done_of {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {a : Sym} {v : Nat}
    (hA : At k m0 0 head X P g st) (hm : Match (head.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (head.envAt k g st.data)))
    (hok : exitOk 0 head S a [] = true) (hrax : S.reg .rax = some (.lit v)) (hv : v = 0 ∨ v = 1) :
    Done m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  refine ⟨h1, h2, h3, h4.mono fun q hq => ?_, ?_⟩
  · exact hq.elim id fun h => (not_inLim_nil h).elim
  · rw [hm.regs .rax _ hrax]
    rcases hv with rfl | rfl <;> simp [Sym.eval]

/-- **The loop head**: from the head, the machine reaches the exit, or the head again with a smaller
measure. -/
theorem head_step {k : Nat} {m0 : MachineData} (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k m0 0 head X Ph g st) :
    Eventually (step1 Host.exe) (fun st' => Done m0 st' ∨ ∃ g', At k m0 0 head X Ph g' st' ∧
      4 - (g' 18).toNat < 4 - (g 18).toNat) st := by
  refine At.walk hp hA (cuts := [5]) (jt := jumpTable code) wHead (by simp [AllOf, Stop.RetOk]) ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inl (done_of hA hm hpc (by decide +kernel) rfl (.inr rfl)))
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h3, h18⟩ := hA.p
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at hc
    have hg : gOf step (head.envAt k g st.data) 18 = g 18 + 1 := gOf_step
    have hne : g 3 ≠ g 18 + 1 := by
      have h1 := hc.1
      change (!low .W64 (g 3) == low .W64 (ext .W64 (low .W64 (g 18) + low .W64 1#64))) = true at h1
      simpa [low, ext] using h1
    have hlt : (g 18 + 1).toNat < 4 := by
      rw [h3] at hne
      bv_omega
    refine .done _ (.inr ⟨_, hA.next (B := head) hm hpc (σ := step)
      (p := 3) (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => ?_) (fun a h => ?_) ?_, ?_⟩)
    · simp only [head, List.mem_singleton] at hq
      subst hq
      show (gOf step (head.envAt k g st.data) 18).toNat < 4
      rw [hg]
      exact hlt
    · exact h.elim id fun h => (not_inLim_nil h).elim
    · exact ⟨h3, by rw [hg]; exact hlt⟩
    · have hts : (g 18 + 1).toNat = (g 18).toNat + 1 := by bv_omega
      rw [hg]
      omega
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inl (done_of hA hm hpc (by decide +kernel) rfl (.inl rfl)))

/-- **`bcmp` at `n = 4`**: from the entry, with RDX 4, the machine reaches the exit. -/
theorem bcmp_spec {k : Nat} {m0 : MachineData} (hp : Placed code k)
    (hwf : (entry.envAt k (fixedG m0 0) m0).WFRo) (hn : m0.regs.get64 .rdx = 4) :
    Eventually (step1 Host.exe) (Done m0) ⟨m0, Host.addrOf k⟩ := by
  have hA : At k m0 0 entry X Pe (fixedG m0 0) ⟨m0, Host.addrOf k⟩ :=
    At.entry hwf ((fixedG_reg m0 0 .rdx).trans hn)
  have hv3 : (entry.envAt k (fixedG m0 0) m0).vars 3 = 4 := hA.p
  refine At.walk hp hA (cuts := [5]) (jt := jumpTable code) wEntry (by simp [AllOf, Stop.RetOk]) ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hv3] at hc
    revert hc
    decide
  · intro st' ⟨hm, hc, hpc⟩
    have hh : At k m0 0 head X Ph (gOf [(18, .lit 0)] (entry.envAt k (fixedG m0 0) m0)) st' :=
      hA.next (B := head) hm hpc (σ := [(18, .lit 0)]) (p := 3) (lim := [])
        (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
        (fun q hq => by
          simp only [head, List.mem_singleton] at hq
          subst hq
          show (gOf [(18, .lit 0)] (entry.envAt k (fixedG m0 0) m0) 18).toNat < 4
          simp [gOf, sv, Sym.eval])
        (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
        ⟨hA.p, by simp [gOf, sv, Sym.eval]⟩
    exact Cfg.spec (node := fun _ => head) (X := fun _ => X) (fact := fun _ => Ph)
      (μ := fun _ g _ => 4 - (g 18).toNat) (j := 0)
      (fun _ _ _ h => Eventually.mono (head_step hp h) fun _ h' =>
        h'.imp id fun ⟨g', hA', hlt⟩ => ⟨0, g', hA', hlt⟩) hh

end

/-- info: 'NativeRustcX64.Sym.Cfg.Test.Bcmp.bcmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bcmp_spec

/-! ## Vector registers of a cut

A template's vector register is its lanes over ghosts; an edge checks them lane by lane under `σ`,
zero past either list. -/

/-- A target cut with ymm0 = lanes (ghost 20, ghost 21). -/
def vcut : Cut := { head with vregs := [(.mm0, [.var 20, .var 21])] }

/-- The substitution: ghost 20 is the counter xor 1, ghost 21 is itself. -/
def vstep : List (Nat × Sym) := [(20, .bin .xor .W64 (.var 18) (.lit 1))]

/-- A leaf with ymm0 holding those lanes and a zero third lane. -/
def vleaf : SState := { init [] with vregs := [(.mm0, [.bin .xor .W64 (.var 18) (.lit 1), .var 21, .lit 0])] }

example : vregOk vstep [] head vcut vleaf (.mm0, [.var 20, .var 21]) = true := by decide +kernel

/-- A lane that differs is refused. -/
example : vregOk vstep [] head vcut vleaf (.mm0, [.var 21, .var 20]) = false := by decide +kernel

/-- So is a register the leaf does not know. -/
example : vregOk vstep [] head vcut vleaf (.mm1, [.var 20]) = false := by decide +kernel

end

end NativeRustcX64.Sym.Cfg.Test.Bcmp
