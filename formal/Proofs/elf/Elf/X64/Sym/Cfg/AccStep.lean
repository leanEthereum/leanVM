module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.Call2
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A cut proof's other steps, under any step relation

A cut proof under a step relation `tr` that takes every step reading only `Rd` and writing only `Wr`
(`Elf.X64.Sym.Cfg.Acc`) also takes the steps that are not a walk from a cut:

- `step_divAcc`: a `div` (`step_div`) accesses no memory, a step within any `Rd` and `Wr`;
- `walk_thenR`: a walk from a state the cut's environment describes (after a division), its regions
  within `Rd` and `Wr`, then a continuation under `tr`;
- `panic_walkR`: a block to a panic (`panic_walk`);
- `At2.callR`: a call leaf (`At2.call`), the callee's contract under `tr` (`SpecR`).
-/

namespace NativeRustcX64.Sym

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`div r` within any bytes**: `step_div`, its step accessing no memory. -/
theorem step_divAcc {Rd Wr : BitVec 64 → Prop} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {k : Nat}
    (hk : [divDir w r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r)) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data) ⟨m, Host.addrOf k⟩ := by
  -- the step's accesses are in the regions of an environment with none
  refine (Host.eventually_of_interpE (env := { env with regions := [] }) hk ?_).accMono
    (fun _ ⟨_, _, _, hb, _⟩ => by simp at hb) (fun _ ⟨_, _, _, hb, _⟩ => by simp at hb)
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      rm = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      Match env (afterDiv i j S) { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (m.regs.get64 r)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (m.regs.get64 r)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
      Kraken.Effects.AllEnv, Kraken.Effects.AllAcc, get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

variable {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}
  {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}

/-- `walk_thenAcc` under any step relation `tr` that takes every step reading only `Rd` and writing only
`Wr`, the continuation under `tr`. -/
theorem walk_thenR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) {i : Nat}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually tr R st') lv) :
    Eventually tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (run_reachesAcc hp hw hwf (fun _ h => mem_of_allOf hret h) hm hRd hWr)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- **A block whose only leaf calls `l`** (`panic_walk`), under any step relation `tr` that takes every step
reading only `Rd` and writing only `Wr`, which hold `env`'s regions. -/
theorem panic_walkR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k)
    (hwf : env.WFRo) (hS : stFree none S = true) {j r : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : run code jt cuts j S = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    Eventually tr (fun s => s.pc = Kraken.Labels.label! l) st :=
  walk_thenR (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hlift hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ ⟨rfl, trivial⟩ hRd hWr hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

end

namespace Cfg

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call leaf** (`At2.call`), the callee's contract under any step relation `tr` (`SpecR`). -/
theorem At2.callR {tr : MachineState → (MachineState → Prop) → Prop} (hA : At2 k m0 fsz Out H A P g st)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : SpecR tr (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2)
      st1 :=
  call_leafR hpc hspec hPc fun _ hpc2 hsp2 hq =>
    .done _ (At2.call_result hA hm hi hok hpc2 hsp2 hq hB)

end

end Cfg

end NativeRustcX64.Sym
