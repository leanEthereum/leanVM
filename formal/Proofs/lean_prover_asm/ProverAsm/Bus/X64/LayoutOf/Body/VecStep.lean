module

public import Elf.X64.Sym.Sound
import ProverAsm.Heavy

/-!
# Vector instructions run by their semantics

The symbolic executor has no rule for `vpaddb`, `vpaddw` and `vpcmpeqw`. A stretch of code with them runs here
instruction by instruction, each by Kraken's semantics: `vstep` for an instruction on registers, `vstep_mem` for one
with a constant in memory. The state changes in its vector registers alone.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Host]

/-- A directive of placed code, at its place. -/
theorem placed_at {code : List Directive} {k i : Nat} (hp : Placed code k) {d : Directive} (hi : code[i]? = some d) :
    [d].IsInfixAt Host.prog (k + i) :=
  List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by simpa using hj
    exact hp.1.getElem?_of hi rfl

omit [Host] in
theorem get_set_self (z : RegZmms) (d : RegMm) (v : BitVec 256) :
    (z.set (w := .W256) (.ymm d) v).get (w := .W256) (.ymm d) = v := by
  show ((z.set512 d (v.setWidth 512)).get512 d).extractLsb' 0 256 = v
  rw [get512_set512, ite_eq_left rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 512 by omega]

omit [Host] in
theorem get_set_ne (z : RegZmms) {d r : RegMm} (h : r ≠ d) (v : BitVec 256) :
    (z.set (w := .W256) (.ymm d) v).get (w := .W256) (.ymm r) = z.get (w := .W256) (.ymm r) := by
  show ((z.set512 d (v.setWidth 512)).get512 r).extractLsb' 0 256 = _
  rw [get512_set512, ite_eq_right (Ne.symm h)]
  rfl

omit [Host] in
theorem get_setx_self (z : RegZmms) (d : RegMm) (v : BitVec 128) :
    (z.set (w := .W128) (.xmm d) v).get (w := .W256) (.ymm d) = v.setWidth 256 := by
  show ((z.set512 d (v.setWidth 512)).get512 d).extractLsb' 0 256 = _
  rw [get512_set512, ite_eq_left rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 512 by omega]

omit [Host] in
theorem get_setx_ne (z : RegZmms) {d r : RegMm} (h : r ≠ d) (v : BitVec 128) :
    (z.set (w := .W128) (.xmm d) v).get (w := .W256) (.ymm r) = z.get (w := .W256) (.ymm r) := by
  show ((z.set512 d (v.setWidth 512)).get512 r).extractLsb' 0 256 = _
  rw [get512_set512, ite_eq_right (Ne.symm h)]
  rfl

/-- **An instruction on vector registers**, its semantics a change of the state. -/
theorem avx_step {w : AvxWidth} {op : AvxOperation w} {k : Nat}
    (hdp : [Kraken.Directive.instr (.avx .W64 w op)].IsInfixAt Host.prog k) {s s' : MachineData}
    (h : ∀ p next, op.interp p s next = next s') :
    Eventually (step1 Host.exe) (fun st ↦ st = ⟨s', Host.addrOf (k + 1)⟩) ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hdp
  show (op.interp _ s _).All _
  rw [h]
  rfl

/-- **An instruction that writes a 256-bit register.** -/
theorem vstep {op : AvxOperation .W256} {k : Nat}
    (hdp : [Kraken.Directive.instr (.avx .W64 .W256 op)].IsInfixAt Host.prog k)
    {s : MachineData} {z : RegZmms} {d : RegMm} {v : BitVec 256}
    (h : ∀ p next, op.interp p { s with zmms := z } next = next { s with zmms := z.set (w := .W256) (.ymm d) v }) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ z' : RegZmms, st = ⟨{ s with zmms := z' }, Host.addrOf (k + 1)⟩ ∧
      z'.get (w := .W256) (.ymm d) = v ∧ ∀ r, r ≠ d → z'.get (w := .W256) (.ymm r) = z.get (w := .W256) (.ymm r))
      ⟨{ s with zmms := z }, Host.addrOf k⟩ :=
  (avx_step hdp h).mono fun _ e ↦ ⟨_, e, get_set_self z d v, fun _ hr ↦ get_set_ne z hr v⟩

/-- **An instruction that writes a 128-bit register**, the bits above it cleared. -/
theorem vstepx {op : AvxOperation .W128} {k : Nat}
    (hdp : [Kraken.Directive.instr (.avx .W64 .W128 op)].IsInfixAt Host.prog k)
    {s : MachineData} {z : RegZmms} {d : RegMm} {v : BitVec 128}
    (h : ∀ p next, op.interp p { s with zmms := z } next = next { s with zmms := z.set (w := .W128) (.xmm d) v }) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ z' : RegZmms, st = ⟨{ s with zmms := z' }, Host.addrOf (k + 1)⟩ ∧
      z'.get (w := .W256) (.ymm d) = v.setWidth 256 ∧
      ∀ r, r ≠ d → z'.get (w := .W256) (.ymm r) = z.get (w := .W256) (.ymm r))
      ⟨{ s with zmms := z }, Host.addrOf k⟩ :=
  (avx_step hdp h).mono fun _ e ↦ ⟨_, e, get_setx_self z d v, fun _ hr ↦ get_setx_ne z hr v⟩

/-- A state that `S` describes, with other vector registers, of which `S` then says nothing. -/
theorem match_zmms {env : Env} {S : SState} {s : MachineData} (hm : Match env S s) (z : RegZmms) :
    Match env { S with vregs := [] } { s with zmms := z } :=
  { hm with vregs := fun _ _ h ↦ nomatch h }

/-- **An instruction whose last source is a constant in memory**, of the quadwords `ls`, the value `c`. -/
theorem vstep_mem {op : AvxOperation .W256} {k : Nat}
    (hdp : [Kraken.Directive.instr (.avx .W64 .W256 op)].IsInfixAt Host.prog k) {s : MachineData} {env : Env}
        {S : SState}
    (hwf : env.WFRo) (hm : Match env S s) {src : AvxRegOrMem .W256} {ls : List Sym}
    (hS : ({ S with vregs := [] } : SState).readV src = some ls) {c : BitVec 256}
    (hc : ∀ x : BitVec 256, VecOk env ls x → x = c) {z : RegZmms} {d : RegMm} {f : BitVec 256 → BitVec 256}
    (h : ∀ p next, op.interp p { s with zmms := z } next = src.interp { s with zmms := z } p fun b s' ↦
      next { s' with zmms := s'.zmms.set (w := .W256) (.ymm d) (f b) }) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ z' : RegZmms, st = ⟨{ s with zmms := z' }, Host.addrOf (k + 1)⟩ ∧
      z'.get (w := .W256) (.ymm d) = f c ∧ ∀ r, r ≠ d → z'.get (w := .W256) (.ymm r) = z.get (w := .W256) (.ymm r))
      ⟨{ s with zmms := z }, Host.addrOf k⟩ := by
  refine Eventually.step1 (Host.eventually_of_interpE (env := env) hdp ?_)
  show (op.interp _ { s with zmms := z } _).AllEnv env _
  rw [h]
  refine (match_zmms hm z).readV hwf hS _ fun x hx ↦ ?_
  rw [hc x hx]
  exact ⟨_, rfl, get_set_self z d _, fun _ hr ↦ get_set_ne z hr _⟩

end

#guard_axioms vstep_mem

end ProverAsm.Bus.X64.LayoutOf.Body
