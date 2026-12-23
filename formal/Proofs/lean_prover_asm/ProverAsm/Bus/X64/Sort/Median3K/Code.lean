module

public import ProverAsm.Bus.X64.Sort.Median3K.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2

/-!
# A `median3_rec` monomorph's code, by its walks

`Code s`: a monomorph of shape `s`, its own label, the offsets `o4`, `o7` of the second and third runs as it computes
them, and its walks from the shared cuts (`Median3K.Cuts`) with their checks, which each monomorph's module decides
on its walks. The median's block may end in several returns: each returns `a`, `b` or `c` (`pick`), however the code
compares them.
-/

namespace ProverAsm.Bus.X64.Sort.Median3K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry's branch: `n < 8`. -/
def lt8 : SBool := .cmp .ult .W64 (.var 2) (.lit 8)

/-- A value that is `a`, `b` or `c` (regions 1 to 3), whichever comparisons pick it. -/
def pick : Sym → Bool
  | .ptr r o => decide (o = 0) && (r == 1 || r == 2 || r == 3)
  | .ite _ a b => pick a && pick b
  | _ => false

/-- A register that holds `a`, `b` or `c`. -/
def pickR : Option Sym → Bool
  | some x => pick x
  | none => false

/-- A return from the median's block: to the return address, writing the frame only, RAX `a`, `b` or `c`. -/
def retOk (s : Shape) (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.var 16)) && exitOk 64 (md s).toCut lf.S (.var 16) frW && writesWithin lf.S frW &&
    pickR (lf.S.reg .rax)

/-- **A monomorph of `median3_rec`** of shape `s`: its code, jump table and label, the offsets of the second and
third runs (`4 sz (n / 8)`, `7 sz (n / 8)` bytes), and its walks with their checks. -/
structure Code (s : Shape) where
  code : List Directive
  jt : List (Nat × Nat)
  l : Label
  o4 : Sym
  o7 : Sym
  sz_pos : 0 < s.sz
  ho4 : ∀ [Kraken.Labels] (E : Env), o4.eval E = BitVec.ofNat 64 (s.sz * (4 * ((E.vars 2).toNat / 8)))
  ho7 : ∀ [Kraken.Labels] (E : Env), o7.eval E = BitVec.ofNat 64 (s.sz * (7 * ((E.vars 2).toNat / 8)))
  /-- The entry: below `8` to `md`, else the first call. -/
  wE : ∃ S0 S1, run code jt (cuts s) 0 (entry s).S =
      some [⟨[(lt8, true)], S0, .at s.im⟩, ⟨[(lt8, false)], S1, .call l s.i1⟩] ∧
    edgeOkF 18 (σM (.var 5) (.var 4) (.var 3)) (entry s) (md s) 1 S0 frW = true ∧ writesWithin S0 frW = true ∧
    ((entry s).dirty ++ frW).all (covered (σM (.var 5) (.var 4) (.var 3)) [] (entry s) (md s)) = true ∧
    callOk2 (σK1 o4 o7) [(.rax, 25)] [] (entry s) (k1 s) 1 S1 frW [] [] = true ∧ writesWithin S1 frW = true ∧
    ((entry s).dirty ++ frW ++ []).all (covered (σK1 o4 o7) (exOf [(.rax, 25)] []) (entry s) (k1 s)) =
      true ∧
    S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var 5) ∧ S1.reg .rsi = some (.bin .add .W64 (.var 5) o4) ∧
    S1.reg .rdx = some (.bin .add .W64 (.var 5) o7) ∧ S1.reg .rcx = some q8
  /-- `k1`: the second call, on the runs at `b`. -/
  wK1 : ∃ S0, run code jt (cuts s) s.i1 (k1 s).S = some [⟨[], S0, .call l s.i2⟩] ∧
    callOk2 σK2 [(.rax, 29)] [] (k1 s) (k2 s) 1 S0 frW [] [] = true ∧ writesWithin S0 frW = true ∧
    ((k1 s).dirty ++ frW ++ []).all (covered σK2 (exOf [(.rax, 29)] []) (k1 s) (k2 s)) = true ∧
    S0.reg .rsp = some (.ptr 0 0) ∧ S0.reg .rdi = some (.var 4) ∧
    S0.reg .rsi = some (.bin .add .W64 (.var 4) (.var 27)) ∧ S0.reg .rdx = some (.bin .add .W64 (.var 4) (.var 28)) ∧
    S0.reg .rcx = some (.var 26)
  /-- `k2`: the third call, on the runs at `c`. -/
  wK2 : ∃ S0, run code jt (cuts s) s.i2 (k2 s).S = some [⟨[], S0, .call l s.i3⟩] ∧
    callOk2 σK3 [(.rax, 30)] [] (k2 s) (k3 s) 1 S0 frW [] [] = true ∧ writesWithin S0 frW = true ∧
    ((k2 s).dirty ++ frW ++ []).all (covered σK3 (exOf [(.rax, 30)] []) (k2 s) (k3 s)) = true ∧
    S0.reg .rsp = some (.ptr 0 0) ∧ S0.reg .rdi = some (.var 3) ∧
    S0.reg .rsi = some (.bin .add .W64 (.var 3) (.var 27)) ∧ S0.reg .rdx = some (.bin .add .W64 (.var 3) (.var 28)) ∧
    S0.reg .rcx = some (.var 26)
  /-- `k3`: the three results are `md`'s `a`, `b`, `c`. -/
  wK3 : ∃ S0, run code jt (cuts s) s.i3 (k3 s).S = some [⟨[], S0, .at s.im⟩] ∧
    edgeOkF 18 (σM (.var 25) (.var 29) (.var 30)) (k3 s) (md s) 1 S0 frW = true ∧ writesWithin S0 frW = true ∧
    ((k3 s).dirty ++ frW).all (covered (σM (.var 25) (.var 29) (.var 30)) [] (k3 s) (md s)) = true
  /-- The median's block: returns of `a`, `b` or `c`. -/
  wMd : ∃ lv, run code jt (cuts s) s.im (md s).S = some lv ∧ lv.all (retOk s) = true

end

end ProverAsm.Bus.X64.Sort.Median3K
