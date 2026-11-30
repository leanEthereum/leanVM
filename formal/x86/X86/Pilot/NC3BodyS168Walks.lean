module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of the `embed_run`s

`embed_run` number `e`'s head (168) to the call `embed_run(block, js[e], e[e])` (`wE e`, one walk per `e`); back from
it (175) to the next one's head (`wB e`, `e < 4`), or after the last to run 0's head (186), the run loop's constants
loaded into YMM8 to YMM12 (`wF`; the constants regions 2 to 5 at their labels).
-/

namespace X86.Pilot.NC3BodyS168Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

def erLbl : Label := "_RNvNtCs11sAhps5gAM_17stable_keccak_gkr7kernels9embed_run"

/-- `embed_run` number `e`'s head: R15 and R12 known. -/
def SEr (e : Nat) : SState := fr [] [(.r15, .lit e), (.r12, .ptr 0 (736 + 2048 * e))]
def wE (e : Nat) : Option (List Leaf) := run code jumps [] 168 (SEr e)

/-- At `embed_run(block, js[e], e[e])`. -/
def eLeaf (e : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call erLbl 175 && lf.S.regions == [35584, 56] && callOk lf.S &&
    lf.S.reg .rdi == some (.load 0 224 8) && lf.S.reg .rsi == some (.load 0 (256 + 8 * e) 8) &&
    lf.S.reg .rdx == some (.ptr 0 (736 + 2048 * e)) && lf.S.reg .r12 == some (.ptr 0 (736 + 2048 * e)) &&
    lf.S.reg .r15 == some (.lit (e + 1)) && kp lf.S [.rbx, .r13, .r14] && writesWithin lf.S [(0, 24, 32)]

def eOk (e : Nat) : Bool :=
  match wE e with
  | some [lf] => eLeaf e lf
  | _ => false

theorem eOk_all : ∀ e < 5, eOk e = true := by decide +kernel

theorem wE_some {e : Nat} (he : e < 5) : ∃ lf, wE e = some [lf] ∧ eLeaf e lf = true := by
  have h := eOk_all e he
  unfold eOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

/-- Back from `embed_run` number `e < 4`. -/
def SBk (e : Nat) : SState := fr [] [(.r15, .lit (e + 1)), (.r12, .ptr 0 (736 + 2048 * e))]
def wB (e : Nat) : Option (List Leaf) := run code jumps [168] 175 (SBk e)

def bLeaf (e : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 168 && lf.S.regions == [35584, 56] && frOk lf.S && lf.S.reg .r15 == some (.lit (e + 1)) &&
    lf.S.reg .r12 == some (.ptr 0 (736 + 2048 * (e + 1))) && kp lf.S [.rbx, .r13, .r14] && writesWithin lf.S []

def bOk (e : Nat) : Bool :=
  match wB e with
  | some [lf] => bLeaf e lf
  | _ => false

theorem bOk_all : ∀ e < 4, bOk e = true := by decide +kernel

theorem wB_some {e : Nat} (he : e < 4) : ∃ lf, wB e = some [lf] ∧ bLeaf e lf = true := by
  have h := bOk_all e he
  unfold bOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

/-- Back from the last `embed_run`: the constants at their labels. -/
def SFin : SState :=
  ((init [35584, 56, 32, 16, 16, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r15, .lit 5), (.r12, .ptr 0 8928)]
    [(".LCPI114_3", 2), (".LCPI114_5", 3), (".LCPI114_6", 4), (".LCPI114_7", 5)]).withAlign 0 5).withAlign 2 5
sym_walk wF := run code jumps [186] 175 SFin

theorem wF_ok : (frOk wF.S0 && wF.S0.reg .rdx == some (.lit 0) && kp wF.S0 [.rbx, .r13, .r14] &&
    wF.S0.vreg .mm8 == some (.lanes4 (.load 0 448 8) (.load 0 456 8) (.load 0 464 8) (.load 0 472 8)) &&
    wF.S0.vreg .mm9 == some (.un .broadcast128 .W256 (.lanes4 (.load 3 0 8) (.load 3 8 8) (.lit 0) (.lit 0))) &&
    wF.S0.vreg .mm10 == some (.un .broadcast128 .W256 (.lanes4 (.load 4 0 8) (.load 4 8 8) (.lit 0) (.lit 0))) &&
    wF.S0.vreg .mm11 == some (.lanes4 (.load 2 0 8) (.load 2 8 8) (.load 2 16 8) (.load 2 24 8)) &&
    wF.S0.vreg .mm12 == some (.lanes4 (.load 5 0 8) (.load 5 0 8) (.load 5 0 8) (.load 5 0 8)) &&
    loadSym wF.S0.mem 0 104 8 == .bin .sub .W64 (.load 0 104 8) (.lit 1) && writesWithin wF.S0 [(0, 104, 112)] &&
    wF.S0.regions == [35584, 56, 32, 16, 16, 8]) = true := by decide +kernel

end

end X86.Pilot.NC3BodyS168Walks
