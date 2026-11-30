module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of the `embed_run`s

`embed_run` number `e`'s head (168) to the call `embed_run(block, js[e], e[e])` (`wE e`, one walk per `e`); back from
it (175) to the next one's head (`wB e`, `e < 4`), or after the last to run 0's head (186), the run loop's constants
loaded into YMM8 to YMM12 (`wF`; the constants regions 2 to 5 at their labels).
-/

namespace X86.Pilot.NC3BodyS168Walks

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

def erLbl : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7kernels9embed_run"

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

/-- Back from the last `embed_run`: the constants at their labels. -/
def SFin : SState :=
  ((init [35584, 56, 32, 16, 16, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r15, .lit 5), (.r12, .ptr 0 8928)]
    [(".LCPI.Product_block_sums_9273493d.3", 2), (".LCPI.Product_block_sums_9273493d.5", 3), (".LCPI.Product_block_sums_9273493d.6", 4), (".LCPI.Product_block_sums_9273493d.7", 5)]).withAlign 0 5).withAlign 2 5
sym_walk wF := run code jumps [186] 175 SFin

end

end X86.Pilot.NC3BodyS168Walks
