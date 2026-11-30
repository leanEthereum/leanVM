module

public import X86.Auto.Cmd
public import X86.Code.F.New_call_40
public meta import X86.Code.F.New_call_40
public meta import X86.Sym
public meta import X86.Auto.Cmd

/-!
# `g_powers`' pool task (`New_call_40`): cuts, walks, decided edges

Generated material: the location maps (`auto_cut`, from the named values and the binary), the walks and every
edge's decision. The proof (`X86.Auto.GPow`) names none of its registers, offsets or leaves. Named values: `i` (18),
the slots' base (19), slot `i`'s address (20), `g_pow`'s result (21); the caller's registers are the fixed ghosts.
-/

namespace X86.Auto.GPow

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_40

@[expose] public section

/-- The function's frame: 152 bytes below the return address (`g_pow`'s included). -/
abbrev fsz : Nat := 152

/-- The slots: `8 (e - s)` bytes from `base + 8 s`, over the named values. -/
def slotsT : Sym × Sym :=
  (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 4) (.lit 8)),
    .bin .mul .W64 (.bin .sub .W64 (.var 3) (.var 4)) (.lit 8))

/-- Slot `i`'s address, `base + 8 i`. -/
def slotX : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 18) (.lit 8))

/-- At the loop's head (the first back edge's target), from the entry: `i` is `s` (RSI), the base the closure's word. -/
def namedH : List (Nat × Sym) := [(18, .var 4), (19, .load 1 0 8)]
def namedK : List (Nat × Sym) := [(18, .var 18), (19, .var 19)]

def cE : Cut2H := { toCut2 := Cut2.entry fsz [(5, 8)] [] [] }
def hd : Nat := ((jumps.filter fun p => p.2 ≤ p.1).map (·.2)).headD 0

def isCall : Stop → Bool
  | .call _ _ => true
  | _ => false

def leafE : SState := (leafAt (run code jumps [hd] 0 cE.toCut2.S) (· == .at hd)).getD cE.toCut2.S
def cH1r : Cut2H := inferAt hd fsz namedH leafE (heap := [slotsT])
auto_cut cH1 := { cH1r with ret := retOf code jumps [hd] cH1r }
def leafH : SState := (leafAt (run code jumps [hd] hd cH1.toCut2.S) isCall).getD cE.toCut2.S
auto_cut cC := inferCall cH1.ret fsz namedK leafH [(.rax, 21)] [slotsT]

/-- Slot `i` carved: region 1, its aliases the executor's address forms of `base + 8 i`. -/
def cSal : List (Sym × Nat × Int) := (aliasCands cC.toCut2.S slotX).map fun t => (t, 1, 0)
auto_cut cS := { cC with rs := cC.rs ++ [(20, 8)], hregs := [(1, 0)], aliases := cSal }
def σS : List (Nat × Sym) := [(20, (cS.aliases.headD (slotX, 1, 0)).1)]

def leafS : SState := (leafAt (run code jumps [hd] cC.i cS.toCut2.S) (· == .at hd)).getD cE.toCut2.S
auto_cut cH := prune [] cS cH1 leafS
def cH0 : Cut2H := { cH with heap := [] }


end

end X86.Auto.GPow
