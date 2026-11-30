module

public import X86.Pilot.KeccakF
public import X86.Code.F.Lanes_permute_d8b14267
public meta import X86.Code.F.Lanes_permute_d8b14267
public meta import X86.Sym

/-!
# `keccak256::lanes::permute::<u64>`: its half turns, decided

`permute(state)` (`crates/keccak256/src/lanes.rs`, scalar lanes): the 24 rounds on the 25 lanes at RDI, two rounds a
turn of its loop. The compiler keeps the state in registers and stack slots, each turn's θ parities computed the turn
before; the layout at the loop's head (`regLanes0`, `regPar0`, `slots0`) and between the turn's two rounds (`...1`)
is the invariant. Each half turn is one walk, its round constant's address concrete with the turn's counter, so the
12 turns are 24 walks a kernel decision checks (`half1_ok`, `half2_ok`): every location's value has the normal form of
the spec's round (`X86.Model.Keccak.roundS`, `X86.Sym.Gf2`).
-/

namespace X86.Pilot.Permute

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_d8b14267
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a A lanesAt rounds rounds_succ rounds_24 lane_A)

@[expose] public section

/-! ## The layouts -/

/-- At the loop's head: lanes in registers, θ parities in registers, lanes in stack slots (offsets from `G`). -/
def regLanes0 : List (Reg64 × Nat) := [(.rbx, 22), (.rsi, 12), (.r9, 20), (.r10, 18), (.r13, 24), (.r15, 0)]
def regPar0 : List (Reg64 × Nat) := [(.rax, 1), (.rcx, 3), (.r8, 0), (.r12, 2), (.r14, 4)]
def slots0 : List (Nat × Nat) := [(0, 16), (8, 9), (16, 6), (24, 10), (32, 7), (40, 17), (48, 19), (56, 3), (64, 11),
  (72, 5), (80, 23), (88, 21), (96, 15), (104, 13), (112, 14), (120, 4), (128, 1), (136, 8), (144, 2)]

/-- Between a turn's two rounds. -/
def regLanes1 : List (Reg64 × Nat) := [(.rbx, 23), (.rsi, 22), (.rdi, 21), (.rbp, 12), (.r11, 18), (.r12, 24),
  (.r13, 20), (.r15, 0)]
def regPar1 : List (Reg64 × Nat) := [(.rax, 0), (.r10, 1), (.r14, 2), (.rdx, 3), (.rcx, 4)]
def slots1 : List (Nat × Nat) := [(0, 5), (8, 9), (16, 3), (24, 13), (32, 10), (40, 15), (48, 11), (56, 6), (64, 19),
  (72, 16), (80, 17), (88, 23), (96, 21), (160, 1), (168, 8), (176, 2), (184, 4), (216, 0), (224, 7), (232, 14)]

/-- The saved registers' slots. -/
def saveSlots : List (Reg64 × Nat) := [(.rbx, 240), (.r12, 248), (.r13, 256), (.r14, 264), (.r15, 272), (.rbp, 280)]

/-- The lanes as variables `0` to `24`, the state's address variable `25`. -/
def vl (j : Nat) : Sym := .var j

/-- The counter's value in turn `r`: `-192 + 16 r`. -/
def ctr (r : Nat) : Nat := (2 ^ 64 - 192 + 16 * r) % 2 ^ 64

/-- The state of a layout over the lanes `a`: registers and the slots of region 1, the counter, the state's address. -/
def layoutState (rl : List (Reg64 × Nat)) (rp : List (Reg64 × Nat)) (sl : List (Nat × Nat)) (a : Nat → Sym)
    (r : Nat) : SState :=
  (init [200, 296, 192] ((rp.map fun p => (p.1, cS a p.2)) ++ (rl.map fun p => (p.1, a p.2)) ++ [(.rsp, .ptr 1 128)])
    [(rcL, 2)]).withKnownList ((sl.map fun p => (⟨1, p.1, 8, a p.2⟩ : Write)) ++
      [⟨1, 152, 8, .lit (ctr r)⟩, ⟨1, 192, 8, .var 25⟩])

/-- A walk's leaf has the layout over the lanes `a`, the counter `r`. -/
def layoutOk (rl : List (Reg64 × Nat)) (rp : List (Reg64 × Nat)) (sl : List (Nat × Nat)) (a : Nat → Sym) (r : Nat)
    (S : SState) : Bool :=
  (rl.all fun p => (S.reg p.1).any fun v => Gf2.norm v == Gf2.norm (a p.2)) &&
  (rp.all fun p => (S.reg p.1).any fun v => Gf2.norm v == Gf2.norm (cS a p.2)) &&
  (sl.all fun p => Gf2.norm (loadSym (S.mem ++ S.known) 1 p.1 8) == Gf2.norm (a p.2)) &&
  loadSym (S.mem ++ S.known) 1 152 8 == .lit (ctr r) && loadSym (S.mem ++ S.known) 1 192 8 == .var 25 &&
  S.reg .rsp == some (.ptr 1 128) && writesBelow S [(1, 240)] && S.regions == [200, 296, 192]

/-- The round constant of round `i`, word `i` of the table, region 2. -/
def rcS (i : Nat) : Sym := .load 2 (8 * i) 8

def cutsP : List Nat := [76, 262, 438]

/-- **The first half of turn `r`**: round `2 r`, from the head's layout to the middle's. -/
def half1 (r : Nat) : Bool :=
  match run code jumps cutsP 76 (layoutState regLanes0 regPar0 slots0 vl r) with
  | some [lf] => lf.stop == .at 262 && lf.conds == [] &&
      layoutOk regLanes1 regPar1 slots1 (roundS vl (rcS (2 * r))) r lf.S
  | _ => false

/-- **The second half of turn `r`**: round `2 r + 1`, from the middle's layout to the head's, the counter up, or past
the last turn the exit. -/
def half2 (r : Nat) : Bool :=
  match run code jumps cutsP 262 (layoutState regLanes1 regPar1 slots1 vl r) with
  | some [lf] => lf.stop == (if r = 11 then .at 438 else .at 76) && lf.conds == [] &&
      layoutOk regLanes0 regPar0 slots0 (roundS vl (rcS (2 * r + 1))) (r + 1) lf.S
  | _ => false

theorem half1_ok : ∀ r < 12, half1 r = true := by decide +kernel
theorem half2_ok : ∀ r < 12, half2 r = true := by decide +kernel

end

end X86.Pilot.Permute
