module

public import X86.Pilot.KeccakF
public import X86.Code.F.Lanes_permute_a37c7c33
public import X86.Sym.Shift
public meta import X86.Code.F.Lanes_permute_a37c7c33
public meta import X86.Sym

/-!
# `keccak256::lanes::permute::<Avx2>`: its half turns, decided

`permute(state)` (`crates/keccak256/src/lanes.rs`, AVX2 lanes): the 24 rounds on four Keccak states at RDI, lane `j`
of state `s` at byte `32 j + 8 s`, each YMM register four states' lane. Two rounds a turn of its loop, the state in
registers and 32-byte stack slots, θ parities carried from round to round. The executor keeps each vector as its four
lanes (`X86.Sym.mkVBin`), lane `j` of state `s` variable `4 j + s`: a location's lane 0 is checked by its normal form,
the other lanes as its shifts (`X86.Sym.isShift`). The layout at the loop's head (`regLanes0`, `regPar0`, `slots0`)
and between the turn's rounds (`...1`) is the invariant, each half turn one walk the kernel decides, three turns a
file (`X86.Pilot.PermuteAvx2Turns`).
-/

namespace X86.Pilot.PermuteAvx2

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_a37c7c33
open X86.Pilot.KeccakF (rcL)

@[expose] public section

/-! ## The layouts -/

/-- At the loop's head: lanes and θ parities in YMM registers, lanes in 32-byte slots (offsets in the frame). -/
def regLanes0 : List (RegMm × Nat) := [(.mm4, 6), (.mm5, 12), (.mm7, 24), (.mm8, 18), (.mm12, 0), (.mm13, 2)]
def regPar0 : List (RegMm × Nat) := [(.mm0, 2), (.mm2, 0), (.mm9, 3), (.mm10, 1), (.mm11, 4)]
def slots0 : List (Nat × Nat) := [(352, 5), (544, 15), (192, 10), (288, 1), (512, 11), (160, 16), (32, 7), (480, 17),
  (384, 8), (256, 3), (0, 13), (672, 4), (224, 9), (320, 14), (96, 19), (64, 20), (448, 21), (128, 22), (416, 23)]

/-- Between a turn's two rounds: four of the five parities. -/
def regLanes1 : List (RegMm × Nat) := [(.mm0, 7), (.mm3, 22), (.mm4, 23), (.mm6, 6), (.mm7, 12), (.mm8, 21),
  (.mm12, 16), (.mm13, 24), (.mm15, 9)]
def regPar1 : List (RegMm × Nat) := [(.mm1, 0), (.mm2, 1), (.mm10, 2), (.mm14, 4)]
def slots1 : List (Nat × Nat) := [(0, 13), (32, 10), (64, 11), (96, 14), (128, 7), (160, 5), (192, 8), (224, 9),
  (256, 6), (288, 12), (320, 20), (352, 18), (384, 22), (416, 19), (448, 23), (480, 17), (512, 15), (544, 21), (576, 0),
  (608, 1), (640, 4), (704, 3), (768, 2), (800, 16)]

/-- The `VPSHUFB` index vectors rotating each lane by one byte and by seven. -/
def m0L : Label := ".LCPI.Lanes_permute_a37c7c33.0"
def m1L : Label := ".LCPI.Lanes_permute_a37c7c33.1"

/-- Lane `j` of state `s` as variable `4 j + s`. -/
def vl (j s : Nat) : Sym := .var (4 * j + s)

/-- Four lanes, one a state. -/
def l4 (f : Nat → Sym) : VSym := .lanes4 (f 0) (f 1) (f 2) (f 3)

/-- The counter's value in turn `r`: `-192 + 16 r`. -/
def ctr (r : Nat) : Nat := (2 ^ 64 - 192 + 16 * r) % 2 ^ 64

/-- The index vector rotating each lane by `k` bytes, as literal words of region `r`. -/
def maskWrites (r k : Nat) : List Write := (List.range 4).map fun i => ⟨r, 8 * i, 8, .lit (rotMask k i)⟩

/-- A layout's slots over the lanes `L`. -/
def slotWrites (sl : List (Nat × Nat)) (L : Nat → Nat → Sym) : List Write :=
  sl.flatMap fun p => (List.range 4).map fun s => (⟨1, p.1 + 8 * s, 8, L p.2 s⟩ : Write)

/-- The registers of a layout over the lanes `L`. -/
def vregsOf (rl rp : List (RegMm × Nat)) (L : Nat → Nat → Sym) : List (RegMm × VSym) :=
  (rl.map fun p => (p.1, l4 (L p.2))) ++ (rp.map fun p => (p.1, l4 fun s => cS (L · s) p.2))

/-- The state of a layout over the lanes `L` in turn `r`: the states' address, the frame, the round constants, the
index vectors (regions 0 to 4). -/
def layoutState (rl rp : List (RegMm × Nat)) (sl : List (Nat × Nat)) (L : Nat → Nat → Sym) (r : Nat) : SState :=
  ((((vregsOf rl rp L).foldl (fun S p => S.setVReg p.1 (some p.2))
    (init [800, 848, 192, 32, 32] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 128), (.rax, .lit (ctr r))]
      [(rcL, 2), (m0L, 3), (m1L, 4)])).withAlign 0 5 |>.withAlign 3 5 |>.withAlign 4 5).withKnownList
    (maskWrites 3 1) |>.withKnownList (maskWrites 4 7)).withKnownList (slotWrites sl L)

/-- A vector holds the four lanes `f`, each by its normal form. -/
def l4OkAll (v : Option VSym) (f : Nat → Sym) : Bool :=
  match v with
  | some (.lanes4 x0 x1 x2 x3) => Gf2.norm x0 == Gf2.norm (f 0) && Gf2.norm x1 == Gf2.norm (f 1) &&
      Gf2.norm x2 == Gf2.norm (f 2) && Gf2.norm x3 == Gf2.norm (f 3)
  | _ => false

/-- A layout's locations hold the lanes `L`, each by its normal form. -/
def lanesOkAll (rl rp : List (RegMm × Nat)) (sl : List (Nat × Nat)) (L : Nat → Nat → Sym) (S : SState) : Bool :=
  (rl.all fun p => l4OkAll (S.vreg p.1) (L p.2)) && (rp.all fun p => l4OkAll (S.vreg p.1) fun s => cS (L · s) p.2) &&
  (sl.all fun p => (List.range 4).all fun s =>
    Gf2.norm (loadSym (S.mem ++ S.known) 1 (p.1 + 8 * s) 8) == Gf2.norm (L p.2 s))

/-- Four lanes, lane `s` lane 0's value over state `s`'s variables: lane 0 with the normal form of `f0`, the others
its shifts (`isShift`), as a loop over four states computes them. -/
def l4Ok (v : Option VSym) (f0 : Sym) : Bool :=
  match v with
  | some (.lanes4 x0 x1 x2 x3) => Gf2.norm x0 == Gf2.norm f0 && isShift 1 x0 x1 && isShift 2 x0 x2 && isShift 3 x0 x3
  | _ => false

/-- A slot's four words, the same way. -/
def slotOk (ws : List Write) (o : Nat) (f0 : Sym) : Bool :=
  Gf2.norm (loadSym ws 1 o 8) == Gf2.norm f0 && isShift 1 (loadSym ws 1 o 8) (loadSym ws 1 (o + 8) 8) &&
    isShift 2 (loadSym ws 1 o 8) (loadSym ws 1 (o + 16) 8) && isShift 3 (loadSym ws 1 o 8) (loadSym ws 1 (o + 24) 8)

/-- A layout's locations hold state 0's lanes `L0` and their shifts. -/
def lanesOk (rl rp : List (RegMm × Nat)) (sl : List (Nat × Nat)) (L0 : Nat → Sym) (S : SState) : Bool :=
  (rl.all fun p => l4Ok (S.vreg p.1) (L0 p.2)) && (rp.all fun p => l4Ok (S.vreg p.1) (cS L0 p.2)) &&
  (sl.all fun p => slotOk (S.mem ++ S.known) p.1 (L0 p.2))

/-- What the loop keeps: the counter at turn `r`, the states' address, RSP, the callee-saved registers, the frame. -/
def restOk (r : Nat) (S : SState) : Bool :=
  S.reg .rax == some (.lit (ctr r)) && S.reg .rdi == some (.ptr 0 0) && S.reg .rsp == some (.ptr 1 128) &&
  ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all (fun q => S.reg q == some (.reg q)) &&
  writesBelow S [(1, 840)] && S.regions == [800, 848, 192, 32, 32]

/-- The round constant of round `i`, word `i` of the table, region 2. -/
def rcS (i : Nat) : Sym := .load 2 (8 * i) 8

/-- Round `i` of state 0. -/
def round0 (i : Nat) (j : Nat) : Sym := roundS (vl · 0) (rcS i) j

def cutsP : List Nat := [73, 287, 513]

/-- **The first half of turn `r`**: round `2 r`, from the head's layout to the middle's. -/
def half1 (r : Nat) : Bool :=
  match run code jumps cutsP 73 (layoutState regLanes0 regPar0 slots0 vl r) with
  | some [lf] => lf.stop == .at 287 && lf.conds == [] &&
      lanesOk regLanes1 regPar1 slots1 (round0 (2 * r)) lf.S && restOk r lf.S
  | _ => false

/-- **The second half of turn `r`**: round `2 r + 1`, from the middle's layout to the head's, the counter up, or past
the last turn the exit. -/
def half2 (r : Nat) : Bool :=
  match run code jumps cutsP 287 (layoutState regLanes1 regPar1 slots1 vl r) with
  | some [lf] => lf.stop == (if r = 11 then .at 513 else .at 73) && lf.conds == [] &&
      lanesOk regLanes0 regPar0 slots0 (round0 (2 * r + 1)) lf.S && restOk (r + 1) lf.S
  | _ => false

end

end X86.Pilot.PermuteAvx2
