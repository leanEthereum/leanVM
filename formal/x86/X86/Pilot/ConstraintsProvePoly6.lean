module

public import X86.Pilot.ConstraintsProvePoly5
public import X86.Pilot.ConstraintsProveChiKit
import all X86.Pilot.ConstraintsProveWalksV
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: `u` stored, `chi[m] = r`, the binds' head (634 to 656)

Walk `w634v`: `u` at 40 and 32, the bounds check `m < chi.len` (its panic refuted); `w638`: `chi[m] = r` (region 1,
inside `chi`'s block, `inRounds_chiw`); `w642`: with airs (the no-airs leaf refuted), `r`'s low limb at 16, `1 + zeta_m
+ r` at 64 and 24, `r`'s splat at 736, the tables' cursor and count: `C656` at table 0.
-/

namespace X86.Pilot.ConstraintsProvePoly6

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksV
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProvePoly5 (A634 env14)
open X86.Pilot.ConstraintsProvePoly1 (len_of')
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.ConstraintsProveMax (eqN)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The words from 638: the round's fixed ones, the variable and `16 m`, `1 + zeta_m`'s low limb and `zeta_m`'s high
one, the next claim and `u`. -/
def ws638 (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
    [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++ eW 96 128 (nextOf m j s r).claim ++
    eW 40 32 (nextOf m j s r).u

theorem hi_one : FieldPowers.hi oneE = 0#64 := by decide

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **At 638 or 642**, `chi` as `chi`: `r` in RBX (low) and R12, the variable in R15; `ws638`. -/
structure B6 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (i : Nat) (chi : List V)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  bd : Body K m st
  lt : j < nOf m
  rbx : reg st.data .rbx = FieldPowers.lo r
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (ws638 m tp j s r)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (mOf m j) (nextOf m j s r)) (psAt m st.data.dmem)

def lim634 : List (Nat × Nat × Nat) := [(0, 64, 80)]
def lim642 : List (Nat × Nat × Nat) := [(0, 48, 64), (0, 96, 104), (0, 768, 800)]

end

end

end X86.Pilot.ConstraintsProvePoly6
