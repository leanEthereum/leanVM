module

public import X86.Pilot.ConstraintsProvePoly4
public import X86.Pilot.ConstraintsProveSmpAt
import all X86.Pilot.ConstraintsProveWalksF
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the challenge, the next claim and `u` (618 to 634)

Walk `w618`: `sample(ps)`, the challenge `r` in RDX:RAX (`SmpAt`: the round's sends and the sample complete the round,
`cont_round`); `w620`: `r` kept in RBX and R12, `poly_eval(h, 4, r)` (the next claim); `w627`: the claim at 96 and
128, `field::mul(u, r)` (the next `u`). `A634`: the products' result before `chi[m] = r` and the binds.
-/

namespace X86.Pilot.ConstraintsProvePoly5

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)

open X86.Pilot.StackOpenDefs (at' psOf)

@[expose] public section

theorem w128_at {d : DataMem} {m : MachineData} {o : Nat} {x : V} (h8 : word d (fa m (o + 8)) = FieldPowers.hi x)
    (h0 : word d (fa m o) = FieldPowers.lo x) : word128 d (fa m o) = x := by
  show pair (word d (fa m o + BitVec.ofNat 64 8)) (word d (fa m o)) = x
  rw [fa_add, h8, h0, pair_lohi]

theorem list4 : ∀ (l : List V), l.length = 4 → l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]
  | [_, _, _, _], _ => rfl

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The next claim and `u`** (634), the challenge `r`: `u r` in RDX:RAX, `r` in R12:RBX, the variable in R15, `h`'s
address in R14; the next claim at 96 and 128; the rest from the next round. -/
structure A634 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 634)
  bd : Body K m st
  lt : j < nOf m
  regs : [reg st.data .rax, reg st.data .rdx, reg st.data .rbx, reg st.data .r12, reg st.data .r15] =
    [FieldPowers.lo (nextOf m j s r).u, FieldPowers.hi (nextOf m j s r).u, FieldPowers.lo r, FieldPowers.hi r,
      BitVec.ofNat 64 (mOf m j)]
  r14 : reg st.data .r14 = fa m 520
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)),
    (680, BitVec.ofNat 64 (16 * mOf m j))] ++ [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++
    eW 96 128 (nextOf m j s r).claim)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (mOf m j) (nextOf m j s r)) (psAt m st.data.dmem)

/-- The environment of a walk from the frame with `h`'s address in R14. -/
theorem env14 (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) (h14 : reg st.data .r14 = fa m 520)
    (ret : BitVec 64) : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret)
      ((init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5) st.data := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret)
      (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h14.trans ((r0_add m 520).symm.trans (eval_ptr rfl 552).symm),
      (hB.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine h0.withAlign (r := 0) (k := 5) ?_
  rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega

def lim1 : List (Nat × Nat × Nat) := [(0, 24, 32)]
def lim3 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 128, 136), (0, 160, 168)]

/-- The words `A618` fixes, `h` among them. -/
def ws618 (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
    eW 40 32 (pO m j s).2.2 ++ [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++ wsH m j s

end

end

end X86.Pilot.ConstraintsProvePoly5
