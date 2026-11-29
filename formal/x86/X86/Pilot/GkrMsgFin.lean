module

public import X86.Pilot.GkrMsgModel

/-!
# `gkr::add_message`: the binary's sums are the Rust's

The frame values as the binary computes them (`GkrMsgVal`, its own association and order of the sums, `at_one` as
`t * (g6 g7)`: the left sum `left0 + left1 + left2` is `(a0 + d0) g5` in characteristic two, the right one `g6 g7`)
against `message`, element by element (`fin_eq`).
-/

namespace X86.Pilot.GkrMsgFin

open X86.Sym X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

variable (m : MachineData)

theorem ev_g {j e h : Nat} (hh : h < 2) : (Val.g j).v8 m e h = gOf m j e h := by
  unfold Val.v8 gOf
  simp only [Val.ev]
  rw [show 16 * (8 * (2 * (e / 2) + (2 * (e % 2) + h) / 2) + j) + 8 * ((2 * (e % 2) + h) % 2) =
    16 * (8 * e + j) + 8 * h by omega]

theorem ev_eq {e h : Nat} : Val.eq.v8 m e h = eqOf m e h := by
  unfold Val.v8 eqOf
  simp only [Val.ev]
  rw [show 32 * (e / 2) + 8 * (2 * (e % 2) + h) = 16 * e + 8 * h by omega]

theorem ev_acc {i e c q : Nat} : (Val.acc i).a8 m e c q = accOf m i e c q := by
  unfold Val.a8 accOf accOff
  simp only [Val.ev]
  rw [show 256 * i + 32 * (2 * (e / 2) + c) + 8 * (2 * (e % 2) + q) =
    256 * i + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) by omega]

theorem ev_mul {a b : Val} {e h : Nat} (hh : h < 2) : (Val.mul a b).v8 m e h = mul8 (a.v8 m) (b.v8 m) e h := by
  unfold Val.v8 mul8
  simp only [Val.ev]
  rw [show (2 * (e % 2) + h) / 2 = e % 2 by omega, show (2 * (e % 2) + h) % 2 = h by omega]
  simp only [Nat.add_zero]

theorem ev_mulU {a b : Val} {e c q : Nat} (hc : c < 2) (hq : q < 2) :
    (Val.mulU a b).a8 m e c q = mulU8 (a.v8 m) (b.v8 m) e c q := by
  unfold Val.a8 Val.v8 mulU8
  simp only [Val.ev]
  rw [show (2 * (e / 2) + c) % 2 = c by omega, show (2 * (e / 2) + c) / 2 = e / 2 by omega,
    show (2 * (e % 2) + q) / 2 = e % 2 by omega, show (2 * (e % 2) + q) % 2 = q by omega]
  simp only [Nat.add_zero]

theorem ev_add8 {a b : Val} {e h : Nat} : (Val.add a b).v8 m e h = a.v8 m e h ^^^ b.v8 m e h := rfl
theorem ev_addA {a b : Val} {e c q : Nat} : (Val.add a b).a8 m e c q = a.a8 m e c q ^^^ b.a8 m e c q := rfl

theorem mul8_congr {a b a' b' : V8} {e c : Nat} (ha : ∀ h < 2, a e h = a' e h) (hb : ∀ h < 2, b e h = b' e h) :
    mul8 a b e c = mul8 a' b' e c := by
  unfold mul8
  rw [ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]

theorem mulU8_congr {a b a' b' : V8} {e c q : Nat} (ha : ∀ h < 2, a e h = a' e h)
    (hb : ∀ h < 2, b e h = b' e h) : mulU8 a b e c q = mulU8 a' b' e c q := by
  unfold mulU8
  rw [ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]

theorem x_cancel (x y z : BitVec 64) : x ^^^ ((y ^^^ x) ^^^ z) ^^^ z = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem x_cancel2 (x y z : BitVec 64) : (x ^^^ y) ^^^ z ^^^ z = y ^^^ x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-! ## The Rust's vectors, by name -/

section
variable (eq : V8) (g : Nat → V8)

def ra0 : V8 := mul8 eq (g 0)
def rd0 : V8 := mul8 eq (add8 (g 0) (g 4))
def rl0 : V8 := mul8 (ra0 eq g) (g 1)
def rl2 : V8 := mul8 (rd0 eq g) (add8 (g 1) (g 5))
def rl1 : V8 := add8 (add8 (mul8 (add8 (ra0 eq g) (rd0 eq g)) (g 5)) (rl0 eq g)) (rl2 eq g)
def rr0 : V8 := mul8 (g 2) (g 3)
def rr2 : V8 := mul8 (add8 (g 2) (g 6)) (add8 (g 3) (g 7))
def rr1 : V8 := add8 (add8 (mul8 (g 6) (g 7)) (rr0 g)) (rr2 g)

theorem message_eq (i : Nat) : message eq g i =
    match i with
    | 0 => addA (mulU8 (rl0 eq g) (rr0 g)) (mulU8 (add8 (add8 (rl0 eq g) (rl1 eq g)) (rl2 eq g))
        (add8 (add8 (rr0 g) (rr1 g)) (rr2 g)))
    | 1 => addA (addA (addA (mulU8 (add8 (rl0 eq g) (rl2 eq g)) (add8 (rr0 g) (rr2 g))) (mulU8 (rl0 eq g) (rr0 g)))
        (mulU8 (rl2 eq g) (rr2 g))) (mulU8 (rl1 eq g) (rr1 g))
    | 2 => addA (addA (mulU8 (add8 (rl1 eq g) (rl2 eq g)) (add8 (rr1 g) (rr2 g))) (mulU8 (rl1 eq g) (rr1 g)))
        (mulU8 (rl2 eq g) (rr2 g))
    | _ => mulU8 (rl2 eq g) (rr2 g) := by
  rcases i with _ | _ | _ | i <;> rfl

end

/-! ## The binary's vectors, element by element -/

section
variable {e : Nat}

local notation "EQ" => eqOf m
local notation "GG" => gOf m

theorem hA0 : ∀ h < 2, A0.v8 m e h = ra0 EQ GG e h := fun h hh => by
  rw [A0, ev_mul m hh]
  exact mul8_congr (fun h hh => ev_eq m) (fun h hh => ev_g m hh)

theorem hX04 : ∀ h < 2, X04.v8 m e h = add8 (GG 0) (GG 4) e h := fun h hh => by
  rw [X04, ev_add8, ev_g m hh, ev_g m hh]; rfl

theorem hD0 : ∀ h < 2, D0.v8 m e h = rd0 EQ GG e h := fun h hh => by
  rw [D0, ev_mul m hh]
  exact mul8_congr (fun h hh => ev_eq m) (hX04 m)

theorem hL0 : ∀ h < 2, L0.v8 m e h = rl0 EQ GG e h := fun h hh => by
  rw [L0, ev_mul m hh]
  exact mul8_congr (hA0 m) (fun h hh => ev_g m hh)

theorem hX15 : ∀ h < 2, X15.v8 m e h = add8 (GG 1) (GG 5) e h := fun h hh => by
  rw [X15, ev_add8, ev_g m hh, ev_g m hh]; rfl

theorem hL2 : ∀ h < 2, L2.v8 m e h = rl2 EQ GG e h := fun h hh => by
  rw [L2, ev_mul m hh]
  exact mul8_congr (hD0 m) (hX15 m)

/-- `t = (a0 + d0) g5`. -/
theorem hT : ∀ h < 2, T.v8 m e h = mul8 (add8 (ra0 EQ GG) (rd0 EQ GG)) (GG 5) e h := fun h hh => by
  rw [GkrMsgVal.T, ev_mul m hh]
  refine mul8_congr (fun h hh => ?_) (fun h hh => ev_g m hh)
  rw [AD, ev_add8, hD0 m h hh, hA0 m h hh, BitVec.xor_comm]
  rfl

/-- The left sum `left0 + left1 + left2` is `t`. -/
theorem hTsum : ∀ h < 2, T.v8 m e h = add8 (add8 (rl0 EQ GG) (rl1 EQ GG)) (rl2 EQ GG) e h := fun h hh => by
  rw [hT m h hh]
  simp only [add8, rl1]
  rw [x_cancel]

theorem hLL : ∀ h < 2, LL.v8 m e h = add8 (rl0 EQ GG) (rl2 EQ GG) e h := fun h hh => by
  rw [LL, ev_add8, hL2 m h hh, hL0 m h hh, BitVec.xor_comm]; rfl

theorem hL1 : ∀ h < 2, L1.v8 m e h = rl1 EQ GG e h := fun h hh => by
  rw [GkrMsgVal.L1, ev_add8, hLL m h hh, hT m h hh]
  simp only [add8, rl1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rl0 EQ GG e h).getLsbD i <;> cases (rl2 EQ GG e h).getLsbD i <;>
    cases (mul8 (add8 (ra0 EQ GG) (rd0 EQ GG)) (GG 5) e h).getLsbD i <;> rfl

theorem hR0 : ∀ h < 2, R0.v8 m e h = rr0 GG e h := fun h hh => by
  rw [R0, ev_mul m hh]
  exact mul8_congr (fun h hh => ev_g m hh) (fun h hh => ev_g m hh)

theorem hR2 : ∀ h < 2, R2.v8 m e h = rr2 GG e h := fun h hh => by
  rw [R2, ev_mul m hh]
  refine mul8_congr (fun h hh => ?_) (fun h hh => ?_)
  · rw [X26, ev_add8, ev_g m hh, ev_g m hh]; rfl
  · rw [X37, ev_add8, ev_g m hh, ev_g m hh]; rfl

theorem hU : ∀ h < 2, U.v8 m e h = mul8 (GG 6) (GG 7) e h := fun h hh => by
  rw [U, ev_mul m hh]
  exact mul8_congr (fun h hh => ev_g m hh) (fun h hh => ev_g m hh)

theorem hUR : ∀ h < 2, UR.v8 m e h = mul8 (GG 6) (GG 7) e h ^^^ rr0 GG e h := fun h hh => by
  rw [UR, ev_add8, hU m h hh, hR0 m h hh]

/-- The right sum `right0 + right1 + right2` is `g6 g7`. -/
theorem hUsum : ∀ h < 2, U.v8 m e h = add8 (add8 (rr0 GG) (rr1 GG)) (rr2 GG) e h := fun h hh => by
  rw [hU m h hh]
  simp only [add8, rr1]
  rw [x_cancel]

theorem hR1 : ∀ h < 2, R1.v8 m e h = rr1 GG e h := fun h hh => by
  rw [GkrMsgVal.R1, ev_add8, hUR m h hh, hR2 m h hh, BitVec.xor_comm]
  rfl

theorem hRR : ∀ h < 2, RR.v8 m e h = add8 (rr0 GG) (rr2 GG) e h := fun h hh => by
  rw [RR, ev_add8, hR2 m h hh, hR0 m h hh, BitVec.xor_comm]; rfl

theorem hL12 : ∀ h < 2, L12.v8 m e h = add8 (rl1 EQ GG) (rl2 EQ GG) e h := fun h hh => by
  rw [L12, ev_add8, hL1 m h hh, hL2 m h hh]; rfl

/-- `right1 + right2 = u + r0`. -/
theorem hURs : ∀ h < 2, UR.v8 m e h = add8 (rr1 GG) (rr2 GG) e h := fun h hh => by
  rw [hUR m h hh]
  simp only [add8, rr1]
  rw [x_cancel2, BitVec.xor_comm]

end

/-! ## The accumulators -/

/-- **The binary's sums are the Rust's**: `acc[i]` at the exit, element `e`, coefficient `c`, half `q`. -/
theorem fin_eq {i e c q : Nat} (hi : i < 4) (hc : c < 2) (hq : q < 2) :
    (fin i).ev m (2 * (e / 2) + c) (2 * (e % 2) + q) = accOf m i e c q ^^^ message (eqOf m) (gOf m) i e c q := by
  show (fin i).a8 m e c q = _
  have cC0 : C0.a8 m e c q = mulU8 (rl0 (eqOf m) (gOf m)) (rr0 (gOf m)) e c q := by
    rw [C0, ev_mulU m hc hq]; exact mulU8_congr (hL0 m) (hR0 m)
  have cC4 : C4.a8 m e c q = mulU8 (rl2 (eqOf m) (gOf m)) (rr2 (gOf m)) e c q := by
    rw [C4, ev_mulU m hc hq]; exact mulU8_congr (hL2 m) (hR2 m)
  have cMID : MID.a8 m e c q = mulU8 (rl1 (eqOf m) (gOf m)) (rr1 (gOf m)) e c q := by
    rw [MID, ev_mulU m hc hq]; exact mulU8_congr (hL1 m) (hR1 m)
  have cAT : AT.a8 m e c q = mulU8 (add8 (add8 (rl0 (eqOf m) (gOf m)) (rl1 (eqOf m) (gOf m))) (rl2 (eqOf m) (gOf m)))
      (add8 (add8 (rr0 (gOf m)) (rr1 (gOf m))) (rr2 (gOf m))) e c q := by
    rw [AT, ev_mulU m hc hq]; exact mulU8_congr (hTsum m) (hUsum m)
  have cCE : CE.a8 m e c q = mulU8 (add8 (rl0 (eqOf m) (gOf m)) (rl2 (eqOf m) (gOf m)))
      (add8 (rr0 (gOf m)) (rr2 (gOf m))) e c q := by
    rw [CE, ev_mulU m hc hq]; exact mulU8_congr (hLL m) (hRR m)
  have cCH : CH.a8 m e c q = mulU8 (add8 (rl1 (eqOf m) (gOf m)) (rl2 (eqOf m) (gOf m)))
      (add8 (rr1 (gOf m)) (rr2 (gOf m))) e c q := by
    rw [CH, ev_mulU m hc hq]; exact mulU8_congr (hL12 m) (hURs m)
  rw [message_eq]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp only [fin, ev_addA, ev_acc m, cAT, cC0, addA]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_xor]
    cases (accOf m 0 e c q).getLsbD j <;> cases (mulU8 (rl0 (eqOf m) (gOf m)) (rr0 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (add8 (add8 (rl0 (eqOf m) (gOf m)) (rl1 (eqOf m) (gOf m))) (rl2 (eqOf m) (gOf m)))
        (add8 (add8 (rr0 (gOf m)) (rr1 (gOf m))) (rr2 (gOf m))) e c q).getLsbD j <;> rfl
  · simp only [fin, ev_addA, ev_acc m, cC4, cMID, cCE, cC0, addA]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_xor]
    cases (accOf m 1 e c q).getLsbD j <;> cases (mulU8 (rl0 (eqOf m) (gOf m)) (rr0 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (rl2 (eqOf m) (gOf m)) (rr2 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (rl1 (eqOf m) (gOf m)) (rr1 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (add8 (rl0 (eqOf m) (gOf m)) (rl2 (eqOf m) (gOf m))) (add8 (rr0 (gOf m)) (rr2 (gOf m))) e c
        q).getLsbD j <;> rfl
  · simp only [fin, ev_addA, ev_acc m, cC4, cMID, cCH, addA]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_xor]
    cases (accOf m 2 e c q).getLsbD j <;> cases (mulU8 (rl2 (eqOf m) (gOf m)) (rr2 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (rl1 (eqOf m) (gOf m)) (rr1 (gOf m)) e c q).getLsbD j <;>
      cases (mulU8 (add8 (rl1 (eqOf m) (gOf m)) (rl2 (eqOf m) (gOf m))) (add8 (rr1 (gOf m)) (rr2 (gOf m))) e c
        q).getLsbD j <;> rfl
  · simp only [fin, ev_addA, ev_acc m, cC4]
    exact BitVec.xor_comm _ _

end

end X86.Pilot.GkrMsgFin
