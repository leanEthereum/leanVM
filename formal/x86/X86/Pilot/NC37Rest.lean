module

public import X86.Pilot.NC37S52
public import X86.Pilot.NC37Spec

/-!
# `induce_basis`' tables task: the rest of a query, by stages

From `what`'s block (`C40`): into the loop (`toLoop`), `novel_basis_at`'s loop and the first `tensor` (`turn52`), then
`low`'s padding and the second `tensor` (`S125P`, to `A152`), then `high`'s block, its products, the frees and the
slot (`TailP`). `rest_of`: `Rest` from the two stages left.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Code.F.New_call_ccde8afd

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- Back from the second `tensor`: `low = Vec { cL, pL, L8 }` at 216 holding `lowL`, the second tensor's
`Vec { c2, p2, nH }` at 48 holding `highT`, `what` still live. -/
structure A152 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat)
    (p2 : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 152)
  q : QS m i [(p, 8 * (mu m + 1)), (pL, cL * 8), (p2, c2 * 8)]
    ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (L8 m) ++ vecT 48 c2 p2 (nH m))
    st.data
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mu m + 1)
  rbp : reg st.data .rbp = p
  c63 : cL * 8 < 2 ^ 63
  le : L8 m ≤ cL
  lv : vals st.data.dmem pL (L8 m) = lowL m i
  c63' : c2 * 8 < 2 ^ 63
  le2 : nH m ≤ c2
  hv : vals st.data.dmem p2 (nH m) = highT m i

/-- **`low`'s padding and the second `tensor`**: from the first `tensor`'s return to the second's. -/
def S125P (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ i p cL pL st, A125 k m i p cL pL st →
    Eventually (stepX) (fun s => ∃ cL' pL' c2 p2, A152 k m i p cL' pL' c2 p2 s) st

/-- **The rest of the query**: `high`'s block, its products, the frees and the slot. -/
def TailP (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ i p cL pL c2 p2 st, A152 k m i p cL pL c2 p2 st →
    Eventually (stepX) (fun s => H28 k m (i + 1) s ∨ Ret m s) st

/-- **`Rest` from the two stages left.** -/
theorem rest_of {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    (h125 : S125P k) (htail : TailP k) : Rest k := by
  intro m hpre i st hC
  refine Eventually.bind (toLoop hp hpre st hC) fun s0 h0 => ?_
  have hl : Eventually (stepX) (fun s => ∃ cL pL, A125 k m i (reg st.data .rax) cL pL s) s0 :=
    Sym.loop (fun n s => ∃ t, n = mu m + 1 - t ∧ L52 k m i (reg st.data .rax) t s)
      (fun _ s ⟨t, hn, hL⟩ => (turn52 hp htn hpre s hL).mono fun s' h =>
        h.elim (fun h => .inr ⟨mu m + 1 - (t + 1), by have := hL.tm; omega, t + 1, rfl, h⟩) .inl) ⟨0, rfl, h0⟩
  exact Eventually.bind hl fun s1 ⟨cL, pL, h1⟩ => Eventually.bind (h125 m hpre i _ cL pL s1 h1)
    fun s2 ⟨_, _, _, _, h2⟩ => htail m hpre i _ _ _ _ _ s2 h2

end

end

end X86.Pilot.NC37Model
