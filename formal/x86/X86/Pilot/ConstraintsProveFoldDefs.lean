module

public import X86.Pilot.ConstraintsProveBind1

/-!
# `constraints::prove`: a joined table's fold, its interface

`FoldOk` (656 to 735 for a joined table) splits after `fold_state`'s `dispatch` returns (702, `F702`): table `t`'s
state holds its rows folded in the low half (`halfSt`, the upper half as it was), its length word still the old one.
`FoldHeadOk` (`w656`, the division, `w687`, the `dispatch`) and `FoldTailOk` (`w702`: the length halved, at `m = 3`
`unpack`, `free` and the header's copy, then the weight's `field::mul`) compose to `FoldOk` (`foldOk_of`);
`FoldTail3Ok` is `FoldTailOk` at `m = 3` (`ConstraintsProveFoldTail1.foldTailOk_of` adds the other variables).
-/

namespace X86.Pilot.ConstraintsProveFoldDefs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- A column after `fold_state`'s tasks: its rows folded in the low half, the upper half as it was. -/
def halfCol (r : V) (col : List V) : List V := foldCol r col ++ col.drop (col.length / 2)

/-- A state after `fold_state`'s tasks. -/
def halfSt (r : V) (st : State) : State := st.map (halfCol r)

/-- A table after `fold_state`'s tasks. -/
def tabH (r : V) (t : Tab) : Tab := { t with state := t.state.map (halfSt r) }

/-- The tables at 656 (`C656`'s). -/
def l656 (m : MachineData) (j : Nat) (s : RS) (r : V) (t : Nat) : List Tab :=
  (nextOf m j s r).tabs.take t ++ (tabsAt m j s (nA m)).drop t

/-- Table `t` messaged. -/
def tbOf (m : MachineData) (j : Nat) (s : RS) (t : Nat) : Tab := (tabsAt m j s (nA m)).getD t tab0

/-- The rows at 656. -/
def rows656 (m : MachineData) (j t : Nat) : Nat → Nat := fun i => if i < t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)

theorem l656_len (m : MachineData) (j : Nat) (s : RS) (r : V) {t : Nat} (ht : t < nA m)
    (hs : s.tabs.length = nA m) : (l656 m j s r t).length = nA m := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  unfold l656
  rw [List.length_append, List.length_take, List.length_drop, tabsAt_len m j s hs]
  omega

/-- The tables at 735 are 656's with table `t` bound. -/
theorem eTabs_eq (m : MachineData) (j : Nat) (s : RS) (r : V) {t : Nat} (ht : t < nA m)
    (hs : s.tabs.length = nA m) : eTabs m j s r t = (l656 m j s r t).set t (boundTab (mOf m j) r (tbOf m j s t)) := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  have hl : ((nextOf m j s r).tabs.take t).length = t := by rw [List.length_take]; omega
  unfold eTabs l656 tbOf
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    ← drop_getD (l := tabsAt m j s (nA m)) (t := t) (by rw [tabsAt_len m j s hs]; exact ht), List.set_cons_zero]

section
variable [XHostV] [AllocModel]

/-- **`fold_state`'s `dispatch` returned** (702): the table at R13, `72 (nA - t)` in RBX, `r`'s high limb in R12, the
state's old length in R15 and its half in R14; the binds' words; table `t`'s state folded in its low half
(`tabH`), its length word the old one. -/
structure F702 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 702)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  sl : s.tabs.length = nA m
  joins : mOf m j < (tbOf m j s t).air.tau
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = word st.data.dmem (at' (tabA tp t) 16)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (tabA tp t) / 2)
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  rd : InRounds K m tp st.data.dmem ((l656 m j s r t).set t (tabH r (tbOf m j s t))) (fun _ => mOf m j)
    (rows656 m j t) (nextOf m j s r).eqr (nextOf m j s r).chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **To `dispatch`'s return** (656 to 702, a joined table). -/
def FoldHeadOk (k K Kc D : Nat) : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  C656 k K m tp j s r t st → mOf m j < (tbOf m j s t).air.tau → Eventually stepX (F702 k K m tp j s r t) st

/-- **From `dispatch`'s return** (702 to 735). -/
def FoldTailOk (k K Kc D : Nat) : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  F702 k K m tp j s r t st → Eventually stepX (E735 k K m tp j s r t) st

/-- **From `dispatch`'s return at eight rows left** (702 to 735, `m = 3`: `unpack`, `free`, the header's copy). -/
def FoldTail3Ok (k K Kc D : Nat) : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  F702 k K m tp j s r t st → mOf m j = 3 → Eventually stepX (E735 k K m tp j s r t) st

theorem foldOk_of {k K Kc D : Nat} (hH : FoldHeadOk k K Kc D) (hT : FoldTailOk k K Kc D) : FoldOk k K Kc D :=
  fun hp hc m hpre tp j s r t st h hj => Eventually.bind (hH hp hc m hpre tp j s r t st h hj)
    fun st1 h1 => hT hp hc m hpre tp j s r t st1 h1

end

end

end X86.Pilot.ConstraintsProveFoldDefs
