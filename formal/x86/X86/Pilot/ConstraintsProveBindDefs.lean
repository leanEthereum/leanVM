module

public import X86.Pilot.ConstraintsProvePoly7

/-!
# `constraints::prove`: the binds' interface

A table's bind splits at the weight's product: `E735` (`field::mul` returned, table `t` bound except its weight, the
product in RAX:RDX). `FoldOk` (a joined table folded: `w656` to 686, the division, `w687`, `dispatch` of `fold_state`,
`w702`, at `m = 3` `unpack`, `w718`, `free`, `w722`, the weight's `field::mul`) is the part not yet proved; the table
not joined (`ConstraintsProveBind1.headN`) and the tail from 735 (`TailOk`) are the rest of `BindOk`.
-/

namespace X86.Pilot.ConstraintsProveBindDefs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen
open X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- A table bound by `r` at variable `mm` when joined, its weight not yet updated. -/
def boundTab (mm : Nat) (r : V) (t : Tab) : Tab := if mm < t.air.tau then t.bind r else t

/-- The weight's factor: `1 + zeta_m + r` for a joined table, else `r`. -/
def facOf (m : MachineData) (j : Nat) (r : V) (t : Tab) : V :=
  if mOf m j < t.air.tau then oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r else r

theorem bindStep_eq (m : MachineData) (j : Nat) (r : V) (t : Tab) :
    bindStep (mOf m j) ((zetaOf m).getD (mOf m j) 0) r t =
      { boundTab (mOf m j) r t with weight := mulE t.weight (facOf m j r t) } := by
  unfold bindStep boundTab facOf
  by_cases h : mOf m j < t.air.tau <;> simp [h, Tab.bind]

/-- The tables messaged, `s`'s tables of the right length. -/
theorem tabsAt_eq (m : MachineData) (j : Nat) (s : RS) (h : s.tabs.length = nA m) :
    tabsAt m j s (nA m) = (pOf (zetaOf m) (mOf m j) s).2.1 := by
  unfold tabsAt
  rw [acc_msgs m j s h, List.drop_of_length_le (by omega), List.append_nil]

theorem next_tabs (m : MachineData) (j : Nat) (s : RS) (r : V) (h : s.tabs.length = nA m) :
    (nextOf m j s r).tabs = (tabsAt m j s (nA m)).map (bindStep (mOf m j) ((zetaOf m).getD (mOf m j) 0) r) := by
  rw [tabsAt_eq m j s h]; rfl

/-- The tables messaged number `nA`. -/
theorem tabsAt_len (m : MachineData) (j : Nat) (s : RS) (h : s.tabs.length = nA m) :
    (tabsAt m j s (nA m)).length = nA m := by
  unfold tabsAt accOf
  rw [List.length_append, ConstraintsProveAccumDefs.foldl_len, List.length_take, List.length_drop]
  simp only [List.length_nil]
  omega

theorem drop_getD {l : List Tab} {t : Nat} (h : t < l.length) : l.getD t tab0 :: l.drop (t + 1) = l.drop t := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The tables at 735: those `< t` bound, table `t` bound but for its weight, the rest messaged. -/
def eTabs (m : MachineData) (j : Nat) (s : RS) (r : V) (t : Nat) : List Tab :=
  (nextOf m j s r).tabs.take t ++ boundTab (mOf m j) r ((tabsAt m j s (nA m)).getD t tab0) ::
    (tabsAt m j s (nA m)).drop (t + 1)

/-- The words fixed in the binds (`C656`'s). -/
def wsB (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (16, FieldPowers.lo r)] ++
    eW 64 24 (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r) ++ eW 736 744 r ++ eW 752 760 r ++
    eW 96 128 (nextOf m j s r).claim ++ eW 40 32 (nextOf m j s r).u

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- `InRounds` with other rows where only tables without a state differ. -/
theorem inRounds_rows {K : Nat} {m : MachineData} {tp : BitVec 64} {d : DataMem} {ts : List Tab}
    {kj rows rows' : Nat → Nat} {eqr chi : List V} (h : InRounds K m tp d ts kj rows eqr chi)
    (hr : ∀ i < nA m, rows' i ≠ rows i → (ts.getD i tab0).state = none) : InRounds K m tp d ts kj rows' eqr chi := by
  refine ⟨h.ws, ⟨h.tabs.len, fun i hi => ?_, h.tabs.joined⟩, h.hp, h.eqV, h.chiV, h.chiL⟩
  have ht := h.tabs.tab i hi
  by_cases he : rows' i = rows i
  · rw [he]; exact ht
  · have hn := hr i hi he
    refine ⟨ht.air, ht.form, ht.cols, ht.tau, ht.weight, ?_⟩
    have := ht.state
    rw [hn] at this ⊢
    exact this

/-- **Table `t`'s weight's product returned** (735): the table at R13, the next at R14, `72 (nA - t)` in RBX, the
variable in R15, `r`'s high limb in R12, the new weight in RAX:RDX; the binds' words; table `t` bound but for its
weight. -/
structure E735 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 735)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  sl : s.tabs.length = nA m
  r13 : reg st.data .r13 = tabA tp t
  r14 : reg st.data .r14 = tabA tp (t + 1)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  r12 : reg st.data .r12 = FieldPowers.hi r
  rax : reg st.data .rax = FieldPowers.lo (mulE ((tabsAt m j s (nA m)).getD t tab0).weight
    (facOf m j r ((tabsAt m j s (nA m)).getD t tab0)))
  rdx : reg st.data .rdx = FieldPowers.hi (mulE ((tabsAt m j s (nA m)).getD t tab0).weight
    (facOf m j r ((tabsAt m j s (nA m)).getD t tab0)))
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  rd : InRounds K m tp st.data.dmem (eTabs m j s r t) (fun _ => mOf m j)
    (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) (nextOf m j s r).eqr (nextOf m j s r).chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **A joined table folded** (656 to 735), the part of `BindOk` not yet proved. -/
def FoldOk (k K Kc D : Nat) : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  C656 k K m tp j s r t st → mOf m j < ((tabsAt m j s (nA m)).getD t tab0).air.tau →
  Eventually stepX (E735 k K m tp j s r t) st

/-- **From the weight's product** (735 to 656, 102 or 766; `w735v`). -/
def TailOk (k K Kc D : Nat) : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  E735 k K m tp j s r t st →
  Eventually stepX (fun st' => C656 k K m tp j s r (t + 1) st' ∨ C102 k K m tp (j + 1) (nextOf m j s r) st' ∨
    (j + 1 = nOf m ∧ C766 k K m tp (nextOf m j s r) 0 [] st')) st

end

end

end X86.Pilot.ConstraintsProveBindDefs
