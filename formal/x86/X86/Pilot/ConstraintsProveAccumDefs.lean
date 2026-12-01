module

public import X86.Pilot.ConstraintsProveAccumKit
public import X86.Pilot.ConstraintsProveSteps

/-!
# `constraints::prove`: a table's message accumulated, the inner cuts

From `C406` (the three sums in registers): `A413` (the buffer freed, the quadratic coefficient at 640 and 152) and
`A463` (`.L…_84`: `u` after the table's message in RCX and RAX, the endpoints with the constant, the weight); then the
weighted endpoint and quadratic coefficient added to `p` (`ConstraintsProveAccum3`). `acc_vals`: the fold one table
further, from the sums.
-/

namespace X86.Pilot.ConstraintsProveAccumDefs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

/-- The words every point of the accumulation keeps: the round's, `p`, `u` and the claim before table `t`. -/
def wsA (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) : List (Nat × BitVec 64) :=
  wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s t).1.1 ++ eW 296 304 (accOf m j s t).1.2 ++
    eW 40 32 (accOf m j s t).2.2 ++ eW 96 128 s.claim

section
variable [XHostV] [AllocModel]

/-- **The buffer freed** (413): the sums `S0` and `S1` in R14, RBX, R15, R13, `Q` at 640 and 152. -/
structure A413 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 413)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  joins : mOf m j < (s.tabs.getD t tab0).air.tau
  r12 : reg st.data .r12 = tabA tp t
  acc : [reg st.data .r14, reg st.data .rbx, reg st.data .r15, reg st.data .r13] =
    [FieldPowers.lo (sumsOf m j s t).1, FieldPowers.hi (sumsOf m j s t).1, FieldPowers.lo (sumsOf m j s t).2.1,
      FieldPowers.hi (sumsOf m j s t).2.1]
  ws : WordsAt st.data.dmem (G m) (wsA m tp j s t)
  wm : WordsAt st.data.dmem (G m) (wsM m tp j s t)
  wq : WordsAt st.data.dmem (G m) (eW 640 152 (sumsOf m j s t).2.2)
  first : word st.data.dmem (fa m 80) = BitVec.allOnes 64 ↔ (s.tabs.getD t tab0).state = none
  rd : InRounds K m tp st.data.dmem (tabsMsg m j s t)
    (fun i => if i ≤ t then mOf m j else nOf m - j) (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- **`u` after table `t`'s message** (463): `u` in RCX (low) and RAX, the constant in RDX and R10, `p0 = S0 + c` in
RDI and R8, `S1` in R15 and R13, the weight in R12 and RSI, `p`'s low endpoint limb in R14, the tables' end in RBX. -/
structure A463 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 463)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  joins : mOf m j < (s.tabs.getD t tab0).air.tau
  regs : [reg st.data .rax, reg st.data .rcx, reg st.data .rdx, reg st.data .r10, reg st.data .rdi,
    reg st.data .r8, reg st.data .r15, reg st.data .r13, reg st.data .r12, reg st.data .rsi, reg st.data .r14,
    reg st.data .rbx] =
    [FieldPowers.hi (accOf m j s (t + 1)).2.2, FieldPowers.lo (accOf m j s (t + 1)).2.2,
      FieldPowers.lo (s.tabs.getD t tab0).air.form.constant, FieldPowers.hi (s.tabs.getD t tab0).air.form.constant,
      FieldPowers.lo ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.hi ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.lo (sumsOf m j s t).2.1, FieldPowers.hi (sumsOf m j s t).2.1,
      FieldPowers.lo (s.tabs.getD t tab0).weight, FieldPowers.hi (s.tabs.getD t tab0).weight,
      FieldPowers.lo (accOf m j s t).1.1, tp + BitVec.ofNat 64 (72 * nA m)]
  ws : WordsAt st.data.dmem (G m) (wsA m tp j s t)
  wm : WordsAt st.data.dmem (G m) (wsM m tp j s t)
  wq : WordsAt st.data.dmem (G m) (eW 640 152 (sumsOf m j s t).2.2)
  rd : InRounds K m tp st.data.dmem (tabsMsg m j s t)
    (fun i => if i ≤ t then mOf m j else nOf m - j) (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- **After a `field::mul`** called from the frame: what every cut keeps, the walk's writes the only change. -/
theorem after_mul {K Kc D : Nat} {m : MachineData} (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st)
    {d1 : MachineData} {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun p => decide (p.2.2 ≤ 832)) = true)
    (hf : SameOutside st.data.dmem d1.dmem (Xof m lim)) (hk : Kept st.data.dmem d1.dmem) (hdf : d1.df = st.data.df)
    (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hbp : reg d1 .rbp = reg st.data .rbp) {d2 : MachineData}
    {pc : Int64} (hd : d2.dmem = d1.dmem) (hsv : Saved d1 d2) (hsp2 : rspOf d2 = rspOf d1 + 8#64) :
    Body K m ⟨d2, pc⟩ ∧ SameOutside st.data.dmem d2.dmem (Xof m lim) ∧ Kept st.data.dmem d2.dmem := by
  have hf2 : SameOutside st.data.dmem d2.dmem (Xof m lim) := by rw [hd]; exact hf
  have hk2 : Kept st.data.dmem d2.dmem := by rw [hd]; exact hk
  refine ⟨body_lo hpre hB hf2 (fun q hq => xof_lo hpre hl hq) hk2 (hsv.2.2.trans hdf) ?_
    (((hsv.1 .rbp rfl).trans hbp).trans hB.rbp), hf2, hk2⟩
  rw [hsp2, hsp1, BitVec.add_assoc]; exact r0_32 m

end

/-- **The fold one table further**, table `t` joining: `p` gains the weighted endpoint and quadratic coefficient,
`u` the weighted `σ` on the table's first round. -/
theorem acc_vals (m : MachineData) (j : Nat) (s : RS) (t : Nat) (hj : mOf m j < (s.tabs.getD t tab0).air.tau) :
    (accOf m j s (t + 1)).1.1 = (accOf m j s t).1.1 ^^^ mulE (s.tabs.getD t tab0).weight
      (if (zetaOf m).getD (mOf m j) 0 = 0 then (sumsOf m j s t).2.1 ^^^ (s.tabs.getD t tab0).air.form.constant
        else (sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant) ∧
    (accOf m j s (t + 1)).1.2 = (accOf m j s t).1.2 ^^^ mulE (s.tabs.getD t tab0).weight (sumsOf m j s t).2.2 ∧
    (accOf m j s (t + 1)).2.2 = if (s.tabs.getD t tab0).state = none then (accOf m j s t).2.2 ^^^
      mulE (s.tabs.getD t tab0).weight (((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant) ^^^
        mulE ((zetaOf m).getD (mOf m j) 0) (((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant) ^^^
          ((sumsOf m j s t).2.1 ^^^ (s.tabs.getD t tab0).air.form.constant))) else (accOf m j s t).2.2 := by
  have hm := msg_vals m j s t (accOf m j s t).2.2
  simp only at hm
  rw [accOf_succ m j s t hj]
  simp only [msgStep, hj, ↓reduceIte, hm, and_self]

theorem xor_cancel (a b c : V) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  rw [BitVec.xor_comm b c, ← BitVec.xor_assoc, BitVec.xor_assoc a c c, BitVec.xor_self, BitVec.xor_zero]

theorem foldl_len (eqr : List V) (mm : Nat) (zm : V) :
    ∀ (l : List Tab) (a : (V × V) × List Tab × V), (l.foldl (msgStep eqr mm zm) a).2.1.length =
      a.2.1.length + l.length
  | [], _ => rfl
  | x :: l, a => by
    rw [List.foldl_cons, foldl_len eqr mm zm l, List.length_cons]
    unfold msgStep
    split <;> simp only [List.length_append, List.length_singleton] <;> omega

/-- Table `t` after its message keeps its weight. -/
theorem msgTab_weight (m : MachineData) (j : Nat) (s : RS) (t : Nat)
    (hj : mOf m j < (s.tabs.getD t tab0).air.tau) :
    ((tabsMsg m j s t).getD t tab0).weight = (s.tabs.getD t tab0).weight := by
  have ht : t < s.tabs.length := by
    refine Classical.byContradiction fun hc => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hj
    exact absurd hj (Nat.not_lt_zero _)
  have hl : (accOf m j s t).2.1.length = t := by
    unfold accOf; rw [foldl_len, List.length_take]; simp only [List.length_nil]; omega
  have hm := msg_vals m j s t (accOf m j s t).2.2
  simp only at hm
  unfold tabsMsg
  rw [accOf_succ m j s t hj]
  simp only [msgStep, hj, ↓reduceIte, hm]
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

theorem blocks_pos (mm : Nat) : 0 < blocksOf mm := by
  have hv : 0 < vecsOf mm := Nat.pos_of_ne_zero (by unfold vecsOf; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  unfold blocksOf tasksOf chunkOf
  split
  · rw [Nat.div_self hv]; decide
  · exact Nat.lt_min.mpr ⟨Nat.div_pos (by omega) (by decide), by decide⟩

end

end X86.Pilot.ConstraintsProveAccumDefs
