module

public import X86.Pilot.ExecScalarsRowStep1

/-!
# `cpu::execute::execute_scalars`: `grow_amortized` on the row's table

`GrAt` (1052): back from `grow_amortized(header, len, 3 + n, 4, 4)` with `Ok`, the block moved, room for the row.
`grow_pre`: its precondition at the call; `fr_grow`: the frame bytes outside the header's capacity and pointer it
keeps.
-/

namespace X86.Pilot.ExecScalarsRowGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.GrowKit X86.Pilot.GrowAmortized
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMvKeep

@[expose] public section

variable [AllocModel]

section
variable [XHostV] {S : Sem} (GR : GRep S)

/-- **Back from `grow_amortized`** (1052) in the step on `s` with the arm's result `r`. -/
structure GrAt (k : Nat) (m : MachineData) (s : StW S.G) (r : ArmR S) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1052)
  bd : Body GR m st
  rax : reg st.data .rax = BitVec.allOnes 64
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.2.2.2.2.2
  r12 : reg st.data .r12 = BitVec.ofNat 64 (3 + rowW r.1)
  r14 : reg st.data .r14 = at' (Fr m) (736 + 24 * r.1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (12 + 4 * rowW r.1)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = r.2.2.2.2.1
  row : ∀ i < 3 + rowW r.1, u32 st.data.dmem (at' (Fr m) (512 + 4 * i)) = (rowL s r).getD i 0
  room : (s.tr.rows r.1).length + (3 + rowW r.1) ≤ capAt st.data.dmem (tv (Fr m) r.1)
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem (r.2.2.1, r.2.2.2.1, s.adv) (trCounted s)
  ok : OkW s
  nxt : r.2.2.2.2.1 < 2 ^ 32 ∧ r.2.2.2.2.2 < 2 ^ 32
  fpc : r.2.2.2.2.2 < maxCells
  wid : r.1 < 6 ∧ r.2.1.length = rowW r.1
  lt : s.steps < maxSteps

end

/-- `grow_amortized`'s window at a call from the loop. -/
theorem w_nat {m d1 : MachineData} (hs : Stk (1736 + cStk) m) (hr : rspOf d1 = F8 m) :
    (GrowAmortized.W d1).toNat = (F8 m).toNat - (stack + 200) := by
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  unfold GrowAmortized.W
  rw [hr, toNat_below (by omega)]

/-- **The frame bytes `grow_amortized` keeps**: outside row `t`'s capacity and pointer. -/
theorem fr_grow {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) {t : Nat}
    (ht : t < 6) {d1 : MachineData} {d2 : DataMem} (hr : rspOf d1 = F8 m)
    {P : BitVec 64} {N : Nat} (hP : ∀ q, (st.data.dmem.get? q).isSome →
      ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 q → ¬InRange P N q)
    (hf : SameOutside st.data.dmem d2 fun q => InRange (tv (Fr m) t) 16 q ∨
      InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2 q ∨ InRange P N q ∨
      InRange base size q ∨ InRange (GrowAmortized.W d1) (stack + 200) q)
    {o n : Nat} (hon : o + n ≤ 1744) (hh : o + n ≤ 736 + 24 * t ∨ 736 + 24 * t + 16 ≤ o) :
    Agree st.data.dmem d2 (at' (Fr m) o) n := fun i hi => hf _ fun h => by
  have hs := bd.stk
  have hq := fr_win hs hon hi
  have hold : ¬InRange (tgt st.data.dmem (Fr m) t).1 (tgt st.data.dmem (Fr m) t).2
      (at' (Fr m) o + BitVec.ofNat 64 i) := fun h => by
    obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd hq
    rw [← he, bd.rep.fresh _ (tgtB' ht) _ hk] at h1
    exact absurd h1 (by decide)
  rcases h with h | h | h | h | h
  · exact fr_apart hs hon (by omega) (by omega) hi h
  · exact hold h
  · exact hP _ (bd.cf.kept _ (win_some bd hq)) hold h
  · exact win_notBase hs hq h
  · have e1 := fr_nat hs
    have e3 := f8_nat hs
    have hF := fr_nw hs
    have hsp := hs.sp
    have hc : cStk = 4096 := rfl
    have hw := w_nat hs hr
    have hWn : NoWrap (GrowAmortized.W d1) (stack + 200) := by unfold NoWrap; omega
    rw [X86.Sym.inRange_iff hWn, hw] at h
    unfold at' at h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
    omega

end

end X86.Pilot.ExecScalarsRowGrow
