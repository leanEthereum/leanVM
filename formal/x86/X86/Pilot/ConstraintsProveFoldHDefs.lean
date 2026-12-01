module

public import X86.Pilot.ConstraintsProveFoldDefs
public import X86.Pilot.ConstraintsProveFoldFam
public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Sym

/-!
# `constraints::prove`: a joined table's fold up to `dispatch`, its interface

`fold_state` (656 to 702) for table `t`'s state of `L` vectors: `half = L / 2`, the chunk (`chF`: 128 from 2048
vectors, else `max(half, 1)`), `tkF = ceil(half / chunk)` tasks. At `dispatch`'s call (`K701`) the frame holds the
closure (200), `r`'s splat (320) and the chunk (496). `PreOk` (the family's `Pre` there) and `PostOk` (`F702` from
`dispatch`'s `Post`) give `FoldHeadOk` by the walks (`ConstraintsProveFoldH.foldHeadOk_of`).
-/

namespace X86.Pilot.ConstraintsProveFoldHDefs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The chunk and the tasks for a state of `L` vectors. -/
def chF (L : Nat) : Nat := if 2048 ≤ L then 128 else max (L / 2) 1
def tkF (L : Nat) : Nat := (chF L + L / 2 - 1) / chF L

theorem chF_pos (L : Nat) : 0 < chF L := by unfold chF; split <;> omega
theorem chF_le (L : Nat) : chF L ≤ max (L / 2) 1 := by unfold chF; split <;> omega
theorem chF_le' (L : Nat) : chF L ≤ L / 2 + 1 := by unfold chF; split <;> omega

/-- `r`'s splat: eight copies of its two words. -/
def splatW (r : V) : List (Nat × BitVec 64) :=
  (List.range 16).map fun i => (320 + 8 * i, if i % 2 = 0 then FieldPowers.lo r else FieldPowers.hi r)

/-- The frame at `dispatch`'s call: the closure (`highs`, its length, `&chunk`, `&r`, `lows`, the chunk, `half`,
the tasks), the chunk at 496, `r`'s splat at 320, for the state at `p` of `L` vectors. -/
def clW (m : MachineData) (p : BitVec 64) (L : Nat) (r : V) : List (Nat × BitVec 64) :=
  [(200, p + BitVec.ofNat 64 (128 * (L / 2))), (208, BitVec.ofNat 64 (L - L / 2)), (216, fa m 496),
    (224, fa m 320), (232, p), (240, BitVec.ofNat 64 (chF L)), (248, BitVec.ofNat 64 (L / 2)),
    (256, BitVec.ofNat 64 (tkF L)), (496, BitVec.ofNat 64 (chF L))] ++ splatW r

/-- The frame bytes the walks to the call write (region 0's offsets). -/
def limF : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 232, 296), (0, 352, 480), (0, 528, 536)]

section
variable [XHostV] [AllocModel]

/-- **At `dispatch`'s call** (`d1`), from `C656`'s state `st` (table `t` joined). -/
structure K701 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat)
    (st : MachineState) (d1 : MachineData) : Prop where
  c : C656 k K m tp j s r t st
  hj : mOf m j < (tbOf m j s t).air.tau
  sp : rspOf d1 = R0 m + BitVec.ofNat 64 24
  rdi : reg d1 .rdi = BitVec.ofNat 64 (tkF (lenAt st.data.dmem (tabA tp t)))
  call : DispatchKit.callOf d1 = Labels.label X86.Code.F.New_call_f5c4ae36.sym
  rdx : reg d1 .rdx = fa m 200
  rbx : reg d1 .rbx = reg st.data .rbx
  rbp : reg d1 .rbp = reg st.data .rbp
  r13 : reg d1 .r13 = reg st.data .r13
  r12 : reg d1 .r12 = FieldPowers.hi r
  r14 : reg d1 .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (tabA tp t) / 2)
  r15 : reg d1 .r15 = word st.data.dmem (at' (tabA tp t) 16)
  ws : WordsAt d1.dmem (G m) (clW m (ptrAt st.data.dmem (tabA tp t)) (lenAt st.data.dmem (tabA tp t)) r)
  fr : SameOutside st.data.dmem d1.dmem (Xof m limF)
  kp : Kept st.data.dmem d1.dmem
  df : d1.df = st.data.df

/-- **`dispatch`'s precondition at the call.** -/
def PreOk (k K Kc D : Nat) : Prop := Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st d1,
  K701 k K m tp j s r t st d1 → DispatchKit.Pre D ConstraintsProveFoldFam.fsF d1

/-- **`F702` from `dispatch`'s return.** -/
def PostOk (k K Kc D : Nat) : Prop := Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st d1 (st2 : MachineState),
  K701 k K m tp j s r t st d1 → st2.pc = Host.addrOf (k + 702) → rspOf st2.data = rspOf d1 + 8#64 →
  DispatchKit.Post D ConstraintsProveFoldFam.fsF d1 st2.data → F702 k K m tp j s r t st2

/-- **The fold's values at `dispatch`'s return** (`d2`), from `C656`'s memory `d`: vector `v < half` of the state at
`p` (`L` vectors), lane `l`, is `lo + r (lo + hi)`, `hi` the same lane of vector `v + half`. -/
def VecOk (d d2 : DataMem) (p : BitVec 64) (L : Nat) (r : V) : Prop :=
  ∀ v < L / 2, ∀ l < 8, word128 d2 (at' p (128 * v + 16 * l)) =
    word128 d (at' p (128 * v + 16 * l)) ^^^
      mulE r (word128 d (at' p (128 * v + 16 * l)) ^^^ word128 d (at' p (128 * (v + L / 2) + 16 * l)))

/-- **`fold_state`'s tasks joined**: `VecOk` from `dispatch`'s return. -/
def ValsOk (k K Kc D : Nat) : Prop := Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st d1 (d2 : MachineData),
  K701 k K m tp j s r t st d1 → DispatchKit.Post D ConstraintsProveFoldFam.fsF d1 d2 →
  VecOk st.data.dmem d2.dmem (ptrAt st.data.dmem (tabA tp t)) (lenAt st.data.dmem (tabA tp t)) r

end

end

end X86.Pilot.ConstraintsProveFoldHDefs
