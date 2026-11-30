module

public import X86.Pilot.LayoutOfMidS298
public import X86.Pilot.LayoutOfTurnFlush
public import X86.Pilot.LayoutOfTurnS94
public import X86.Pilot.LayoutOfTurnS101
public import X86.Pilot.LayoutOfTurnS107d
public import X86.Pilot.LayoutOfTurnS50b
public import X86.Pilot.LayoutOfTurnS55
public import X86.Pilot.Memcpy

/-!
# `cpu::layout::layout_of`: a table's turn from its steps

Each table's `Parts` (`parts`): the cuts as the step lemmas' states, the memory at the turn's head `d0` existential;
then a turn under the turn's precondition (`turnOkT`), given the callees' contracts.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc tbL go18L ralL padL fiL)
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **A table's parts** from the steps, given the callees' contracts. -/
noncomputable def parts {k : Nat} (hp : Placed code k) (hpad : Spec (Labels.label padL) Padding.Pre PadPostS)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS)
    (hgo : Spec (Labels.label go18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    (hra : Spec (Labels.label ralL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (htb : Spec (Labels.label tbL) (TableBlocks.Pre 8) (TableBlocks.PostC 8))
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) (htp : TPre m)
    {t : Nat} (ht : t < 6) : Parts k m t where
  nF := nFl t
  nC := nCc t
  p55 st := ∃ d0, P55 k m t d0 st
  hd i st := ∃ d0, HD k m t d0 i st
  mc i st := ∃ d0, MC k m t d0 i st
  pl i j st := ∃ d0, PL k m t d0 i j st
  r1 i st := ∃ d0, R1 k m t d0 i st
  g1 i st := ∃ d0, G1 k m t d0 i st
  r2 i st := ∃ d0, R2 k m t d0 i st
  g2 i st := ∃ d0, G2 k m t d0 i st
  al st := ∃ d0, AC k m t d0 st
  cl j st := ∃ d0 p, CL k m t d0 p j st
  cm j st := ∃ d0 p, CM k m t d0 p j st
  b1 st := ∃ d0, Mid k m t d0 1 st
  b2 st := ∃ d0, Mid k m t d0 2 st
  b3 st := ∃ d0, Mid k m t d0 3 st
  fr st := FR k m t st
  nF0 := nFl_pos ht
  nC0 := (nCc_pos ht).1
  s50 st h := (stepT50 hp hpad hpre st h).mono fun _ h' => ⟨_, h'⟩
  s55 st := fun ⟨_, h⟩ => (stepT55 hp htp.1 hpre st h).mono fun _ h' => ⟨_, h'⟩
  s94 i st _ := fun ⟨_, h⟩ => (stepT94 hp hmc hpre st h).mono fun _ h' => ⟨_, h'⟩
  s101 i st _ := fun ⟨_, h⟩ => (stepT101 hp hpre st h).mono fun _ h' => ⟨_, h'⟩
  s107 i j st _ hj := fun ⟨_, h⟩ => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (stepT107a hp hpre st h).mono fun _ h' => .inl ⟨by decide, _, h'⟩
    · exact (stepT107b hp hfi hpre st h).mono fun _ h' => .inr ⟨_, h'⟩
  s141 i st _ := fun ⟨_, h⟩ => (stepT141P hp hgo hfi hpre st h).mono fun _ h' =>
    h'.elim (fun h' => .inl ⟨_, h'⟩) fun h' => .inr ⟨_, h'⟩
  s145 i st _ := fun ⟨_, h⟩ => (stepT145P hp hfi hpre st h).mono fun _ h' => ⟨_, h'⟩
  s169 i st _ := fun ⟨_, h⟩ => (stepT169 hp hgo hpre st h).mono fun _ h' => .inl ⟨_, h'⟩
  s174 i st _ := fun ⟨_, h⟩ => (stepT174 hp hpre st h).bind fun s h' => by
    rcases h' with ⟨h1, h'⟩ | ⟨h1, h'⟩
    · exact .done _ (.inl ⟨h1, _, h'⟩)
    · exact (stepT185 hp hpre s h').mono fun _ h'' => .inr ⟨h1, _, h''⟩
  s227 st := fun ⟨_, h⟩ => (stepT227 hp hra hpre st h).mono fun _ ⟨p, h'⟩ => ⟨_, p, h'⟩
  s242 j st _ := fun ⟨_, p, h⟩ => (stepT242 hp hpre st h).mono fun _ h' => ⟨_, p, h'⟩
  s245 j st _ := fun ⟨_, p, h⟩ => (stepT245 hp hmal hpre st h).bind fun s h' => by
    rcases h' with ⟨h1, h'⟩ | ⟨h1, h'⟩
    · exact .done _ (.inl ⟨h1, _, p, h'⟩)
    · exact (stepT262 hp hpre s h').bind fun s2 h2 =>
        (stepTB htb hpre htp s2 (tb1c hpre h2)).mono fun _ h3 => .inr ⟨h1, _, h3⟩
  s280 st := fun ⟨_, h⟩ => (stepMid hp hpre (by decide) st h).bind fun s h' =>
    (stepTB htb hpre htp s h').mono fun _ h'' => ⟨_, h''⟩
  s289 st := fun ⟨_, h⟩ => (stepMid hp hpre (by decide) st h).bind fun s h' =>
    (stepTB htb hpre htp s h').mono fun _ h'' => ⟨_, h''⟩
  s298 st := fun ⟨_, h⟩ => step298 hp hfree hpre st h
  s302 st h := step302 hp hpre st h

/-- **The turn** under the turn's precondition, from the callees' contracts. -/
theorem turnOkT {k : Nat} (hp : Placed code k) (hpad : Spec (Labels.label padL) Padding.Pre PadPostS)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS)
    (hgo : Spec (Labels.label go18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    (hra : Spec (Labels.label ralL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (htb : Spec (Labels.label tbL) (TableBlocks.Pre 8) (TableBlocks.PostC 8))
    (hfree : Spec (Labels.label "free") FreePre FreePost) : TurnOkT k :=
  fun _ hpre htp _ st h => (parts hp hpad hmc hfi hgo hra hmal htb hfree hpre htp h.t6).turn st h

end

end X86.Pilot.LayoutOf
