module

public import X86.Auto.GrindZDefs
public import X86.Auto.GrindZWalks
public import X86.Auto.CallKit
public import X86.Auto.ViewLoop
public import X86.Pilot.GrindFrom0
public meta import X86.Auto.GrindZWalks
public meta import X86.Sym

/-!
# `ProverState::grind` at zero bits (`Grind_ce796b59`): the contract

The entry, `grind_from` (its zero-bit contract `GrindFrom0`: RAX zero, its window written), then the exit test on RAX:
the return, the push path refuted.
-/

namespace X86.Auto.GrindZ

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_ce796b59

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Only the stack below the return slot written: `PostV`'s cell. -/
def Wr (m : MachineData) (d : DataMem) : Prop := SameOutside m.dmem d fun a => ∃ c ∈ [(S m, 648)], In c a

/-- Back from `grind_from`: its tag (18) is `None`. -/
def Inv1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := g 18 = 0 ∧ Wr m d.dmem

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

omit [XHostV] [AllocModel] in
theorem Wr.step {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 648, 648)], In c a) :
    Wr m d' := fun a ha => (h a ha).trans (hw a ha)

theorem entryA (hpre : PreV m) : At2H k m 648 [] cE (fun _ _ => True) (entryG m 648 []) ⟨m, Host.addrOf k⟩ :=
  At2H.entryH (rest := []) (H := []) (hs := []) (by rw [List.append_nil]; exact hpre.sep) (by simp) rfl
    (by simp) (by simp)

/-- The grind: `grind_from`'s label. -/
def gfL : Label := X86.Code.F.Grind_from_2ec41040.sym

theorem step0 (hp : Placed code k) (hpre : PreV m)
    (hgf : Spec (Labels.label gfL) X86.Pilot.GrindFrom0.Pre X86.Pilot.GrindFrom0.Post) :
    Eventually stepX (fun st => ∃ g, At2H k m 648 [] c1 (Inv1 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves call (
    auto_callW hE hgf okE1 (Inv1 m)
    all_goals
      auto_args hE hm [.rsi, .rsp] with (S m)
      have hF : GrindFrom0.F st1.data = S m := by
        unfold GrindFrom0.F
        rw [show rspOf st1.data = _ from hsp, BitVec.add_sub_cancel]
      have hn := hpre.sep.nw (S m, 656) (by simp [own])
    · refine ⟨by unfold reg; rw [hsi]; exact hpre.bits, ?_, ?_⟩
      · rw [hF]
        exact ((hpre.sep.kept hk).map (S m, 656) (by simp [own])).mono (by dsimp only; omega)
      · rw [hF]
        exact hn.mono (by dsimp only; omega)
    · exact ⟨hq.2.1.mono fun a h => .inl h, hq.2.2⟩
    · have hw1 : Wr m st1.data.dmem := At2H.leafFr hE rfl hm (by decide +kernel)
      have hw2 : Wr m st2.data.dmem := hw1.step (hq.2.1.mono fun a h => ⟨_, List.mem_singleton_self _,
        in_wi (c' := (GrindFrom0.F st1.data, 616)) (c := (fb m 648, 648))
          (by rw [hF]; exact (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (S m, 616) (S m, 648)))
          (hn.mono (by dsimp only; omega) : NoWrap (S m) 648) h⟩)
      refine ⟨?_, hw2⟩
      auto_ghosts
      exact hq.1)

omit [AllocModel] in
/-- **Back from `grind_from`**: the exit on `None`; the push path is refuted. -/
theorem step1 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 648 [] c1 (Inv1 m) g st) : Eventually stepX (Ret m) st := by
  obtain ⟨h0, hW⟩ := id hA.p
  refine hA.walk hp w1 (by walk_ret) ?_
  auto_leaves ret (
    auto_ret hA
    exact ⟨h1, h2, hW.step (At2H.leafFr hA rfl hm (by decide +kernel)), h3⟩) trap (auto_no [h0])

/-- **The contract**: `grind(self, 0)` writes only its stack. -/
theorem spec (hp : Placed code k)
    (hgf : Spec (Labels.label gfL) X86.Pilot.GrindFrom0.Pre X86.Pilot.GrindFrom0.Post) :
    Spec (Host.addrOf k) PreV PostV := fun _ hpre =>
  (step0 hp hpre hgf).bind fun _ ⟨_, hA⟩ => step1 hp hA

end

end

end X86.Auto.GrindZ
