module

public import X86.Pilot.AddProdPost
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the contract

The scan a loop over the groups passed; a match or the push (through `grow_one` when full) reaches the tail jump, whose
target `add_term`'s contract gives the postcondition (`post`).
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

variable [AllocModel] [XHostV]

/-- From the tail's point, through `add_term`, the return. -/
theorem fin {k : Nat} (hp : Placed code k) (ht : Spec (Labels.label termL) AddTerm.Pre AddTerm.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 52)) (hT : Tj m st) :
    Eventually (stepX) (Ret m) st := by
  have hM : Mid m st.data.dmem := hT.mem.elim (mid_found hpre) (mid_new hpre)
  refine Eventually.bind (tail hp hpre hpc hT (g_le m)) fun ⟨d1, pc1⟩ ⟨hpc1, hTa⟩ => ?_
  dsimp only at hpc1 hTa
  subst hpc1
  have hret : retOf d1 = retOf m := by
    show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hTa.dmem, hTa.rsp, hTa.ret]
  exact Eventually.mono (ht d1 (atPre hpre hM hTa)) fun st2 ⟨hpc2, hsp2, hq⟩ =>
    ⟨hpc2.trans hret, hsp2.trans (by rw [hTa.rsp]), post hpre hM hTa (at_of hpre hTa hq)⟩

/-- **The contract**: placed anywhere, with `grow_one`'s and `add_term`'s contracts at their labels, `add_product` adds
the product's term to its group. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32))
    (ht : Spec (Labels.label termL) AddTerm.Pre AddTerm.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hpush : ∀ st, st.pc = Host.addrOf (k + 29) → Pt m (lenM m) st → Eventually (stepX) (Ret m) st :=
    fun st hpc hP => Eventually.bind (full hp hg hpre hpc hP) fun st2 ⟨hpc2, hS⟩ =>
      Eventually.bind (store hp hpre hpc2 hS) fun st3 ⟨hpc3, hT⟩ => fin hp ht hpre hpc3 hT
  refine Eventually.bind (entry hp hpre) fun st0 h0 => ?_
  rcases h0 with ⟨hpc0, -, hP0⟩ | ⟨hpc0, hH0⟩
  · exact hpush st0 hpc0 hP0
  refine Sym.loop (Q := Ret m) (fun n st => ∃ j, n = lenM m - j ∧ st.pc = Host.addrOf (k + 22) ∧ Hd m j st)
    (fun _ st ⟨j, hn, hpc, hH⟩ => ?_) ⟨0, rfl, hpc0, hH0⟩
  have hj := hH.lt
  refine Eventually.bind (turn hp hpre hpc hH) fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hT⟩ | ⟨hpc1, hH1⟩ | ⟨hpc1, hP1⟩
  · exact Eventually.mono (fin hp ht hpre hpc1 hT) fun _ h => .inl h
  · exact .done _ (.inr ⟨lenM m - (j + 1), by omega, j + 1, rfl, hpc1, hH1⟩)
  · exact Eventually.mono (hpush st1 hpc1 hP1) fun _ h => .inl h

end

end X86.Pilot.AddProd
