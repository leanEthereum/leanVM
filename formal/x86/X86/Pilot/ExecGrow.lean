module

public import X86.Pilot.ExecGrowEntry
public import X86.Pilot.ExecGrowStore
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::Mem::grow`, the pages up to cell `idx`

`grow(&mut self, idx)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `used = idx + 1`, then a page of
65536 zero cells pushed (`malloc`, a fill loop, `grow_one` on the full array) until page `idx >> 16` exists. One turn
(`turn`) is `toFill`, `fill`, `capTest`, `store`; the loop over the pages (`spec`) carries `Acc` (the head's memory,
grown from the entry's). `malloc` is taken nonnull and `grow_one` with a valid new layout (`MallocKit.NonNull`,
`GrowOne.PreNN`): an allocation failure traps.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel] [XHostV]

/-- **One turn**: a page added, the head again or the return. -/
theorem turn {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost))
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 13)) (hx : Fx m st.data)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)))
    (hlt : lenAt st.data.dmem (MOf m) ≤ idxOf m / 65536) (hh : HdM m st.data.dmem) :
    Eventually (stepX) (fun st' => Done m st.data.dmem st' ∨ Again m st.data.dmem st' k) st :=
  Eventually.bind (toFill hp hmal hpre hpc hx hr15 hlt hh) fun _ ⟨hpc1, _, hF⟩ =>
    Eventually.bind (fill hp hpre hpc1 hF) fun _ ⟨hpc2, hF2⟩ =>
      Eventually.bind (capTest hp hg hpre hpc2 hF2) fun _ ⟨hpc3, hS⟩ => store hp hpre hpc3 hS

omit [XHostV] in
/-- The accumulated memory through one more step. -/
theorem acc_step {m : MachineData} {h d : DataMem} (hA : Acc m h) (hs : Step m h d) (hH : HdM m d) : Acc m d := by
  obtain ⟨-, hG, hX⟩ := hA
  obtain ⟨hG', -, -, hX'⟩ := hs
  refine ⟨hH, hG.trans hG', (hX.trans hX').mono fun q hq hsm => ?_⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact hq
  · exact .inl hq
  · by_cases ho : InArr m.dmem (MOf m) q
    · exact .inr (.inr (.inl ho))
    · exact absurd hq (hG.out hsm ho)
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))

/-- **The contract**: placed anywhere, `grow` adds zero pages up to page `idx >> 16` and sets `used = idx + 1`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost))
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st hst => ?_
  rcases hst with hr | ⟨hpc, hx, hr15, hlt, hA⟩
  · exact .done _ hr
  refine Sym.loop (Q := Ret m) (fun n st => n = idxOf m / 65536 + 1 - lenAt st.data.dmem (MOf m) ∧
      st.pc = Host.addrOf (k + 13) ∧ Fx m st.data ∧ reg st.data .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)) ∧
      lenAt st.data.dmem (MOf m) ≤ idxOf m / 65536 ∧ Acc m st.data.dmem)
    (fun n st ⟨hn, hpc, hx, hr15, hlt, hA⟩ => Eventually.mono (turn hp hmal hg hpre hpc hx hr15 hlt hA.1)
      fun st' h' => ?_) ⟨rfl, hpc, hx, hr15, hlt, hA⟩
  rcases h' with ⟨hpc', hsp', hcs', hdf', hs, hH, heq⟩ | ⟨hpc', hx', hr15', hlt', hH, hs⟩
  · left
    have hA' := acc_step hA hs hH
    obtain ⟨-, hG, hX⟩ := hA'
    refine ⟨hpc', hsp', hG, hH.used, ?_, hX, hcs', hG.kept, hdf'⟩
    have := hG.le
    rw [hs.2.1, heq] at this ⊢
    unfold tgt
    omega
  · right
    refine ⟨_, ?_, rfl, hpc', hx', hr15', hlt', acc_step hA hs hH⟩
    rw [hn, hs.2.1]
    omega

end

end X86.Pilot.ExecGrow
