module

public import X86.Pilot.STEInv

/-!
# `Hints::extend`: a turn's `Hints::stream`, in the hints' terms

At the call `m1` (RSP the frame `R 64 m`, RDI `self`, RSI and RDX `other`'s name `t`), the hints `HSx H O`: `sc_of`
gives `SC m1 H R` (`R`: `other`'s header and blocks, the window); `hsx_stream` the hints after it, `self` holding
`hApp H name []`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

/-- `Hints::stream`'s call in `Hints::extend`: the frame, the arguments, the hints. -/
structure AtS (K : Nat) (o : BitVec 64) (hs os : List Strm) (m : MachineData) (H O : List Strm) (t : Nat)
    (m1 : MachineData) : Prop where
  rsp : rspOf m1 = R 64 m
  rdi : reg m1 .rdi = selfOf m
  rsi : reg m1 .rsi = ptrAt m1.dmem (hEnt m1.dmem o t)
  rdx : (reg m1 .rdx).toNat = lenAt m1.dmem (hEnt m1.dmem o t)
  df : m1.df = m.df
  hx : HSx K o hs os m H O m1.dmem
  ht : t < O.length

/-- The window as numbers. -/
theorem geoW {m : MachineData} (hK : 344 ≤ K) (hp : Pre K o hs os m) :
    (W K m).toNat = (rspOf m).toNat - (stack + K) ∧ stack + K ≤ (rspOf m).toNat ∧
      (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 ∧ (R 64 m).toNat = (rspOf m).toNat - 64 := by
  have h0 := hp.stk.sp
  have w0 := hp.stk.wNw
  unfold NoWrap at w0
  exact ⟨hp.stk.nat.1, h0, w0, toNat_below (by omega)⟩

/-- The old blocks apart from the window and the registry. -/
theorem Pre.oldW {m : MachineData} (hp : Pre K o hs os m) :
    ∀ r ∈ oldBlks o hs os m, SR r (W K m, stack + K + 8) ∧ SR r (base, size) := by
  have h' : Sep ((selfOf m, 24) :: (o, 24) :: ((hBlksOf m.dmem (selfOf m) hs ++ hBlksOf m.dmem o os) ++
    [(W K m, stack + K + 8), (base, size)])) := hp.sep
  obtain ⟨-, h1⟩ := sep_cons.mp h'
  obtain ⟨-, h2⟩ := sep_cons.mp h1
  obtain ⟨-, -, h3⟩ := List.pairwise_append.mp h2
  exact fun r hr => ⟨h3 r hr _ (by simp), h3 r hr _ (by simp)⟩

theorem Pre.oldN {m : MachineData} (hp : Pre K o hs os m) :
    ∀ r ∈ oldBlks o hs os m, r.2 ≠ 0 → NoWrap r.1 r.2 := fun r hr h0 => by
  unfold oldBlks at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (blks_own hp.self r hr h0).2.1
  · exact (blks_own hp.other r hr h0).2.1

/-- The window data memory at every step. -/
theorem winM {m : MachineData} {H O : List Strm} {d : DataMem} (hp : Pre K o hs os m) (hx : HSx K o hs os m H O d) :
    Mapped d (W K m) (stack + K + 8) := fun u hu => by
  refine hx.ko _ (fun ⟨r, hr, hin⟩ => ?_) (hp.stk.wMap u hu)
  have h0 : r.2 ≠ 0 := by unfold InRange at hin; omega
  exact not_both (hp.oldN r hr h0) hp.stk.wNw ((hp.oldW r hr).1 h0 (by omega)) hin (inRange_self hu)

end

end X86.Pilot.STE
