module

public import X86.Pilot.STStreamCmp
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the search

`search`: from the search's head at element 0, the hit's return or the miss (directive 38), by `Sym.loop` over the
two heads, the measure `(len - i) (n + 2) + n + 1` at element `i`'s head and `(len - i) (n + 2) + (n - j)` at its
byte `j`.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

variable [AllocModel] [XHostV]

/-- The search's loop states: element `i`'s head or its byte loop's head at `j`, with their measures. -/
def LS (k : Nat) (m : MachineData) (μ : Nat) (st : MachineState) : Prop :=
  (∃ i, st.pc = Host.addrOf (k + 21) ∧ H m st.data i ∧ μ = (lenM m - i) * (nOf m + 2) + nOf m + 1) ∨
    (∃ i j, st.pc = Host.addrOf (k + 26) ∧ I m st.data i j ∧ μ = (lenM m - i) * (nOf m + 2) + (nOf m - j))

omit [AllocModel] [XHostV] in
theorem mu_next {len i n : Nat} (h : i < len) : (len - (i + 1)) * (n + 2) + (n + 2) = (len - i) * (n + 2) := by
  rw [← Nat.succ_mul]
  congr 1
  omega

/-- **The search**: the hit's return or the miss. -/
theorem search {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 21)) (hH : H m st.data 0) :
    Eventually (stepX) (fun st' => Ret m st' ∨ (st'.pc = Host.addrOf (k + 38) ∧ N m st'.data)) st := by
  refine Sym.loop (LS k m) (fun μ s hs => ?_) (Or.inl ⟨0, hpc, hH, rfl⟩)
  rcases hs with ⟨i, hpc, hH, rfl⟩ | ⟨i, j, hpc, hI, rfl⟩
  · have e := mu_next (n := nOf m) hH.lt
    refine Eventually.mono (turnH hp hpre hpc hH) fun s' h => ?_
    rcases h with ⟨hpc', hH'⟩ | hN | ⟨hpc', hI'⟩
    · exact .inr ⟨_, by omega, .inl ⟨i + 1, hpc', hH', rfl⟩⟩
    · exact .inl (.inr hN)
    · exact .inr ⟨_, by omega, .inr ⟨i, 0, hpc', hI', rfl⟩⟩
  · have e := mu_next (n := nOf m) hI.h.lt
    refine Eventually.bind (turnI hp hpre hpc hI) fun s1 h1 => ?_
    rcases h1 with hr | ⟨hpc1, hI1, hj⟩
    · exact .done _ (.inl (.inl hr))
    refine Eventually.mono (turnB hp hpre hpc1 hI1 hj) fun s' h => ?_
    rcases h with ⟨hpc', hI'⟩ | ⟨hpc', hH'⟩ | hN
    · exact .inr ⟨_, by omega, .inr ⟨i, j + 1, hpc', hI', rfl⟩⟩
    · exact .inr ⟨_, by omega, .inl ⟨i + 1, hpc', hH', rfl⟩⟩
    · exact .inl (.inr hN)

end

end X86.Pilot.STStream
