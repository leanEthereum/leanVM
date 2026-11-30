module

public import X86.Pilot.LeafBalancePassCg

/-!
# `prove_balance`: the pass's task's return as `dispatch` asks it

`taskOut`: `NC13Model.Post` at a task's entry `m1` is `TaskOut famP`: its value clauses are `famP`'s result, and what
it changes (`WrP`: the range's partials and groups, the 8192 bytes below its return address) is the range's outputs
and its stack, read at `m1` as at `dv d1` (`grp_cg`, `grA_cg`). `passTasks`: `PassTasks` from `New_call_13`'s
precondition at each range's entry (`PassPre`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at')
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

section
variable {m1 d : MachineData}

theorem bLo_cg (h : Cg m1 d) (b : Nat) : bLo m1 b = bLo d b := by unfold bLo; rw [h.nt, h.nbl]

theorem bHi_cg (h : Cg m1 d) (b : Nat) : bHi m1 b = bHi d b := by unfold bHi; rw [h.nt, h.nbl]

theorem nGr_cg (h : Cg m1 d) {t : Nat} (ht : t < 3) (task : Nat) : nGr m1 t task = nGr d t task := by
  unfold nGr chN chRem
  rw [h.vw t ht 24 (by decide), h.vw t ht 8 (by decide), h.vw t ht 16 (by decide)]

theorem grA_cg (h : Cg m1 d) {t : Nat} (ht : t < 3) (task j : Nat) : grA m1 t task j = grA d t task j := by
  unfold grA chP
  rw [h.vw t ht 24 (by decide), h.vw t ht 0 (by decide), h.vw t ht 8 (by decide)]

/-- A group at `m1` is one at `d` over the same range. -/
theorem grp_cg (h : Cg m1 d) {b task t j : Nat} (hg : Grp m1 b task t j) :
    bLo d b ≤ task ∧ task < bHi d b ∧ t < 3 ∧ j < nGr d t task := by
  obtain ⟨-, -, h1, h2, ht, h3⟩ := hg
  exact ⟨by rw [← bLo_cg h]; exact h1, by rw [← bHi_cg h]; exact h2, ht, by rw [← nGr_cg h ht]; exact h3⟩

end

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem nOf_lt (d : MachineData) : DispatchKit.nOf d < 2 ^ 64 := (reg d .rdi).isLt

omit [XHost] [AllocModel] in
theorem sOf_dv (d : MachineData) : sOf (dv d) = 0 := by unfold sOf; rw [dv_rsi]; rfl

omit [XHost] [AllocModel] in
theorem eOf_dv (d : MachineData) : eOf (dv d) = DispatchKit.nOf d := by
  unfold eOf; rw [dv_rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (nOf_lt d)

omit [AllocModel] in
/-- The range at a task's entry. -/
theorem se_tin {d1 m1 : MachineData} {s e : Nat} (he : e ≤ DispatchKit.nOf d1)
    (hin : DispatchKit.TaskIn famP d1 s e m1) (hse : s ≤ e) : sOf m1 = s ∧ eOf m1 = e := by
  have hn := nOf_lt d1
  have h1 : m1.regs.get64 .rsi = BitVec.ofNat 64 s := hin.start
  have h2 : m1.regs.get64 .rdx = BitVec.ofNat 64 e := hin.stop
  unfold sOf eOf
  rw [h1, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  exact ⟨Nat.mod_eq_of_lt (by rw [e64]; omega), Nat.mod_eq_of_lt (by rw [e64]; omega)⟩

omit [AllocModel] in
/-- **The task's return is `TaskOut famP`.** -/
theorem taskOut {d1 m1 m1' : MachineData} {s e : Nat} (hse : s < e) (he : e ≤ DispatchKit.nOf d1)
    (hin : DispatchKit.TaskIn famP d1 s e m1) (hQ : NC13Model.Post m1 m1') :
    DispatchKit.TaskOut famP d1 s e m1 m1' := by
  obtain ⟨h1, h2, hso, hsv⟩ := hQ
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  refine ⟨⟨h1, h2⟩, hso.mono fun p hp => ?_, hsv⟩
  rcases hp with hp | ⟨b, task, t, j, hg, hp⟩ | hp
  · rw [cg.ob, es, ee] at hp
    exact .inl (.inl hp)
  · obtain ⟨g1, g2, ht, g3⟩ := grp_cg cg hg
    have hb := hg.1
    have hb' := hg.2.1
    rw [es] at hb
    rw [ee] at hb'
    refine .inl (.inr ⟨b, task, t, j, hb, hb', ⟨by rw [sOf_dv]; exact Nat.zero_le _, by rw [eOf_dv]; omega,
      g1, g2, ht, g3⟩, ?_⟩)
    rw [← grA_cg cg ht]
    exact hp
  · exact .inr hp

variable (C : LeafBalanceModel.Callees) (I : In) (k K Kc Kg D : Nat)

/-- **The pass's tasks' precondition** at each range's entry. -/
def PassPre : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st0 d1,
  P1095 C I k K m al be point ls lam j r L chi p st0 → Call1095 m st0.data d1 →
  ∀ s e m1, s < e → e ≤ DispatchKit.nOf d1 → DispatchKit.TaskIn famP d1 s e m1 → NC13SpecY.PreY m1

variable {C I k K Kc Kg D}

/-- **The tasks' contracts** from `New_call_13`'s, given its precondition at each range's entry. -/
theorem passTasks (hpp : PassPre C I k K Kc Kg D) : PassTasks C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi p st0 d1 h hcl => by
    have e : DispatchKit.callOf d1 = Labels.label X86.Code.F.New_call_13.sym := by
      unfold DispatchKit.callOf; rw [hcl.regs .rsi (by simp)]; exact h.rsi
    exact DispatchKit.tasks_of (TP := NC13SpecY.PreY) (TQ := NC13Model.Post) (by rw [e]; exact hc.tPass)
      (fun s e' m1 hs he hin => hpp hp hc m hpre al be point ls lam j r L chi p st0 d1 h hcl s e' m1 hs he hin)
      (fun _ _ _ _ hs he hin hq => taskOut hs he hin hq)

end

end

end X86.Pilot.LeafBalanceRound
