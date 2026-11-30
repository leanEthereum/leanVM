module

public import X86.Pilot.LeafBalancePassOut
public import X86.Pilot.DispatchView

/-!
# `prove_balance`: the pass's tasks' precondition, its tools

A task's entry `m1` holds `dispatch`'s inputs and outputs as at the call (`ag_m1`); a frame range, a vector's prefix
and an owned block's part are mapped and do not wrap at the call (`frm`, `vec_rng`, `vec_part`); an input is no
output (`ro_out`, from where each lies, `outIn`); a byte `New_call_13` may write off its stack is an output
(`wr_out`); the closure's environments are frame ranges at fixed offsets (`env0_dv`, `envL`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [AllocModel]

/-- Bytes `c..c+n` of a vector's buffer. -/
theorem vec_part {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) {c n : Nat} (hc : c + n ≤ 16 * capAt d v)
    (hn : 0 < n) : Mapped d (ptrAt d v + BitVec.ofNat 64 c) n ∧ NoWrap (ptrAt d v + BitVec.ofNat 64 c) n := by
  have hc0 : capAt d v ≠ 0 := by intro h0; rw [h0] at hc; omega
  obtain ⟨-, -, hm, hw, -⟩ := h.own hc0
  exact ⟨hm.shift (by omega), hw.shift (by omega) hn⟩

/-- A vector's first `n ≤ len` elements. -/
theorem vec_rng {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) {n : Nat} (hn : n ≤ lenAt d v) :
    Mapped d (ptrAt d v) (16 * n) ∧ NoWrap (ptrAt d v) (16 * n) := by
  by_cases h0 : n = 0
  · subst h0
    exact ⟨fun i hi => absurd hi (by omega), by unfold NoWrap; have := (ptrAt d v).isLt; omega⟩
  · have := vec_part h (c := 0) (n := 16 * n) (by have := h.le; omega) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

end

theorem sub_self_add {a : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) : (a + BitVec.ofNat 64 c - a).toNat = c := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, lt64 hc]

section
variable [XHost]

theorem ro_env {d : MachineData} {x : BitVec 64 × Nat} (hx : x ∈ env0 (dv d)) {q : BitVec 64}
    (hq : InRange x.1 x.2 q) : roP d q := .inl ⟨x, hx, hq⟩

theorem ro_rows {d : MachineData} {t : Nat} (ht : t < 3) {q : BitVec 64}
    (hq : InRange (rowsP (dv d) t) (16 * (rowsN (dv d) t).toNat) q) : roP d q := .inr (.inl ⟨t, ht, .inl hq⟩)

theorem ro_ones {d : MachineData} {t : Nat} (ht : t < 3) {q : BitVec 64}
    (hq : InRange (onesP (dv d) t) (16 * onesN (dv d) t) q) : roP d q := .inr (.inl ⟨t, ht, .inr hq⟩)

theorem ro_T {d : MachineData} {q : BitVec 64} (hq : InRange AccReduce.T 16 q) : roP d q := .inr (.inr (.inl hq))

theorem ro_e56 {d : MachineData} (hne : eqS (dv d) ≠ 0) {q : BitVec 64} (hq : InRange (eqS (dv d)) 56 q) :
    roP d q := .inr (.inr (.inr ⟨hne, .inl hq⟩))

theorem ro_lo {d : MachineData} (hne : eqS (dv d) ≠ 0) {q : BitVec 64}
    (hq : InRange (eqW (dv d) 8) (16 * (eqW (dv d) 16).toNat) q) : roP d q := .inr (.inr (.inr ⟨hne, .inr (.inl hq)⟩))

theorem ro_hi {d : MachineData} (hne : eqS (dv d) ≠ 0) {q : BitVec 64}
    (hq : InRange (eqW (dv d) 32) (16 * (eqW (dv d) 40).toNat) q) : roP d q := .inr (.inr (.inr ⟨hne, .inr (.inr hq)⟩))

/-- The task's entry holds its inputs and outputs as at the call. -/
theorem ag_m1 {d1 m1 : MachineData} {s e : Nat} (hin : DispatchKit.TaskIn famP d1 s e m1) {a : BitVec 64} {n : Nat}
    (h : ∀ q, InRange a n q → roP d1 q ∨ outP d1 s e q) : Ag d1.dmem m1.dmem a n := fun q hq => hin.shared q (h q hq)

/-- The task's stack holds no input or output. -/
theorem z_not {d1 m1 : MachineData} {s e : Nat} (hin : DispatchKit.TaskIn famP d1 s e m1) {q : BitVec 64}
    (hq : InRange (Z m1) 8200 q) : ¬(roP d1 q ∨ outP d1 s e q) := hin.apart q hq

/-- The closure's environments as frame offsets and sizes. -/
def envL : List (Nat × Nat) :=
  [(672, 40), (656, 8), (664, 8), (1088, 16), (1688, 40), (1568, 96), (400, 144), (648, 8), (640, 8), (1408, 160),
    (632, 8)]

omit [XHost] in
theorem envL_ok : envL.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) := by decide

omit [XHost] in
theorem envL_le : ∀ x ∈ envL, x.1 + x.2 ≤ 2368 ∧ 0 < x.2 := by decide

omit [XHost] in
theorem env0_dv {m : MachineData} {point : List V} {j : Nat} {L : LSt} {p : BitVec 64} {d0 d1 : MachineData}
    (hv : DV m point j L p d0 d1) : env0 (dv d1) = envL.map fun x => (fa m x.1, x.2) := by
  simp only [env0, envL, List.map_cons, List.map_nil, hv.cl, hv.np, hv.bp, hv.fp, hv.gp, hv.vp, hv.tp, hv.chp,
    hv.spp, hv.rp, hv.epp]

omit [XHost] in
theorem env0_cg {m1 d : MachineData} (h : Cg m1 d) : env0 m1 = env0 d := by
  simp only [env0, h.cl, h.np, h.bp, h.fp, h.gp, h.vp, h.tp, h.chp, h.spp, h.rp, h.epp]

omit [XHost] in
theorem rows_cg {m1 d : MachineData} (h : Cg m1 d) {t : Nat} (ht : t < 3) :
    rowsP m1 t = rowsP d t ∧ rowsN m1 t = rowsN d t ∧ onesP m1 t = onesP d t ∧ onesN m1 t = onesN d t :=
  ⟨h.tw t ht 8 (by decide), h.tw t ht 16 (by decide), h.tw t ht 32 (by decide),
    congrArg BitVec.toNat (h.tw t ht 40 (by decide))⟩

variable [AllocModel]

omit [AllocModel] in
/-- A group at the task's entry: one of `dispatch`'s, in the range, at the same address. -/
theorem grp_dv {d1 m1 : MachineData} {s e : Nat} (hse : s < e) (he : e ≤ DispatchKit.nOf d1)
    (hin : DispatchKit.TaskIn famP d1 s e m1) {b task t j : Nat} (hg : Grp m1 b task t j) :
    Grp (dv d1) b task t j ∧ s ≤ b ∧ b < e ∧ grA m1 t task j = grA (dv d1) t task j := by
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  obtain ⟨g1, g2, ht, g3⟩ := grp_cg cg hg
  have hb := hg.1
  have hb' := hg.2.1
  rw [es] at hb
  rw [ee] at hb'
  exact ⟨⟨by rw [sOf_dv]; exact Nat.zero_le _, by rw [eOf_dv]; omega, g1, g2, ht, g3⟩, hb, hb', grA_cg cg ht task j⟩

omit [AllocModel] in
/-- **A byte the task may write off its stack is an output.** -/
theorem wr_out {d1 m1 : MachineData} {s e : Nat} (hse : s < e) (he : e ≤ DispatchKit.nOf d1)
    (hin : DispatchKit.TaskIn famP d1 s e m1) {q : BitVec 64} (hw : Wr m1 q) (hz : ¬InRange (Z m1) 8200 q) :
    outP d1 s e q := by
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  rcases hw with hq | ⟨b, task, t, j, hg, hq⟩ | hq
  · rw [cg.ob, es, ee] at hq
    exact .inl hq
  · obtain ⟨hg', hb, hb', hA⟩ := grp_dv hse he hin hg
    rw [hA] at hq
    exact .inr ⟨b, task, t, j, hb, hb', hg', hq⟩
  · exact absurd hq hz

variable {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 : MachineData}

/-- A frame range at a cut. -/
theorem frm (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {o n : Nat} (ho : o + n ≤ 2368) :
    Mapped st.data.dmem (fa m o) n ∧ NoWrap (fa m o) n := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hfo := fa_toNat hpre (m := m) (o := o) (by omega)
  exact stack_part hpre hbd (by rw [hfo, g4]; omega) (by rw [hfo, g4, g5]; omega)

/-- The call's push lies in the stack. -/
theorem b8_stack (hpre : Pre C I K m) (hK : 32 ≤ K) {q : BitVec 64} (hq : InRange (B m - 8#64) 8 q) :
    InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨-, eB⟩ := b0_toNat hpre hK
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  rw [X86.Sym.inRange_iff (by rw [hB8]; omega), hB8] at hq
  rw [inStack_iff hpre]
  omega

/-- `Acc8::reduce`'s table at the call as at the entry. -/
theorem t_get (hpre : Pre C I K m) (hK : 32 ≤ K) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
    (hcl : Call1095 m st0.data d1) {q : BitVec 64} (hq : InRange AccReduce.T 16 q) :
    d1.dmem.get? q = m.dmem.get? q := by
  have hrd := t_rd hpre hq
  rw [hcl.fr q fun hx => hrd.2.1 (b8_stack hpre hK hx)]
  exact rd_keep hpre hK h.rn.bd (lim := []) rfl (fun _ _ => rfl) hrd

/-- Where an output lies: the spare buffers' blocks or the partials'. -/
theorem outIn (h : P1095 C I k K m al be point ls lam j r L chi p st0) (hv : DV m point j L p st0.data d1)
    {s e : Nat} {q : BitVec 64} (he : e ≤ blkN L) (hq : outP d1 s e q) :
    ∃ x, (x ∈ spBlks st0.data.dmem m ∨ x ∈ parB L p) ∧ InRange x.1 x.2 q := by
  rcases hq with hq | ⟨b, task, t, j', -, -, hg, hq⟩
  · have hs : s < e := by
      have := hq; unfold InRange at this
      rcases Nat.lt_or_ge s e with h' | h'
      · exact h'
      · rw [Nat.sub_eq_zero_of_le h'] at this; omega
    obtain ⟨hm, hin, -⟩ := parIn hv hs he hq
    exact ⟨_, .inr hm, hin⟩
  · obtain ⟨ht, -, -, -, hin, -⟩ := grpIn h hv hg hq
    exact ⟨_, .inl (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩), hin⟩

omit [XHost] [AllocModel] in
theorem mem_sp {x : BitVec 64 × Nat} (hx : x ∈ spBlks st0.data.dmem m ∨ x ∈ parB L p) :
    x ∈ rcBlks st0.data.dmem m ++ (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p) := by
  rcases hx with hx | hx <;> simp [hx]

omit [XHost] [AllocModel] in
theorem mem_rc {x : BitVec 64 × Nat}
    (hx : x ∈ rcBlks st0.data.dmem m ∨ x ∈ eqBlks st0.data.dmem m (eqOf point j)) :
    x ∈ rcBlks st0.data.dmem m ++ (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p) := by
  rcases hx with hx | hx <;> simp [hx]

/-- **An input is no output.** -/
theorem ro_out (hpre : Pre C I K m) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
    (hv : DV m point j L p st0.data d1) {s e : Nat} (he : e ≤ blkN L) {q : BitVec 64} (hro : roP d1 q)
    (hout : outP d1 s e q) : False := by
  obtain ⟨x, hx, hq⟩ := outIn h hv he hout
  have hown := h.own
  rcases roIn hpre h hv hro with hf | ⟨y, hy, hq'⟩ | hT
  · exact own_stack hpre hown (mem_sp hx) hq (fr_stack hpre hf.1 hf.2)
  · exact sep_no (sepRO hown hy hx) (own_nw hown (mem_rc hy) hq') (own_nw hown (mem_sp hx) hq) hq' hq
  · exact own_rd hown (mem_sp hx) hq (t_rd hpre hT)

end

end

end X86.Pilot.LeafBalanceRound
