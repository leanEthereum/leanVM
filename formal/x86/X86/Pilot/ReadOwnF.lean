module

public import X86.Pilot.ReadOwnE

/-!
# `Mem::read` under `AtO`: the walk from `cA`

`exitA`: the cell already written, the return with the reads untouched. `stepB`: the walk's three leaves, the return,
`leafA1`, `leafA2`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

theorem fr_nat {q w r s : Nat} (s1 : s + 376 ≤ r) (s2 : w = r - (s + 376)) (s3 : w + (s + 376 + 8) ≤ 2 ^ 64)
    (h1 : r - 48 + 0 ≤ q) (h2 : q < r - 48 + 48) : w + (s + 376) ≤ 2 ^ 64 ∧ w ≤ q ∧ q < w + (s + 376) := by
  omega

variable [AllocModel]

/-- The contract's goal: returned with `Post`. -/
def Q (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- `cA`'s and `cG`'s dirty bytes are in `Fr`. -/
theorem fr_rgs {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {dA : DataMem} (hcell : g 18 = cellOf m dA)
    (hcN : NoWrap (g 18) 21) {q : BitVec 64} {r lo hi : Nat} {b : BitVec 64} {sz : Nat}
    (hr : (r, lo, hi) ∈ [(0, 0, 48), (1, 0, 24), (1, 104, 136), (1, 128, 136), (1, 120, 128), (2, 0, 21)])
    (hb : (rgs m g)[r]? = some (b, sz)) (h1 : b.toNat + lo ≤ q.toNat) (h2 : q.toNat < b.toNat + hi) :
    Fr m dA q := by
  have s1 := hpre.stk.sp
  have s2 := hpre.stk.nat.1
  have s3 := hpre.stk.wNw
  have mN := hpre.mN
  have hrv := rv_nat hpre
  unfold NoWrap at s3 mN hcN
  have hM : ∀ {lo hi : Nat}, 104 ≤ lo → hi ≤ 136 → (MOf m).toNat + lo ≤ q.toNat → q.toNat < (MOf m).toNat + hi →
      Fr m dA q := fun hlo hhi h1 h2 => .inr (.inl (by rw [inRange_iff (by omega)]; omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · simp only [rgs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [toNat_below (by omega)] at h1 h2
    obtain ⟨f1, f2, f3⟩ := fr_nat s1 s2 s3 h1 h2
    right; right; right; right; right; right
    rw [inRange_iff f1]
    exact ⟨f2, f3⟩
  · simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (by rw [inRange_iff (by omega)]; omega)
  · simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hM (lo := 104) (hi := 136) (Nat.le_refl _) (Nat.le_refl _) h1 h2
  · simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hM (lo := 128) (hi := 136) (by decide) (Nat.le_refl _) (by omega) h2
  · simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hM (lo := 120) (hi := 128) (by decide) (by decide) (by omega) (by omega)
  · simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inr (.inl ?_))
    rw [← hcell, inRange_iff (by omega)]
    omega


omit [AllocModel] in
theorem byte_cond [Labels] {E : Env} {b : Bool}
    (h : (SBool.cmp .eq .W8 (Sym.load 2 20 1) (Sym.lit 2)).eval E = b) :
    decide (E.load 2 20 1 = BitVec.ofNat 64 2) = b := by
  rw [← h]
  show _ = CmpOp.apply .eq .W8 (E.load 2 20 1) (BitVec.ofNat 64 2)
  rw [eq8 _ (Store.load1_lt _ _ _) 2 (by decide)]

omit [AllocModel] in
theorem len_cond [Labels] {E : Env} {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (Sym.load 1 120 8) (Sym.load 1 104 8))).eval E = b) :
    decide (E.load 1 120 8 = E.load 1 104 8) = !b := by
  rw [← h]
  show _ = !!CmpOp.apply .eq .W64 (E.load 1 120 8) (E.load 1 104 8)
  rw [eq64, Bool.not_not]

section
variable [XHostV] {k : Nat}

/-- **The return when the cell was written**: the reads untouched. -/
theorem exitA {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
    (hm : Match (cA.envAt k g st.data) wA.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (cA.envAt k g st.data)))
    (h2 : (cA.envAt k g st.data).load 2 20 1 = BitVec.ofNat 64 2) : Q m st' := by
  have ca := ca_of hA
  obtain ⟨e1, e2, e3, e4⟩ := AtO.exit hA hm hpc okA0
  obtain ⟨-, -, l0, l8, l20⟩ := loadsA hA
  have hst := hm.sameOutside_within hA.wf wwA0
  have hsub : ∀ x ∈ cA.dirty ++ [], x ∈ [(0, 0, 48), (1, 0, 24), (1, 104, 136), (1, 128, 136), (1, 120, 128),
      (2, 0, 21)] := by decide
  refine ⟨e1.trans (ret_eq hpre), e2, st.data.dmem, hA.p.af.gr, hA.p.af.used, hA.p.af.uok, hA.p.af.lt, ?_, ?_,
    fun _ i hi => (hst _ fun ⟨_, h, _⟩ => (by cases h)).trans (hA.p.hd i hi), fun hne => ?_,
    frame_post hpre e4 fun q ⟨x, hq, b, sz, hb, q1, q2⟩ => ?_, erase_saved e3⟩
  · show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ exA0.1, ← hA.p.cell]
    exact l0
  · show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ exA0.2, ← hA.p.cell]
    exact l8
  · rw [← hA.p.cell, ← l20] at hne
    exact absurd h2 hne
  · have hb' : (rgs m g)[x.1]? = some (b, sz) := by
      unfold rgs
      rw [← ca.regs]
      exact hb
    exact fr_rgs hpre hA.p.cell ca.cN (hsub x hq) hb' q1 q2

/-- **The walk from `cA`**: the return, or `cG` directly or through `grow_one`. -/
theorem stepB (hp : Placed code k) (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4))
    {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st) :
    Eventually stepX (fun st' => Q m st' ∨ ∃ g', AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG m) g' st') st := by
  refine AtO.walk hp hA wA (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨At2.g' [] cA cG wA.S1 (cA.envAt k g st.data), ?_⟩),
    fun st1 ⟨hm, hc, hpc⟩ => (leafA2 hpre hA hm hpc hgo ?_ ?_).mono fun _ h => .inr ⟨_, h⟩, trivial⟩
  · exact exitA hpre hA hm hpc (of_decide_eq_true (byte_cond hc.1))
  · exact leafA1 hpre hA hm hpc (fun h => by have := len_cond hc.1; simp [h] at this)
      (fun h => by have := byte_cond hc.2.1; simp [h] at this)
  · have := len_cond hc.1
    simpa using this
  · intro h
    have := byte_cond hc.2.1
    simp [h] at this

end

end

end X86.Pilot.ReadOwn
