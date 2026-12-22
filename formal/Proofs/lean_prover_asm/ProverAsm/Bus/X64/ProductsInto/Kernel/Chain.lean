module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Entry

/-!
# `vertical::products_into`'s closure: from cut to cut

`kstep`: a leaf of a walk at the next cut, every cut's facts `KP`: the entry's ghosts below `19`,
memory as at the entry but for the frame (`Fr`), and the cut's own (`Q`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime

@[expose] public section

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 392

/-- Memory as at the entry but for the frame; the direction flag the entry's. -/
def Fr (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (fun a => InRange (fb m0) 392 a) ∧ d.df = m0.df

/-- A cut's facts: the entry's ghosts below `19`, `Fr`, the cut's own. -/
def KP [Kraken.Labels] (m0 : MachineData) (Q : (Nat → BitVec 64) → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  (∀ j < 19, g j = g0 m0 j) ∧ Fr m0 d ∧ Q g

end

public section

/-- The cuts' dirty ranges: the frame's, or none. -/
theorem dirty_ok : ∀ c ∈ [entry, q1, p1, q2, p2, q3], ∀ q ∈ c.dirty, q = (0, 0, 392) := by decide

section
variable [Kraken.Labels]

theorem gOf_lookup {σ : List (Nat × Sym)} {env : Env} {j : Nat} {T : Sym} (h : σ.lookup j = some T) :
    gOf σ env j = T.eval env := by
  simp [gOf, sv, h]

theorem gOf_low {σ : List (Nat × Sym)} (hk : σ.all (fun q => decide (20 ≤ q.1)) = true) {env : Env}
    {j : Nat} (hj : j < 20) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
      have ha : (j == a) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, ha]
      exact ih hk.2
  simp [gOf, sv, this, Sym.eval]

end

section
variable [Host] {k Sk : Nat} {m0 : MachineData}

/-- The regions of a cut over the entry's. -/
theorem regions_of {c : Cut2} (hrs : c.rs = entry.rs) {g : Nat → BitVec 64} (hg : ∀ j < 19, g j = g0 m0 j)
    {d : MachineData} : (c.envAt k g d).regions = kregs m0 := by
  have : (c.envAt k g d).regions = (entry.envAt k g d).regions := by
    show c.regions g = entry.regions g
    unfold Cut.regions
    rw [hrs]
  rw [this, entry_regions hg]

theorem region0_of {c : Cut2} (hrs : c.rs = entry.rs) {g : Nat → BitVec 64} (hg : ∀ j < 19, g j = g0 m0 j)
    {d : MachineData} : (c.envAt k g d).regions[0]? = some (fb m0, 400) := by
  rw [regions_of hrs hg]; rfl

omit [Host] in
/-- A byte of the frame's first `392` is in the frame. -/
theorem inRange_of_inLim {env : Env} (h0 : env.regions[0]? = some (fb m0, 400))
    {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q = (0, 0, 392)) {a : BitVec 64}
    (h : ∃ p ∈ l, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + p.2.2) : InRange (fb m0) 392 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [hl p hp] at hb h1 h2
  rw [h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := (fb m0).isLt
  simp only at h1 h2
  omega

/-- **A leaf at the next cut**: its ghosts `σ`'s, `KP` carried. -/
theorem kstep (hf : KF Sk m0) {A B : Cut2} (hAr : A.rs = entry.rs) (hBr : B.rs = entry.rs)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 392)) (hBd : B.dirty = [(0, 0, 392)]) (hBa : B.aliases = [])
    (hBb : B.bounds = alignK) {Q Q' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH A (KP m0 Q) g st)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 7 S [(0, 0, 392)] = true) (hkeys : σ.all (fun q => decide (20 ≤ q.1)) = true)
    (hQ : Q g → Q' (gOf σ (A.envAt k g st.data))) :
    At2 k m0 392 (fun _ => False) kH B (KP m0 Q') (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, ⟨hfr, hdf⟩, hq⟩ := hA.p
  have hg' : ∀ j < 19, gOf σ (A.envAt k g st.data) j = g0 m0 j := fun j hj =>
    (gOf_low hkeys (by omega)).trans (hg j hj)
  have hA0 := region0_of (k := k) (d := st.data) hAr hg
  have hB0 := region0_of (k := k) (d := st'.data) hBr hg'
  have hw : writesWithin S [(0, 0, 392)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  refine hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide)) (fun q hq => by rw [hBa] at hq; cases hq)
    (fun q hq => ?_) (fun a h => .inl ?_) ⟨hg', ⟨fun a ha => ?_, hm.df.trans hdf⟩, hQ hq⟩
  · rw [hBb] at hq
    have hr := regions_of (k := k) (d := st'.data) hBr hg'
    simp only [alignK, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb : ∀ r, 1 ≤ r → ∀ b n', (kregs m0)[r]? = some (b, n') →
        ((alignFact r 32).1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat <
          (alignFact r 32).2 :=
      fun r h1 b n' h => align_bound (by rw [hr]; exact h) (hf.buf _ (kregs_drop h 1 h1)).2.2.2
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb _ (by decide) _ _ rfl
  · rcases h with h | h
    · rw [hBd]
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
      have hp0 : p = (0, 0, 392) := by
        rcases List.mem_append.mp hp with h | h
        · exact hAd _ h
        · simpa using h
      subst hp0
      rw [hA0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨(0, 0, 392), List.mem_singleton_self _, _, _, hB0, h1, h2⟩
    · exact absurd h id
  · rw [← hfr a ha]
    exact hm.sameOutside_within hA.wf hw a fun h => ha (inRange_of_inLim hA0
      (fun q hq => by simpa using hq) h)

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
