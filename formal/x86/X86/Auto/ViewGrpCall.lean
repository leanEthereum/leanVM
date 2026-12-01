module

public import X86.Auto.ViewGrp
public import X86.Auto.LinkCall
public import X86.Auto.RgPieces

/-!
# The J-free call rule over moving groups

A function holding moving state (`GV`: owned cells `own`, the groups' fixed cells `H` and moving cells `C`) runs its
cuts over the entry with `H` and the entry's group cells `C0` erased (`eraseM mE (InC (H ++ C0))`), as `At2H.callOJ`
asks. Every byte of `H` and of the groups' cells at a call leaf is then in the outer ranges `J` (`At2H.inJG`): it was
erased or not data memory at the entry (the move since the entry, `Mov.new`), and the leaf's footprint, heap ranges
and the allocator's window lie in owned cells (`FootIn`, one decided fact per cut by `At2H.footIn`), which `Sep` keeps
apart from them. So `At2H.callG` is `callOJ` whose `J` obligations are discharged inside the rule: the callee's
effect is a `Mov` of the groups plus its written cells, each in the call's `clim`, the callees' window or `H`.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 mE : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {own ro H C0 C : List Rng}

/-- **The leaf's footprint inside owned cells**: what a leaf from cut `A` may write (`A`'s dirty ranges and the
leaf's writes), the heap ranges and the callees' window (below the frame) are bytes of the owned cells `own`. -/
def FootIn (A : Cut2H) (k : Nat) (g : Nat → BitVec 64) (d m0 : MachineData) (fsz c : Nat) (S : SState)
    (own : List Rng) : Prop :=
  ∀ a, InLim (A.envAt k g d) (A.dirty ++ limOf S) a ∨ InOuter (A.H k g d) a ∨
    InRange (winBase m0 fsz c) (stack + c) a → InC own a

omit [XHostV] [AllocModel] in
/-- A range inside a cell of `L`: its bytes are bytes of `L`. -/
theorem inC_wi {L : List Rng} {x : Rng} {y : Rng} (hy : y ∈ L) (hw : Wi x y) (hn : NoWrap y.1 y.2) :
    ∀ a, InRange x.1 x.2 a → InC L a := fun _ h => ⟨y, hy, in_wi hw hn h⟩

/-- **`FootIn` from the cut's cells**: every piece of `A.dirty ++ limOf S` inside a cell `Cl` of the cut (`limCells`,
decided: `(r, j, n)` the first `n` bytes of region `r`, base ghost `j`), each cell, heap range and the window inside
owned cells. -/
theorem At2H.footIn {O : List (BitVec 64 × Nat)} (hA : At2H k m0 fsz O A P g st) {Cl : List (Nat × Nat × Nat)}
    (hok : limCells A.toCut Cl (A.dirty ++ limOf S) = true)
    (hC : ∀ q ∈ Cl, ∀ a, InRange (g q.2.1) q.2.2 a → InC own a)
    (hH : ∀ o ∈ A.H k g st.data, ∀ a, InRange o.1 o.2 a → InC own a)
    (hW : ∀ a, InRange (winBase m0 fsz c) (stack + c) a → InC own a) : FootIn A k g st.data m0 fsz c S own := by
  rintro a (h | ⟨o, ho, h⟩ | h)
  · obtain ⟨q, hq, h⟩ := At2H.inCells hA hok h
    exact hC q hq a h
  · exact hH o ho a h
  · exact hW a h

omit [AllocModel] in
/-- **A cell of the frame inside a `clim` range** (`(0, lo, hi)`, the frame region 0 of `fsz + 8` bytes): its bytes
are in `InLim`. -/
theorem At2H.inLimFr {O : List (BitVec 64 × Nat)} (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8))
    {clim : List (Nat × Nat × Nat)} {lo hi o l : Nat} (hq : (0, lo, hi) ∈ clim) (h1 : lo ≤ o) (h2 : o + l ≤ hi)
    (hhi : hi ≤ fsz + 8) (hl : 0 < l) {a : BitVec 64} (ha : In (fb m0 fsz + BitVec.ofNat 64 o, l) a) :
    InLim (A.envAt k g st.data) clim a := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hn := hA.wf.noWrap 0 (g 17) (fsz + 8) hb
  rw [Fixed.frame hA.fixed] at hn
  have hn' : (fb m0 fsz).toNat + (fsz + 8) ≤ 2 ^ 64 := hn
  refine At2H.inLim0 hA hr hq hhi (in_wi (c := (fb m0 fsz + BitVec.ofNat 64 lo, hi - lo)) ?_ ?_ ha)
  · show (fb m0 fsz + BitVec.ofNat 64 lo).toNat ≤ (fb m0 fsz + BitVec.ofNat 64 o).toNat ∧
      (fb m0 fsz + BitVec.ofNat 64 o).toNat + l ≤ (fb m0 fsz + BitVec.ofNat 64 lo).toNat + (hi - lo)
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · show (fb m0 fsz + BitVec.ofNat 64 lo).toNat + (hi - lo) ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

omit [XHostV] in
/-- No byte in an owned cell and in a fixed or moving group cell. -/
theorem Sep.disjG {d : DataMem} (hS : Sep d (own ++ H ++ C) ro) {a : BitVec 64} (h1 : InC own a)
    (h2 : InC (H ++ C) a) : False := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  have hpw := hS.pw
  rw [List.append_assoc] at hpw
  have hap := (List.pairwise_append.mp hpw).2.2 x hx y hy
  exact not_in_ap hap (hS.nw x (by simp [hx])) (hS.nw y (List.mem_append_left _
      (by rw [List.append_assoc]; exact List.mem_append_right _ hy))) hxa hya

/-- **The groups are outer at a call leaf**: over the erased entry, every data byte of the fixed group cells `H` and
of the groups' cells at the leaf is in `J`. -/
theorem At2H.inJG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hm : Match (A.envAt k g st.data) S st1.data) (hfoot : FootIn A k g st.data m0 fsz c S own)
    (hS : Sep st1.data.dmem (own ++ H ++ C) ro) (hnew : ∀ a, InC C a → InC C0 a ∨ mE.dmem.get? a = none)
    {a : BitVec 64} (ha : InC (H ++ C) a) (hs : (st1.data.dmem.get? a).isSome) : InOuter J a := by
  have h0 : m0.dmem.get? a = none := by
    subst hm0
    rw [eraseM_get]
    split
    · rfl
    · rename_i hx
      rcases inC_append.mp ha with h | h
      · exact absurd (inC_append.mpr (.inl h)) hx
      · rcases hnew a h with h | h
        · exact absurd (inC_append.mpr (.inr h)) hx
        · exact h
  by_cases hJ : InOuter J a
  · exact hJ
  have hf := At2H.leafFoot hA hm a fun h => by
    rcases h with h | h | h
    · exact hS.disjG (hfoot a (.inl h)) ha
    · rcases inOuter_append.mp h with ⟨o, ho, h⟩ | h
      · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hS.disjG (hfoot a (.inr (.inr h))) ha
        · obtain ⟨y, hy, hya⟩ := ha
          have hy' : y ∈ own ++ H ++ C ++ ro :=
            List.mem_append_left _ (by rw [List.append_assoc]; exact List.mem_append_right _ hy)
          exact not_in_apart (hS.nw y hy') base_nw (hS.reg y hy') hya h
      · exact hJ h
    · exact hS.disjG (hfoot a (.inr (.inl h))) ha
  rw [hf, h0] at hs
  cases hs

/-- **A call into a callee that moves the groups** (`At2H.callOJ` with its outer-range obligations discharged):
`hG` the views at the leaf (the groups' cells `Cf d`, each byte the entry's or not data memory there); the callee's
effect a `Mov` of the groups' cells, its written cells `F` in the call's `clim`, the callees' window or `H`. -/
theorem At2H.callG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hJ : J1 m0 J) (hw : AllocWin m0 fsz c) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)} (hspec : Spec (Labels.label l) Pc Qc)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {clim : List (Nat × Nat × Nat)} {i : Nat}
    {cs : List (SBool × Bool)} (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat}
    (hK : K ≤ stack + c) (hfoot : FootIn A k g st.data m0 fsz c S own) {Cf : DataMem → List Rng}
    (hG : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data →
      Sep st1.data.dmem (own ++ H ++ Cf st1.data.dmem) ro ∧ ∀ a, InC (Cf st1.data.dmem) a → InC C0 a ∨
        mE.dmem.get? a = none)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      ∃ C2 F, Mov st1.data.dmem st2.data.dmem (Cf st1.data.dmem) C2 F ∧
        (∀ a, InC F a → InLim (A.envAt k g st.data) clim a ∨ InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨
          InC H a) ∧
        (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧ st2.data.df = st1.data.df ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 :=
  At2H.callOJ hA hJ hw hspec hok hi hK hPc fun st1 st2 hm _ hq => by
    obtain ⟨hS, hnew⟩ := hG st1 hm
    obtain ⟨C2, F, hM, hF, hr, hdf, hP⟩ := hB st1 st2 hm hq
    have hJa : ∀ a, InC (H ++ Cf st1.data.dmem) a → st1.data.dmem.get? a = none ∨ InOuter J a := fun a ha => by
      cases hs : st1.data.dmem.get? a with
      | none => exact .inl rfl
      | some _ => exact .inr (At2H.inJG hA hm0 hm hfoot hS hnew ha (by rw [hs]; rfl))
    refine ⟨fun a ha => hM.same a fun h => ha ?_, hr, fun q hq hs => hM.kept q (fun h => ?_) hs, hdf, hP⟩
    · rcases h with h | h | h | h
      · rcases hJa a (inC_append.mpr (.inr h)) with h | h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      · rcases hF a h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rcases hJa a (inC_append.mpr (.inl h)) with h | h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases hJa q (inC_append.mpr (.inr h)) with h | h
      · rw [h] at hs
        cases hs
      · exact hq h

end

end

end X86.Auto.V
