module

public import X86.Pilot.FoldReduceFam

/-!
# `fold_reduce`: the task's precondition at every range's entry

From the call (`AtCall`) and a range's entry (`TaskIn famG`): the inputs mapped there (`inM`), apart from the task's
stack (`kA`) and from the range's slots (`oAp`), and `GrindTask.Pre` (`pre_of`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

theorem frL_sub {m : MachineData} {x : BitVec 64 × Nat} (hx : x ∈ frL m) :
    ∃ o, x.1 = B0 m + BitVec.ofNat 64 o ∧ o + x.2 ≤ 120 ∧ 0 < x.2 ∧ 16 ≤ o := by
  simp only [frL, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨40, rfl, by dsimp only; decide, by dsimp only; decide, by decide⟩
  · exact ⟨16, rfl, by dsimp only; decide, by dsimp only; decide, by decide⟩
  · exact ⟨32, rfl, by dsimp only; decide, by dsimp only; decide, by decide⟩
  · exact ⟨24, rfl, by dsimp only; decide, by dsimp only; decide, by decide⟩

theorem capsE_pos {m : MachineData} {x : BitVec 64 × Nat} (hx : x ∈ capsE m) : 0 < x.2 := by
  simp only [capsE, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem insE_pos [XHostV] {m : MachineData} {x : BitVec 64 × Nat} (hx : x ∈ insE m) : 0 < x.2 := by
  rcases List.mem_append.1 hx with hx | hx
  · exact capsE_pos hx
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem bytesAt_of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat} {bs : List UInt8} (hb : BytesAt d a bs)
    (hn : NoWrap a n) (hl : bs.length ≤ n) (h : ∀ q, InRange a n q → d'.get? q = d.get? q) : BytesAt d' a bs :=
  fun i hi ↦ by rw [h _ (DispatchKit.inRange_self hn (by omega))]; exact hb i hi

theorem allOfL {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOfL fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

section
variable [AllocModel] [XHostV] {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat}

/-- The inputs at a range's entry: mapped at the entry, data memory there, not wrapping. -/
theorem inM (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) :
    ∀ x ∈ frL m ++ insE m, Mapped m.dmem x.1 x.2 ∧ Mapped m1.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ 0 < x.2 := by
  obtain ⟨b0m, b0n, -, -⟩ := reg0 h
  have hV := vals h hA
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨o, hx1, ho, hp, -⟩ := frL_sub hx
    have a1 : NoWrap (B0 m + BitVec.ofNat 64 o) x.2 := b0n.shift ho hp
    have mm : Mapped m.dmem (B0 m + BitVec.ofNat 64 o) x.2 := b0m.shift ho
    have md : Mapped d.dmem (B0 m + BitVec.ofNat 64 o) x.2 := mm.of_kept hA.cf.kept
    have ag : ∀ q, InRange (B0 m + BitVec.ofNat 64 o) x.2 q → m1.dmem.get? q = d.dmem.get? q :=
      fun q hq ↦ agF hV hi hx q (hx1 ▸ hq)
    rw [hx1]
    exact ⟨mm, mapped_of_agree md a1 ag, a1, hp⟩
  · obtain ⟨hm, hn, -, -⟩ := h.ins x hx
    exact ⟨hm, mapped_of_agree hm hn (agE h hA hi hx), hn, insE_pos hx⟩

omit [AllocModel] in
/-- The task's stack misses the inputs and the outputs. -/
theorem kA (hi : TaskIn famG d s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ q, InRange a n q → famG.ro d q ∨ famG.out d s e q) : Apart (GrindTask.G m1) 2936 a n :=
  apart_of_notIn (by decide) hn fun q hq hk ↦ by
    have hq' : InRange (stackWin 2928 m1) (2928 + 8) q := hq
    exact hi.apart q hq' (hin q hk)

theorem kAI (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) {x : BitVec 64 × Nat}
    (hx : x ∈ frL m ++ insE m) : Apart (GrindTask.G m1) 2936 x.1 x.2 :=
  kA hi (inM h hA hi x hx).2.2.2 fun q hq ↦ .inl ⟨x, by rw [insQ_eq (vals h hA)]; exact hx, hq⟩

/-- The range's slots. -/
theorem outR_eq (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    GrindTask.outR m1 = p + BitVec.ofNat 64 (16 * s) := by
  have hS := same h hA hi hs he
  unfold GrindTask.outR GrindTask.outAt
  rw [hS.out, hS.s]

omit [XHostV] in
theorem slot_in (hA : AtCall D m p d) (hs : s < e) (he : e ≤ nb m) {q : BitVec 64}
    (hq : InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q) : InRange p (16 * nb m) q := by
  have pnw := hA.own.1
  exact hq.widen (by omega) pnw (by omega)

theorem oIn (h : Pre D m) (hA : AtCall D m p d) (he : e ≤ nb m) {q : BitVec 64}
    (hq : InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q) : famG.out d s e q := by
  have hV := vals h hA
  refine ⟨by rw [hV.n]; exact he, ?_⟩
  unfold slotR
  rw [hV.out]
  exact hq

omit [XHostV] in
/-- The range's slots miss what was data memory at the entry. -/
theorem oAp (hA : AtCall D m p d) (hs : s < e) (he : e ≤ nb m) {a : BitVec 64} {n : Nat}
    (hm : Mapped m.dmem a n) (hn : 0 < n) : Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) a n :=
  apart_of_notIn (by omega) hn fun q hq hk ↦ by
    have h1 := fresh_none hA.own (slot_in hA hs he hq)
    have h2 := mapped_in hm hk
    rw [h1] at h2
    exact absurd h2 (by decide)

theorem oMap (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    Mapped m1.dmem (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) ∧
      NoWrap (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := by
  have pnw := hA.own.1
  have a1 : NoWrap (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := pnw.shift (by omega) (by omega)
  have md : Mapped d.dmem (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := hA.own.2.2.1.shift (by omega)
  exact ⟨mapped_of_agree md a1 fun q hq ↦ hi.shared q (.inr (oIn h hA he hq)), a1⟩

theorem kO (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    Apart (GrindTask.G m1) 2936 (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) :=
  kA hi (by omega) fun q hq ↦ .inr (oIn h hA he hq)

theorem oAI (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m)
    {x : BitVec 64 × Nat} (hx : x ∈ frL m ++ insE m) :
    Apart (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) x.1 x.2 :=
  oAp hA hs he (inM h hA hi x hx).1 (inM h hA hi x hx).2.2.2

theorem capsOf_eq (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    GrindTask.capsOf m1 = (GrindTask.G m1, 2936) :: (p + BitVec.ofNat 64 (16 * s), 16 * (e - s)) ::
      (B0 m + BitVec.ofNat 64 24, 8) :: capsE m := by
  have hS := same h hA hi hs he
  unfold GrindTask.capsOf GrindTask.capsT
  rw [outR_eq h hA hi hs he, hS.s, hS.e, hS.r1, hS.p1, hS.bc, hS.wP, hS.lP, hS.fP, hS.bP']
  rfl

/-- The captures' slot misses the captures. -/
theorem r1Ap (h : Pre D m) {x : BitVec 64 × Nat} (hx : x ∈ capsE m) :
    Apart (B0 m + BitVec.ofNat 64 24) 8 x.1 x.2 := by
  have hN := nums h
  have := hN.zR
  have := hN.r8
  have := hN.kN
  have := hN.bN
  have e : (B0 m + BitVec.ofNat 64 24).toNat = (B0 m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  exact (sub h (b := B0 m + BitVec.ofNat 64 24) (n := 8) (by rw [e]; unfold Z at *; omega)
    (by rw [e]; unfold Z at *; omega)).2.2.2 x (mem_caps hx)

theorem caps_pw (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    (GrindTask.capsOf m1).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  rw [capsOf_eq h hA hi hs he]
  have i24 : (B0 m + BitVec.ofNat 64 24, 8) ∈ frL m ++ insE m := List.mem_append.2 (.inl (fr24 m))
  refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
    List.pairwise_cons.2 ⟨fun y hy ↦ r1Ap h hy, h.caps⟩⟩⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact kO h hA hi hs he
    rcases List.mem_cons.1 hy with rfl | hy
    · exact kAI h hA hi i24
    · exact kAI h hA hi (List.mem_append.2 (.inr (mem_caps hy)))
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact oAI h hA hi hs he i24
    · exact oAI h hA hi hs he (List.mem_append.2 (.inr (mem_caps hy)))

theorem caps_map (h : Pre D m) (hA : AtCall D m p d) (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) :
    AllOf (fun x : BitVec 64 × Nat ↦ Mapped m1.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (GrindTask.capsOf m1) := by
  rw [capsOf_eq h hA hi hs he]
  have hk : StackOk m1 2928 := hi.stack
  obtain ⟨k1, k2, k3⟩ := hk
  have kn : NoWrap (GrindTask.G m1) 2936 := by
    unfold NoWrap GrindTask.G
    rw [toNat_below k1]
    omega
  refine allOfL fun y hy ↦ ?_
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨k3, kn⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact oMap h hA hi hs he
  rcases List.mem_cons.1 hy with rfl | hy
  · obtain ⟨-, a, b, -⟩ := inM h hA hi _ (List.mem_append.2 (.inl (fr24 m)))
    exact ⟨a, b⟩
  · obtain ⟨-, a, b, -⟩ := inM h hA hi _ (List.mem_append.2 (.inr (mem_caps hy)))
    exact ⟨a, b⟩

end

end

end X86.Pilot.FoldReduce
