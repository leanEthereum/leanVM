module

public import X86.Pilot.LayoutBuildTurnTab
public import X86.Pilot.LayoutBuildTailKit

/-!
# `cpu::layout::build`: the turns' kit

- `win_in_q`: a column's window in `q` lies inside `q` (`wpos0_add`: `split_stack`'s windows within `carved`).
- `Own.word`: an owned buffer's words through a step whose writes are data memory at the entry, the registry or bytes
  that were not data memory before the step.
- `ColsP.keep`, `OutAt.keep`, `Body.keep`: the columns, the outputs and `Body` through such a step.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The windows inside `q` -/

theorem sum_le {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A term of `wpos0` is at most `wlen0`'s. -/
theorem before_le (nv : Nat → Nat) (c c' : Nat) : (if carvedBefore nv c c' then 2 ^ nv c' else 0) ≤ wlen0 nv c' := by
  unfold carvedBefore wlen0
  by_cases h : nv c' ≤ maxStackedLog
  · simp only [h, ↓reduceIte]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · simp [h]

/-- **`split_stack`'s window of column `c` ends within the carved words.** -/
theorem wpos0_add (nv : Nat → Nat) : ∀ (n c : Nat), c < n → wpos0 nv n c + wlen0 nv c ≤ carved nv n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, h => by
    unfold wpos0 carved
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hc : c < n
    · have ih := wpos0_add nv n c hc
      unfold wpos0 carved at ih
      have := before_le nv c n
      omega
    · have hcn : c = n := by omega
      subst hcn
      have hle := sum_le (l := List.range c) (g := fun c => wlen0 nv c) (fun x _ => before_le nv c x)
      have h0 : (if carvedBefore nv c c then 2 ^ nv c else 0) = 0 := by
        unfold carvedBefore
        simp
      omega

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A spare run of `q_keccak`'s window lies inside `q`. -/
theorem spare_in {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {j : Nat}
    (hj : j < nSpare (nv m) (steps m)) : wpos0 (nv m) (ncol m) 4 + slots * steps m + j * steps m + steps m ≤ qn m := by
  have hcar := h.ck.carve
  have hk4 := h.ck.k4
  have h4 : 4 < ncol m := by rw [h.ck.nc]; decide
  have w4 := wpos0_add (nv m) (ncol m) 4 h4
  have e1 := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hj)
  unfold nSpare at e1
  have e2 := Nat.div_mul_le_self (wlen0 (nv m) 4 - slots * steps m) (steps m)
  rw [Nat.succ_mul] at e1
  omega

omit [XHostV] in
/-- **A window in `q` lies inside `q`.** -/
theorem win_in_q {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {c pos n : Nat}
    (hc : c < ncol m) (hw : winOf m c = .q pos n) : pos + n ≤ qn m := by
  have hcar := h.ck.carve
  have hk4 := h.ck.k4
  have nc := h.ck.nc
  have h4 : 4 < ncol m := by rw [nc]; decide
  have w4 := wpos0_add (nv m) (ncol m) 4 h4
  have wc := wpos0_add (nv m) (ncol m) c hc
  unfold winOf win at hw
  split at hw
  · exact absurd hw (by simp)
  · split at hw
    · rename_i hs
      simp only [Win.q.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact spare_in h (Classical.choose_spec hs).1
    · split at hw
      · simp only [Win.q.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rename_i h4'
        subst h4'
        omega
      · simp only [Win.q.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        omega

/-! ## Buffers through a step -/

omit [XHostV] in
/-- **An owned buffer's word** through a step whose writes are data memory at the entry, the registry or bytes not
data memory before. -/
theorem Own.word {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (pO : Own m d p n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = Option.none) {i : Nat}
    (hi : 8 * i + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 (8 * i)) = word d (p + BitVec.ofNat 64 (8 * i)) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨-, -, pm, pnw, pg, pnone⟩ := pO.2 hn
  refine bufKeep pnw hf (fun a ha hin => ?_) i hi
  rcases hX a ha with h1 | h1 | h1
  · rw [pO.none hin] at h1
    exact absurd h1 (by decide)
  · obtain ⟨j, hj, rfl⟩ := lbOff hin
    exact not_inRange_of_apart pg pnw base_nw hj h1
  · have := mapAt pm hin
    rw [h1] at this
    exact absurd this (by decide)

/-- **The columns through a step** keeping `q`'s and `virt`'s words. -/
theorem ColsP.keep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {done : Nat → Prop}
    {V : Vals} {d d' : DataMem} {B : Bufs} (hc : ColsP done V m d B)
    (hQ : ∀ j < qn m, word d' (B.Q + BitVec.ofNat 64 (8 * j)) = word d (B.Q + BitVec.ofNat 64 (8 * j)))
    (hP : ∀ x < lanes * steps m, word d' (B.P + BitVec.ofNat 64 (8 * x)) = word d (B.P + BitVec.ofNat 64 (8 * x))) :
    ColsP done V m d' B := by
  refine ⟨fun c hc' hd pos n hw i hi => ?_, fun j hj hn => ?_, fun l hl x hx => ?_⟩
  · have := win_in_q h hc' hw
    rw [hQ _ (by omega)]
    exact hc.1 c hc' hd pos n hw i hi
  · rw [hQ j hj]
    exact hc.2.1 j hj hn
  · have hlt : l * steps m + x < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    rw [hP _ hlt]
    exact hc.2.2 l hl x hx

omit [XHostV] [AllocModel] in
/-- **The outputs through a step** keeping the outputs' words. -/
theorem OutAt.keep {V : Vals} {m : MachineData} {d d' : DataMem} {O : BitVec 64} (hO : OutAt V m d O)
    (hk : ∀ i, 8 * i + 8 ≤ 200 * nrows m →
      word d' (O + BitVec.ofNat 64 (8 * i)) = word d (O + BitVec.ofNat 64 (8 * i))) :
    OutAt V m d' O := fun x hx l hl => by
  rw [show 200 * x + 8 * l = 8 * (25 * x + l) by omega, hk _ (by unfold lanes at hl; omega),
    ← show 200 * x + 8 * l = 8 * (25 * x + l) by omega]
  exact hO x hx l hl

/-- The writes of a step `Body` survives. -/
def BodyX (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none

/-- A buffer of `B.list` owned. -/
theorem Body.own' {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {d : MachineData} (hb : Body D V m B d)
    {p : BitVec 64} {n : Nat} (hp : (p, n) ∈ B.list m) : Own m d.dmem p n := hb.own (p, n) hp

/-- **`Body` through a step** whose writes `X` it survives, the frame's caller words, the registry at its buffers
and `Keep` given. -/
theorem Body.keep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d d' : MachineData} (hb : Body D V m B d) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : BodyX m d.dmem X)
    (hl : ∀ b ∈ B.list m, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1) (kp : Keep D m d'.dmem) :
    Body D V m B d' := by
  have nc := h.ck.nc
  have gO := hb.own' (p := B.G) (n := 8 * gpn m) (by simp [Bufs.list])
  have wO := hb.own' (p := B.Wp) (n := 16 * ncol m) (by simp [Bufs.list])
  have iO := hb.own' (p := B.I) (n := 200 * nrows m) (by simp [Bufs.list])
  refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b hb') hkd, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => iO.word hf hX hi, kp, hb.pc⟩
  · rw [gO.word hf hX (i := i) (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wO.word hf hX (i := 2 * c) (by omega)
    have e8 := wO.word hf hX (i := 2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

end

end

end X86.Pilot.LayoutBuild
