module

public import X86.Pilot.STEApp5
public import X86.Pilot.STEStr2
public import X86.Pilot.STEDefs
public import X86.Pilot.STKAt

/-!
# `Hints::extend`: the hints between the steps

`HSx H O d`: at `d` the hints at RDI hold `H`, at `o` hold `O`, `o`'s header as at the entry, both headers and block
lists and the window separated, every block's byte an old block's or not data memory, every byte outside the frame
`Xm` as at the entry, data memory outside the old blocks kept. `frm_trans`: those frame facts through a step whose new
blocks are the previous ones' or fresh; `hsx_win`: through writes into the window; `hsx_init`, `post_of`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- The bytes `Hints::extend` may change. -/
def Xm (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 24 q ∨ InRange o 24 q ∨ InAny (oldBlks o hs os m) q ∨ InRange base size q ∨
    InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none

/-- **The hints between the steps.** -/
structure HSx (m : MachineData) (H O : List Strm) (d : DataMem) : Prop where
  self : HintsAt d (selfOf m) H
  oth : HintsAt d o O
  oh : KB m.dmem d o 24
  sep : Sep ((selfOf m, 24) :: (o, 24) :: hBlksOf d (selfOf m) H ++ hBlksOf d o O ++ [(W K m, stack + K + 8)])
  new : ∀ r ∈ hBlksOf d (selfOf m) H ++ hBlksOf d o O, ∀ u < r.2,
    InAny (oldBlks o hs os m) (r.1 + BitVec.ofNat 64 u) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 u) = none
  so : SameOutside m.dmem d (Xm K o hs os m)
  ko : KeptOut m.dmem d (InAny (oldBlks o hs os m))

variable {K o hs os}

/-- **The frame through a step**: its new blocks the previous ones' or not data memory, its writes in the frame, the
previous blocks or bytes not data memory, data memory outside the previous blocks kept. -/
theorem frm_trans {m : MachineData} {d d' : DataMem} {L L' : List (BitVec 64 × Nat)} {Y : BitVec 64 → Prop}
    (new : ∀ r ∈ L, ∀ u < r.2,
      InAny (oldBlks o hs os m) (r.1 + BitVec.ofNat 64 u) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 u) = none)
    (so : SameOutside m.dmem d (Xm K o hs os m)) (ko : KeptOut m.dmem d (InAny (oldBlks o hs os m)))
    (new' : ∀ r ∈ L', ∀ u < r.2, InAny L (r.1 + BitVec.ofNat 64 u) ∨ d.get? (r.1 + BitVec.ofNat 64 u) = none)
    (so' : SameOutside d d' Y) (hY : ∀ q, Y q → Xm K o hs os m q ∨ InAny L q ∨ d.get? q = none)
    (ko' : KeptOut d d' (InAny L)) :
    (∀ r ∈ L', ∀ u < r.2,
      InAny (oldBlks o hs os m) (r.1 + BitVec.ofNat 64 u) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 u) = none) ∧
      SameOutside m.dmem d' (Xm K o hs os m) ∧ KeptOut m.dmem d' (InAny (oldBlks o hs os m)) := by
  have a1 : ∀ q, InAny L q → InAny (oldBlks o hs os m) q ∨ m.dmem.get? q = none := fun q ⟨r, hr, hin⟩ => by
    obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange hin
    exact new r hr u hu
  have a2 : ∀ q, d.get? q = none → InAny (oldBlks o hs os m) q ∨ m.dmem.get? q = none := fun q hq => by
    by_cases ho : InAny (oldBlks o hs os m) q
    · exact .inl ho
    · refine .inr ?_
      rcases e : m.dmem.get? q with _ | x
      · rfl
      · have := ko q ho (by rw [e]; rfl)
        rw [hq] at this
        exact absurd this (by decide)
  have xo : ∀ q, ¬Xm K o hs os m q → ¬InAny (oldBlks o hs os m) q ∧ m.dmem.get? q ≠ none := fun q hq =>
    ⟨fun h => hq (.inr (.inr (.inl h))), fun h => hq (.inr (.inr (.inr (.inr (.inr h)))))⟩
  refine ⟨fun r hr u hu => ?_, fun q hq => ?_, fun q hq hs' => ?_⟩
  · rcases new' r hr u hu with h | h
    · exact a1 _ h
    · exact a2 _ h
  · obtain ⟨h1, h2⟩ := xo q hq
    have nL : ¬InAny L q := fun h => (a1 q h).elim h1 h2
    have nd : d.get? q ≠ none := fun h => (a2 q h).elim h1 h2
    rw [so' q fun h => (hY q h).elim hq fun h => h.elim nL nd, so q hq]
  · have hd := ko q hq hs'
    refine ko' q (fun h => ?_) hd
    rcases a1 q h with h' | h'
    · exact hq h'
    · rw [h'] at hs'
      exact absurd hs' (by decide)

/-- What `Pre` separates, as `Apart` facts. -/
structure Far (m : MachineData) : Prop where
  sW : Apart (selfOf m) 24 (W K m) (stack + K + 8)
  oW : Apart o 24 (W K m) (stack + K + 8)
  sG : Apart (selfOf m) 24 base size
  oG : Apart o 24 base size
  so : Apart (selfOf m) 24 o 24

theorem Pre.far (hsz : 0 < size) {m : MachineData} (h : Pre K o hs os m) : Far (K := K) (o := o) m := by
  have sep := h.sep
  have k8 : stack + K + 8 ≠ 0 := by omega
  have s0 : size ≠ 0 := by omega
  refine ⟨sep_two (a := (selfOf m, 24)) (b := (W K m, stack + K + 8)) sep ?_ (by simp) k8,
    sep_two (a := (o, 24)) (b := (W K m, stack + K + 8)) sep ?_ (by simp) k8,
    sep_two (a := (selfOf m, 24)) (b := (base, size)) sep ?_ (by simp) s0,
    sep_two (a := (o, 24)) (b := (base, size)) sep ?_ (by simp) s0,
    sep_two (a := (selfOf m, 24)) (b := (o, 24)) sep ?_ (by simp) (by simp)⟩
  · exact (List.singleton_sublist.mpr (by simp)).cons_cons _
  · exact ((List.singleton_sublist.mpr (by simp)).cons_cons _).cons _
  · exact (List.singleton_sublist.mpr (by simp)).cons_cons _
  · exact ((List.singleton_sublist.mpr (by simp)).cons_cons _).cons _
  · exact (List.singleton_sublist.mpr (by simp)).cons_cons _

section
variable {m : MachineData} {H O : List Strm} {d d' : DataMem}

omit [AllocModel] in
/-- The separation of the steps' list. -/
theorem sepx {a b w : BitVec 64 × Nat} {L1 L2 : List (BitVec 64 × Nat)} (h : Sep (a :: b :: L1 ++ L2 ++ [w])) :
    SR a b ∧ SR a w ∧ SR b w ∧ Sep (L1 ++ L2) ∧ ∀ r ∈ L1 ++ L2, SR a r ∧ SR b r ∧ SR r w := by
  have h' : Sep (a :: b :: ((L1 ++ L2) ++ [w])) := h
  obtain ⟨ha, h1⟩ := sep_cons.mp h'
  obtain ⟨hb, h2⟩ := sep_cons.mp h1
  obtain ⟨hL, -, hLw⟩ := List.pairwise_append.mp h2
  have wm : w ∈ (L1 ++ L2) ++ [w] := List.mem_append_right _ (List.mem_singleton_self _)
  exact ⟨ha b List.mem_cons_self, ha w (List.mem_cons_of_mem _ wm), hb w wm, hL, fun r hr =>
    ⟨ha r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)), hb r (List.mem_append_left _ hr),
      hLw r hr w (List.mem_singleton_self _)⟩⟩

theorem hsx_bk {H O : List Strm} {d : DataMem} (hx : HSx K o hs os m H O d)
    {r : BitVec 64 × Nat} (hr : r ∈ hBlksOf d (selfOf m) H ++ hBlksOf d o O) :
    (r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size) ∧ SR r (W K m, stack + K + 8) ∧
      SR r (selfOf m, 24) ∧ SR r (o, 24) := by
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  obtain ⟨a1, a2, a3⟩ := h5 r hr
  refine ⟨fun h0 => ?_, a3, a1.symm, a2.symm⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact blks_own hx.self r hr h0
  · exact blks_own hx.oth r hr h0

/-- **Through writes into the window.** -/
theorem hsx_win (hsz : 0 < size) (hp : Pre K o hs os m) (hx : HSx K o hs os m H O d)
    (hso : SameOutside d d' (InRange (W K m) (stack + K))) (hk : Kept d d') : HSx K o hs os m H O d' := by
  have F := hp.far hsz
  have wN := hp.stk.wNw
  have wN' : NoWrap (W K m) (stack + K) := wN.mono (by omega)
  have out : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W K m) (stack + K + 8) → KB d d' a n :=
    fun hN hA u hu => hso _ (not_inRange_of_apart (hA.mono (Nat.le_refl _) (by omega)) hN wN' hu)
  have hl : ∀ a, live d' a = live d a := fun a => by
    rw [live_congr fun i hi => hso _ (not_inRange_of_apart (hp.stk.wG.symm.mono (Nat.le_refl _)
      (by omega)) base_nw wN' hi)]
  have bk : ∀ r ∈ hBlksOf d (selfOf m) H ++ hBlksOf d o O, BK d d' r := fun r hr h0 => by
    obtain ⟨hr1, hr2, -, -⟩ := hsx_bk hx hr
    obtain ⟨-, rN, -⟩ := hr1 h0
    exact ⟨out rN (hr2 h0 (by omega)), hl r.1⟩
  have hs1 := hx.sep
  obtain ⟨-, -, -, hL, -⟩ := sepx hs1
  obtain ⟨HS, BS⟩ := hints_keep hx.self (sep_sub (List.sublist_append_left _ _) hL) (out hp.hMap.2 F.sW)
    fun r hr => bk r (List.mem_append_left _ hr)
  obtain ⟨HO, BO⟩ := hints_keep hx.oth (sep_sub (List.sublist_append_right _ _) hL) (out hp.oMap.2 F.oW)
    fun r hr => bk r (List.mem_append_right _ hr)
  refine ⟨HS, HO, fun u hu => (out hp.oMap.2 F.oW u hu).trans (hx.oh u hu), by rw [BS, BO]; exact hs1,
    by rw [BS, BO]; exact hx.new, fun q hq => ?_, hx.ko.trans hk⟩
  rw [hso q fun h => hq (.inr (.inr (.inr (.inr (.inl h))))), hx.so q hq]

/-- **At the entry.** -/
theorem hsx_init (h : Pre K o hs os m) : HSx K o hs os m hs os m.dmem := by
  refine ⟨h.self, h.other, fun _ _ => rfl, sep_sub ?_ h.sep, fun r hr u hu => .inl ⟨r, hr, inRange_self hu⟩,
    fun _ _ => rfl, fun _ _ h => h⟩
  simp only [List.cons_append, List.append_assoc]
  exact (((List.Sublist.refl _).append ((List.Sublist.refl _).append
    (List.singleton_sublist.mpr (by simp)))).cons_cons _).cons_cons _

/-- **The postcondition** from the hints at the end. -/
theorem post_of {m' : MachineData} (hx : HSx K o hs os m (hExt hs os) (hEmpty os) m'.dmem)
    (hcs : ∀ r, calleeSaved r = true → reg m' r = reg m r) (hdf : m'.df = m.df) : Post K o hs os m m' :=
  ⟨hx.self, hx.oth, sep_sub (by simp only [List.cons_append, List.append_assoc]; exact
    (((List.Sublist.refl _).append (List.sublist_append_left _ _)).cons_cons _).cons_cons _) hx.sep,
    hx.new, hx.so, hcs, hx.ko, hdf⟩

end

end

end X86.Pilot.STE
