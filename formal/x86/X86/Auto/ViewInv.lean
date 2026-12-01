module

public import X86.Auto.ViewAt
public import X86.Pilot.Amb
public import X86.Pilot.DispatchView

/-!
# Views as a cut's invariant

`Views d0 d own ro B`: what a cut carries instead of per-block `Blk`/`Rg`/`agreeW` facts. The cells `own` (frame
pieces, the callees' window, the caller's `&mut` cells) and the blocks `B` the function made are separated from the
read-only cells `ro` (`Sep`), the registry is the entry's but for `B` (`Live`), the read-only cells hold their entry
bytes, every block was not data memory at the entry and had no registry entry there.

A step changes them by one rule: a leaf's or a callee's `Eff` (`Views.leaf`), a callee's fresh block
(`Views.call`), a freed block (`Views.free`); each gives every cell the change misses unchanged (`SameOn`). The pool's
statics (`NUM_THREADS`, `IN_TASK`) are read-only cells (`Sep.addRo`), so a callee's `Amb` comes from the views
(`ambV`).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot
open X86.End (numThreadsAddr inTaskAddr stackWin numThreads)

@[expose] public section

theorem none_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

section
variable [AllocModel] {d0 d d' : DataMem} {own ro B F : List Rng}

/-- **A cut's memory**: the cells and blocks separated, the registry the entry's but for the blocks, the read-only
cells as at the entry, the blocks new (not data memory, no entry, nonempty). -/
structure Views (d0 d : DataMem) (own ro B : List Rng) : Prop where
  sep : Sep d (own ++ B) ro
  rg : Live (live d0) d B
  ro : ∀ c ∈ ro, SameOn d0 d c
  kept : Kept d0 d
  fresh : ∀ b ∈ B, ∀ a, In b a → d0.get? a = none
  was : ∀ b ∈ B, live d0 b.1 = none
  pos : ∀ b ∈ B, 0 < b.2

theorem Views.init (h : Sep d own ro) : Views d d own ro [] where
  sep := by rw [List.append_nil]; exact h
  rg := ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  ro := fun _ _ _ _ => rfl
  kept := fun _ h => h
  fresh := fun _ h => by cases h
  was := fun _ h => by cases h
  pos := fun _ h => by cases h

/-- A block of the views: fresh since the entry. -/
theorem Views.freshB (h : Views d0 d own ro B) {b : Rng} (hb : b ∈ B) : Fresh d0 d b.1 b.2 := by
  have hc : b ∈ own ++ B ++ ro := List.mem_append_left _ (List.mem_append_right _ hb)
  exact ⟨h.sep.nw b hc, fun i hi => h.fresh b hb _ (DispatchKit.inRange_self (h.sep.nw b hc) hi), h.sep.map b hc,
    h.sep.reg b hc⟩

/-- A block live with its size. -/
theorem Views.lv (h : Views d0 d own ro B) {b : Rng} (hb : b ∈ B) : live d b.1 = some b.2 := h.rg.blk b hb

/-- **Every cell a change misses** (`F` inside the owned cells `I`, the registry, bytes not data memory): unchanged. -/
theorem Sep.sameOn (h : Sep d own ro) {I : List Nat} (hF : All2 (WIn own) I F)
    (hs : SameOutside d d' fun a => (∃ c ∈ F, In c a) ∨ InRange base size a ∨ d.get? a = none) :
    ∀ j c, (own ++ ro)[j]? = some c → j ∉ I → SameOn d d' c := fun j c hc hj a ha => by
  have hm := List.mem_of_getElem? hc
  refine hs a fun hx => ?_
  rcases hx with ⟨c'', hc'', ha''⟩ | hx | hx
  · obtain ⟨i, hi, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hc''
    have hXn := h.nw X (mem_own hX)
    exact not_in_ap (h.ap_idx hX hc fun e => hj (e ▸ hi)) hXn (h.nw c hm) (in_wi hw hXn ha'') ha
  · exact not_in_apart (h.nw c hm) base_nw (h.reg c hm) ha hx
  · have := mapped_at (h.map c hm) (h.nw c hm) ha
    rw [hx] at this
    cases this

omit [AllocModel] in
theorem getElem_own {i : Nat} {c : Rng} (h : (own ++ B)[i]? = some c) : (own ++ B ++ ro)[i]? = some c :=
  List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1 ▸ h

/-- **A leaf's or a non-allocating callee's change** inside owned cells `I`, apart from the registry. -/
theorem Views.leaf (hV : Views d0 d own ro B) (he : Eff d d' F) (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a)
    {I : List Nat} (hF : All2 (WIn (own ++ B)) I F) :
    Views d0 d' own ro B ∧ ∀ i c, (own ++ B)[i]? = some c → i ∉ I → SameOn d d' c := by
  obtain ⟨hS, hk, hr⟩ := hV.sep.frame he hF
  exact ⟨⟨hS, hV.rg.leaf hs (hV.sep.foot hF), fun c hc => (hV.ro c hc).trans (hr c hc), hV.kept.trans he.kept,
    hV.fresh, hV.was, hV.pos⟩, hk⟩

/-- **A callee's change** inside owned cells `I`, with a fresh block `(p, n)` added to the registry. -/
theorem Views.call (hV : Views d0 d own ro B) (he : Eff d d' F) {I : List Nat} (hF : All2 (WIn (own ++ B)) I F)
    {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) (ha : Adds d d' p n) (hn : 0 < n) :
    Views d0 d' own ro (B ++ [(p, n)]) ∧ ∀ i c, (own ++ B)[i]? = some c → i ∉ I → SameOn d d' c := by
  obtain ⟨hS, hk, hr⟩ := hV.sep.frame he hF
  have hp : p ∉ B.map Prod.fst := fun hp => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    have := hV.rg.blk b hb
    rw [ha.was] at this
    cases this
  refine ⟨⟨by rw [← List.append_assoc]; exact hV.sep.fresh hS hf, hV.rg.adds ha,
    fun c hc => (hV.ro c hc).trans (hr c hc), hV.kept.trans he.kept, fun b hb a h' => ?_, fun b hb => ?_,
    fun b hb => ?_⟩, hk⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact hV.fresh b hb a h'
    · rw [List.mem_singleton.mp hb] at h'
      exact none_kept hV.kept (fresh_none hf.1 hf.2.1 h')
  · rcases List.mem_append.mp hb with hb | hb
    · exact hV.was b hb
    · rw [List.mem_singleton.mp hb]
      show live d0 p = none
      rw [← hV.rg.rest p hp]
      exact ha.was
  · rcases List.mem_append.mp hb with hb | hb
    · exact hV.pos b hb
    · rw [List.mem_singleton.mp hb]
      exact hn

/-- A cell dropped from the owned ones; the others' bytes kept as data memory outside it. -/
theorem Sep.dropKept {o1 o2 : List Rng} {x : Rng} (h : Sep d (o1 ++ x :: o2) ro)
    (hk : ∀ a, ¬ In x a → (d.get? a).isSome → (d'.get? a).isSome) : Sep d' (o1 ++ o2) ro := by
  have hsub : ∀ c ∈ o1 ++ o2 ++ ro, c ∈ o1 ++ x :: o2 ++ ro := fun c hc => by
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inr h))
    · exact .inr h
  have hpw := h.pw
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨p1, ⟨p2, p3⟩, p4⟩ := hpw
  have hx : ∀ c ∈ o1 ++ o2 ++ ro, Ap c x := fun c hc => by
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact p4 c hc x (List.mem_cons_self ..)
    · exact ap_symm (p2 c hc)
    · exact ap_symm (h.ro x (by simp) c hc)
  have hxn := h.nw x (by simp)
  refine ⟨fun c hc i hi => hk _ (fun h' => ?_) (h.map c (hsub c hc) i hi), fun c hc => h.nw c (hsub c hc),
    fun c hc => h.reg c (hsub c hc), List.pairwise_append.mpr ⟨p1, p3, fun a ha b hb => p4 a ha b
      (List.mem_cons_of_mem _ hb)⟩, fun a ha b hb => h.ro a (by
        simp only [List.mem_append, List.mem_cons] at ha ⊢
        rcases ha with h | h
        · exact .inl h
        · exact .inr (.inr h)) b hb⟩
  have hcn := h.nw c (hsub c hc)
  exact not_in_ap (hx c hc) hcn hxn (DispatchKit.inRange_self hcn hi) h'

/-- **A freed block** `(x, n)` (`B1 ++ (x, n) :: B2`): its bytes and entry gone, every other entry kept, every other
byte outside it, the registry and `F` (inside owned cells `I`) unchanged, data memory outside it kept. -/
theorem Views.free {B1 B2 : List Rng} {x : BitVec 64} {n : Nat} (hV : Views d0 d own ro (B1 ++ (x, n) :: B2))
    {I : List Nat} (hF : All2 (WIn (own ++ B1 ++ (x, n) :: B2)) I F)
    (hs : SameOutside d d' fun a => In (x, n) a ∨ InRange base size a ∨ ∃ c ∈ F, In c a)
    (hk : ∀ a, ¬ In (x, n) a → (d.get? a).isSome → (d'.get? a).isSome) (hlx : live d' x = none)
    (hkeep : ∀ q, q ≠ x → live d' q = live d q) :
    Views d0 d' own ro (B1 ++ B2) ∧
      ∀ i c, (own ++ B1 ++ (x, n) :: B2)[i]? = some c → i ∉ (own.length + B1.length) :: I → SameOn d d' c := by
  have hS : Sep d (own ++ B1 ++ (x, n) :: B2) ro := by rw [List.append_assoc]; exact hV.sep
  have hxi : (own ++ B1 ++ (x, n) :: B2)[own.length + B1.length]? = some (x, n) := by
    rw [List.getElem?_append_right (by simp), List.length_append, Nat.sub_self]
    rfl
  have hsame := hS.sameOn (F := (x, n) :: F) (.cons ⟨_, hxi, wi_refl _⟩ hF) (hs.mono fun a h => by
    rcases h with h | h | ⟨c, hc, h⟩
    · exact .inl ⟨_, List.mem_cons_self .., h⟩
    · exact .inr (.inl h)
    · exact .inl ⟨c, List.mem_cons_of_mem _ hc, h⟩)
  have hmB : ∀ b ∈ B1 ++ B2, b ∈ B1 ++ (x, n) :: B2 := fun b hb => by
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with h | h
    · exact .inl h
    · exact .inr (.inr h)
  have hxB : (x, n) ∈ B1 ++ (x, n) :: B2 := by simp
  have hne : ∀ b ∈ B1 ++ B2, b.1 ≠ x := fun b hb e => by
    have hpw := hV.sep.pw
    rw [List.pairwise_append] at hpw
    have hb' := hpw.2.1
    rw [List.pairwise_append, List.pairwise_cons] at hb'
    have hap : Ap b (x, n) := by
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hb'.2.2 b hb _ (List.mem_cons_self ..)
      · exact ap_symm (hb'.2.1.1 b hb)
    have h1 := hV.pos b (hmB b hb)
    have h2 := hV.pos _ hxB
    have := hap.apart h1 h2
    unfold Apart at this
    dsimp only at this h2
    rw [e] at this
    omega
  refine ⟨⟨by rw [← List.append_assoc]; exact hS.dropKept hk, ⟨fun b hb => by
      rw [hkeep _ (hne b hb)]; exact hV.rg.blk b (hmB b hb), fun p hp => ?_⟩,
    fun c hc => (hV.ro c hc).trans ?_, fun a ha => ?_, fun b hb => hV.fresh b (hmB b hb),
    fun b hb => hV.was b (hmB b hb), fun b hb => hV.pos b (hmB b hb)⟩, fun i c hc hi => hsame i c (getElem_own hc) hi⟩
  · by_cases hpx : p = x
    · rw [hpx, hlx, hV.was _ hxB]
    · rw [hkeep p hpx]
      refine hV.rg.rest p fun hm => hp ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · exact List.mem_map_of_mem (List.mem_append_left _ hb)
      · exact absurd (by rw [hb]) hpx
      · exact List.mem_map_of_mem (List.mem_append_right _ hb)
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    refine hsame ((own ++ B1 ++ (x, n) :: B2).length + j) c ?_ fun hI => ?_
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, e]
    · rcases List.mem_cons.mp hI with hI | hI
      · simp only [List.length_append, List.length_cons] at hI; omega
      · obtain ⟨_, _, ⟨X, hX, _⟩⟩ := forall₂_mem_left hF hI
        have := (List.getElem?_eq_some_iff.mp hX).1
        omega
  · by_cases hx : In (x, n) a
    · rw [hV.fresh _ hxB a hx] at ha
      cases ha
    · exact hk a hx (hV.kept a ha)

/-- Fewer read-only cells. -/
theorem Sep.subRo (h : Sep d own ro) {ro' : List Rng} (hs : ∀ c ∈ ro', c ∈ ro) : Sep d own ro' := by
  have hm : ∀ c ∈ own ++ ro', c ∈ own ++ ro := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (hs c hc)
  exact ⟨fun c hc => h.map c (hm c hc), fun c hc => h.nw c (hm c hc), fun c hc => h.reg c (hm c hc), h.pw,
    fun x hx y hy => h.ro x hx y (hs y hy)⟩

omit [AllocModel] in
/-- Two changes' unchanged cells: those both miss. -/
theorem sameTwo {L : List Rng} {d1 d2 d3 : DataMem} {I1 I2 : List Nat}
    (h1 : ∀ i c, L[i]? = some c → i ∉ I1 → SameOn d1 d2 c) (h2 : ∀ i c, L[i]? = some c → i ∉ I2 → SameOn d2 d3 c) :
    ∀ i c, L[i]? = some c → i ∉ I1 → i ∉ I2 → SameOn d1 d3 c :=
  fun i c hc a b => (h1 i c hc a).trans (h2 i c hc b)

/-! ## Read-only cells added, the pool's statics -/

/-- A read-only cell joins: data memory, not wrapping, apart from the registry and every owned cell. -/
theorem Sep.addRo (h : Sep d own ro) {x : Rng} (hm : Mapped d x.1 x.2) (hn : NoWrap x.1 x.2)
    (hg : Apart x.1 x.2 base size) (hx : ∀ c ∈ own, Ap c x) : Sep d own (ro ++ [x]) := by
  have hc : ∀ c ∈ own ++ (ro ++ [x]), c ∈ own ++ ro ∨ c = x := fun c hc => by
    simp only [List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  refine ⟨fun c h' => ?_, fun c h' => ?_, fun c h' => ?_, h.pw, fun c h' y hy => ?_⟩
  · rcases hc c h' with h' | rfl
    · exact h.map c h'
    · exact hm
  · rcases hc c h' with h' | rfl
    · exact h.nw c h'
    · exact hn
  · rcases hc c h' with h' | rfl
    · exact h.reg c h'
    · exact hg
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.ro c h' y hy
    · rw [List.mem_singleton.mp hy]
      exact hx c h'

omit [AllocModel] in
/-- A byte outside a cell: the cell and the byte's one-byte cell apart. -/
theorem ap_one {c : Rng} (hn : NoWrap c.1 c.2) {a : BitVec 64} (h : ¬ In c a) : Ap c (a, 1) := by
  refine .inr (.inr ?_)
  unfold Apart
  have := a.isLt
  unfold NoWrap at hn
  rw [In, inRange_iff hn] at h
  dsimp only
  omega

omit [AllocModel] in
/-- A one-byte cell's byte. -/
theorem in_one (a : BitVec 64) : In (a, 1) a := by
  show (a - a).toNat < 1
  rw [BitVec.sub_self]
  decide

omit [AllocModel] in
theorem mapped_one {a : BitVec 64} {v : UInt8} (h : d.get? a = some v) : Mapped d a 1 := fun i hi => by
  rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]
  rfl

omit [AllocModel] in
theorem nowrap_one (a : BitVec 64) : NoWrap a 1 := by
  have := a.isLt
  unfold NoWrap
  omega

/-- A byte of a read-only one-byte cell is in no owned cell. -/
theorem Sep.notIn (h : Sep d own ro) {a : BitVec 64} (ha : (a, 1) ∈ ro) {c : Rng} (hc : c ∈ own) : ¬ In c a :=
  fun h' => not_in_ap (h.ro c hc _ ha) (h.nw c (List.mem_append_left _ hc))
    (h.nw _ (List.mem_append_right _ ha)) h' (in_one a)

end

section
variable [Labels] [AllocModel] {d : DataMem} {own ro B : List Rng}

/-- The pool's statics as read-only cells: `NUM_THREADS`, `IN_TASK`. -/
def statics (m : MachineData) : List Rng := [(numThreadsAddr, 8), (inTaskAddr m, 1)]

omit [AllocModel] in
theorem statics_nt (m : MachineData) : (numThreadsAddr, 8) ∈ statics m := List.mem_cons_self ..

omit [AllocModel] in
theorem statics_it (m : MachineData) : (inTaskAddr m, 1) ∈ statics m :=
  List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **The statics join the read-only cells** at the entry: `Amb` says them apart from the window, the registry. -/
theorem Sep.withStatics {K : Nat} {m : MachineData} (h : Sep m.dmem own ro) (ha : Amb K m)
    (h1 : ∀ c ∈ own, Ap c (numThreadsAddr, 8)) (h2 : ∀ c ∈ own, ¬ In c (inTaskAddr m)) :
    Sep m.dmem own (ro ++ statics m) := by
  have e : ro ++ statics m = ro ++ [(numThreadsAddr, 8)] ++ [(inTaskAddr m, 1)] := by simp [statics]
  rw [e]
  refine (h.addRo ha.num ha.numNw ha.numReg h1).addRo (mapped_one ha.inTask) (nowrap_one _) ?_
    fun c hc => ap_one (h.nw c (List.mem_append_left _ hc)) (h2 c hc)
  have := (inTaskAddr m).isLt
  have hb := base_nw (self := ‹AllocModel›)
  have hi := ha.inTaskReg
  unfold NoWrap at hb
  rw [inRange_iff hb] at hi
  show Apart (inTaskAddr m) 1 base size
  unfold Apart
  omega

/-- **`Amb` at a callee's entry `d` from the views**: the statics read-only since the entry, the callee's window an
owned cell of its own separated cells, whose read-only cells hold the statics. -/
theorem ambV {K K' : Nat} {m d : MachineData} (ha : Amb K m) (hfs : d.regs.fsBase = m.regs.fsBase)
    (hV : Views m.dmem d.dmem own ro B) {own' ro' : List Rng} (hS : Sep d.dmem own' ro')
    (h1 : (numThreadsAddr, 8) ∈ ro := by simp [statics]) (h2 : (inTaskAddr m, 1) ∈ ro := by simp [statics])
    (hw : (stackWin K' d, K' + 8) ∈ own' := by first | exact List.mem_cons_self .. | simp)
    (h1' : (numThreadsAddr, 8) ∈ ro' := by simp [statics]) (h2' : (inTaskAddr d, 1) ∈ ro' := by simp [statics]) :
    Amb K' d := by
  have hia : inTaskAddr d = inTaskAddr m := by simp only [inTaskAddr, hfs]
  have hn := hV.ro _ h1
  have hi := hV.ro _ h2
  have hnum : ∀ i < 8, d.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) := fun i hi' => hn _ (DispatchKit.inRange_self ha.numNw hi')
  have hlv : ∀ q n, live d.dmem q = some n → live m.dmem q = some n ∨ ∀ p, InRange q n p → m.dmem.get? p = none :=
    fun q n hq => hV.rg.amb (fun b hb p hp => hV.fresh b hb p hp) hq
  refine ⟨by unfold numThreads; rw [word_congr hnum]; exact ha.single, by rw [hia, hi _ (in_one _)]; exact ha.inTask,
    fun i hi' => by rw [hnum i hi']; exact ha.num i hi', ha.numNw, by rw [hia]; exact ha.numInTask,
    hS.apart_ro hw h1' (by dsimp only; omega) (by dsimp only; omega), fun h' => hS.notIn h2' hw h', ha.numReg,
    by rw [hia]; exact ha.inTaskReg, fun q n hq i hi' hr => ?_, fun q n hq hr => ?_, by rw [hia]; exact ha.inTaskImg⟩
  · rcases hlv q n hq with h' | h'
    · exact ha.numLive q n h' i hi' hr
    · have := ha.num i hi'
      rw [h' _ hr] at this
      exact absurd this (by decide)
  · rw [hia] at hr
    rcases hlv q n hq with h' | h'
    · exact ha.inTaskLive q n h' hr
    · have := ha.inTask
      rw [h' _ hr] at this
      cases this

end

/-! ## The call window -/

/-- **A callee's window** (`K'` bytes below the call's RSP and its return slot) inside the caller's window cell
`(x, n + 8)`, the call's RSP `n` bytes above `x`. -/
theorem wi_win {x r : BitVec 64} {n K' : Nat} (hr : r.toNat = x.toNat + n) (hK : K' ≤ n) :
    Wi (r - BitVec.ofNat 64 K', K' + 8) (x, n + 8) := by
  have e : (r - BitVec.ofNat 64 K').toNat = r.toNat - K' := toNat_below (by omega)
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The same window without its return slot. -/
theorem wi_win0 {x r : BitVec 64} {n K' : Nat} (hr : r.toNat = x.toNat + n) (hK : K' ≤ n) :
    Wi (r - BitVec.ofNat 64 K', K') (x, n + 8) := by
  have := wi_win hr hK
  exact ⟨this.1, by have := this.2; dsimp only at this ⊢; omega⟩

end

end X86.Auto.V
