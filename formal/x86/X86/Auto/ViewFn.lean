module

public import X86.Auto.RulesE
public import X86.Auto.ViewVec
public import X86.Auto.ViewEntry
public meta import Lean.Elab.Tactic

/-!
# A function's entry heap ranges and its writes, as views cells

- `At2H.entryH`: the entry cut with its heap ranges, each an owned cell of the entry's views (after the frame and the
  caller's regions): no `At2H.addHeap` and no apartness by hand. `Sep.toOwn` makes a read-only cell owned (one
  read-only cell: nothing to show).
- A function's writes are a list of cells `F` (`SameOutside d0 d fun a => ∃ c ∈ F, In c a`, `PostN`'s form):
  `wrOkR`/`At2H.leafCells` (a leaf writing the frame below the return slot and bytes `[lo, hi)` of regions
  `(r, lo, hi)` changes only the cells `(fb, fsz) :: cellsOf A g R`, decided; `At2H.leafFr` the frame only),
  `SameOutside.cells` (such a change after one inside `F`, each new cell inside one of `F`), `Sep.keepOut` (every
  other cell of a `Sep` kept, at any memory: apartness is positional), `sameOn_ap`.
- `VecV.ret`/`VecV.ofHdr`: a vector at the return (capacity and pointer as at the entry, the length word written, the
  items read off the final memory); `At2H.leafWord`: a word a leaf stored, as its symbolic value.
- `cut_to [c => (t), …]`: a step's leaves at several cuts, each by its target's arm.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit

@[expose] public section

/-- The cells of regions' byte ranges `(r, lo, hi)`. -/
def cellsOf (A : Cut2H) (g : Nat → BitVec 64) (R : List (Nat × Nat × Nat)) : List Rng :=
  R.filterMap fun p => (A.rs[p.1]?).map fun q => (g q.1 + BitVec.ofNat 64 p.2.1, p.2.2 - p.2.1)

/-- A leaf's writes: the frame below the return slot (region 0, `fsz` bytes), or bytes `[lo, hi)` of a region
`(r, lo, hi)` of `R`. -/
def wrOkR (fsz : Nat) (R : List (Nat × Nat × Nat)) (S : SState) : Bool :=
  (limOf S).all fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
    R.any fun p => q.1 == p.1 && decide (p.2.1 ≤ q.2.1) && decide (q.2.2 ≤ p.2.2)

section
variable [AllocModel] {d0 d d' : DataMem} {own ro : List Rng}

/-- The first owned cells of a `Sep`. -/
theorem Sep.pre {E H : List Rng} (h : Sep d (E ++ H) ro) : Sep d E [] :=
  ⟨fun c hc => h.map c (by simp only [List.append_nil] at hc; simp [hc]),
    fun c hc => h.nw c (by simp only [List.append_nil] at hc; simp [hc]),
    fun c hc => h.reg c (by simp only [List.append_nil] at hc; simp [hc]),
    (List.pairwise_append.mp h.pw).1, fun _ _ _ hy => nomatch hy⟩

/-- **A read-only cell made owned**: the only one, so apart from every owned one. -/
theorem Sep.toOwn {c : Rng} (h : Sep d own [c]) : Sep d (own ++ [c]) [] :=
  ⟨fun x hx => h.map x (by simpa using hx), fun x hx => h.nw x (by simpa using hx),
    fun x hx => h.reg x (by simpa using hx),
    List.pairwise_append.mpr ⟨h.pw, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton] at hy
      exact hy ▸ h.ro x hx c (List.mem_singleton_self c)⟩, fun _ _ _ hy => nomatch hy⟩

/-- **A change inside owned cells `I` keeps every other cell** of a `Sep` (at `d0`; any memories `d`, `d'`). -/
theorem Sep.keepOut (h : Sep d0 own ro) {F : List Rng} {I : List Nat} (hF : All2 (WIn own) I F)
    (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a) :
    ∀ j c, (own ++ ro)[j]? = some c → j ∉ I → SameOn d d' c := fun j c hc hj a ha =>
  hs a fun ⟨c'', hc'', ha''⟩ => by
    obtain ⟨i, hi, ⟨X, hX, hw⟩⟩ := forall₂_mem hF hc''
    have hXn := h.nw X (mem_own hX)
    exact not_in_ap (h.ap_idx hX hc fun e => hj (e ▸ hi)) hXn (h.nw c (List.mem_of_getElem? hc)) (in_wi hw hXn ha'') ha

end

/-- A change inside cells `G`, each one of `F`. -/
theorem SameOutside.sub {d d' : DataMem} {G F : List Rng} (hs : SameOutside d d' fun a => ∃ c ∈ G, In c a)
    (h : ∀ c ∈ G, c ∈ F) : SameOutside d d' fun a => ∃ c ∈ F, In c a :=
  hs.mono fun _ ⟨c, hc, h'⟩ => ⟨c, h c hc, h'⟩

/-- **Writes inside `F` after writes inside `F`**: each later cell inside a cell of `F`. -/
theorem SameOutside.cells {d0 d d' : DataMem} {F G : List Rng} (h0 : SameOutside d0 d fun a => ∃ c ∈ F, In c a)
    (h1 : SameOutside d d' fun a => ∃ c ∈ G, In c a) (hG : ∀ c ∈ G, ∃ c' ∈ F, Wi c c' ∧ NoWrap c'.1 c'.2) :
    SameOutside d0 d' fun a => ∃ c ∈ F, In c a := fun a ha =>
  (h1 a fun ⟨c, hc, h⟩ => by
    obtain ⟨c', hc', hw, hn⟩ := hG c hc
    exact ha ⟨c', hc', in_wi hw hn h⟩).trans (h0 a ha)

/-- **A cell apart from every cell a change writes** is kept. -/
theorem sameOn_ap {d d' : DataMem} {G : List Rng} {X : Rng} (hs : SameOutside d d' fun a => ∃ c ∈ G, In c a)
    (hG : ∀ c ∈ G, Ap c X ∧ NoWrap c.1 c.2) (hX : NoWrap X.1 X.2) : SameOn d d' X := fun a ha =>
  hs a fun ⟨c, hc, h⟩ => not_in_ap (hG c hc).1 (hG c hc).2 hX h ha

/-- Byte `j < n` of a cell. -/
theorem in_off (a : BitVec 64) {n j : Nat} (h : j < n) : In (a, n) (a + BitVec.ofNat 64 j) := by
  show InRange a n _
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- An 8-byte cell kept: its word. -/
theorem SameOn.w8 {d d' : DataMem} {a : BitVec 64} (h : SameOn d d' (a, 8)) : X86.word d' a = X86.word d a :=
  word_congr fun _ hi => h _ (in_off a hi)

/-- **A vector at the return**: the header's first 16 bytes (capacity, pointer) kept, the length word written. -/
theorem VecV.ofHdr {α : Type} {D : RustStd.Dec α} {d0 d : DataMem} {h p : BitVec 64} {cap len : Nat}
    {f : Nat → α} (hs : SameOn d0 d (h, 16)) (hnw : NoWrap h 16) (hc : capAt d0 h = cap) (hp : ptrAt d0 h = p)
    (hnz : p ≠ 0) (hl : word d (h + BitVec.ofNat 64 16) = BitVec.ofNat 64 len) (hlt : len < 2 ^ 64) (hle : len ≤ cap)
    (hg : ∀ i < len, D.get d (p + BitVec.ofNat 64 (D.e * i)) = f i) : VecV D d h p cap len f := by
  have h0 := hs.word hnw (o := 0) (by dsimp only; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨hnz, by unfold capAt; rw [h0]; exact hc, (hs.word hnw (o := 8) (by dsimp only; omega)).trans hp,
    by unfold lenAt; rw [hl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt, hle, hg⟩

variable [AllocModel] in
/-- **A vector at the return, from the views**: its header the owned cell `i` of a `Sep` at `d0`, the change since
inside cells `F`, each the length word or inside another owned cell; the items read off the final memory. -/
theorem VecV.ret {α : Type} {D : RustStd.Dec α} {d0 d : DataMem} {own ro F : List Rng} {i : Nat} {h p : BitVec 64}
    {cap len : Nat} {f : Nat → α} (hS : Sep d0 own ro) (hh : own[i]? = some (h, 24))
    (hW : SameOutside d0 d fun a => ∃ c ∈ F, In c a)
    (hF : ∀ c ∈ F, c = (h + 16#64, 8) ∨ ∃ j X, j ≠ i ∧ own[j]? = some X ∧ Wi c X)
    (hc : capAt d0 h = cap) (hp : ptrAt d0 h = p) (hnz : p ≠ 0) (hl : word d (h + 16#64) = BitVec.ofNat 64 len)
    (hlt : len < 2 ^ 64) (hle : len ≤ cap) (hg : ∀ i < len, D.get d (p + BitVec.ofNat 64 (D.e * i)) = f i) :
    VecV D d h p cap len f := by
  have nh : NoWrap h 24 := hS.nw _ (mem_own hh)
  unfold NoWrap at nh
  have n16 : NoWrap h 16 := by unfold NoWrap; omega
  refine VecV.ofHdr (fun a ha => hW a fun ⟨c, hc', hin⟩ => ?_) n16 hc hp hnz hl hlt hle hg
  rcases hF c hc' with rfl | ⟨j, X, hj, hX, hw⟩
  · have e16 : (h + 16#64).toNat = h.toNat + 16 := toNat_add_ofNat _ 16 (by omega)
    have h1 : InRange (h + 16#64) 8 a := hin
    have h2 : InRange h 16 a := ha
    rw [inRange_iff (by omega), e16] at h1
    rw [inRange_iff (by omega)] at h2
    omega
  · have hXn := hS.nw X (mem_own hX)
    have hy : Wi (h, 16) (h, 24) := ⟨Nat.le_refl _, by dsimp only; omega⟩
    exact not_in_ap (ap_wi (wi_refl X) hy (hS.ap_own hX hh hj)) hXn n16 (in_wi hw hXn hin) ha

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **What a leaf writes, as cells** (`wrOkR` decided): the frame below the return slot and the cells of `R`. -/
theorem At2H.leafCells (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) {R : List (Nat × Nat × Nat)} (hok : wrOkR fsz R S = true) :
    SameOutside st.data.dmem st'.data.dmem fun a => ∃ c ∈ (fb m0 fsz, fsz) :: cellsOf A g R, In c a := by
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hok q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hq'
  rcases hq' with ⟨h0, hf⟩ | ⟨p, hp, ⟨hr, hlo⟩, hhi⟩
  · have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hr0]
      rfl
    rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hA.wf.noWrap 0 _ _ hb0
    refine ha ⟨_, List.mem_cons_self .., ?_⟩
    show InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a
    rw [← At2H.frameBase hA, inRange_iff (by omega)]
    omega
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    rw [Cut.regions_get, hr] at hb'
    cases hq1 : A.rs[p.1]? with
    | none => rw [hq1] at hb'; cases hb'
    | some j =>
      rw [hq1] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ha ⟨(g j.1 + BitVec.ofNat 64 p.2.1, p.2.2 - p.2.1),
        List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨p, hp, by rw [hq1]; rfl⟩), ?_⟩
      have e : (g j.1 + BitVec.ofNat 64 p.2.1).toNat = (g j.1).toNat + p.2.1 := toNat_add_ofNat _ _ (by omega)
      show InRange _ _ a
      unfold InRange
      rw [BitVec.toNat_sub, e]
      omega

/-- A leaf writing only the frame below the return slot (`wrOkR fsz []`). -/
theorem At2H.leafFr (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hok : wrOkR fsz [] S = true) :
    SameOutside st.data.dmem st'.data.dmem fun a => ∃ c ∈ [(fb m0 fsz, fsz)], In c a :=
  At2H.leafCells hA hr0 hm hok

/-- **A word a leaf stored**, as its symbolic value (`loadSym` decided). -/
theorem At2H.leafWord (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) {o : Nat} (hle : o + 8 ≤ sz) {t : Sym}
    (ht : loadSym S.mem r o 8 = t) : word st'.data.dmem (g j + BitVec.ofNat 64 o) = t.eval (A.envAt k g st.data) := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [← ht]
  exact wordN_leaf hm hA.wf hb hle (by decide)

variable [AllocModel] in
/-- **The entry with its heap ranges**, each an owned cell of the entry's views after the frame and the caller's
regions. -/
theorem At2H.entryH {rest : List (Nat × Nat)} {ret : Nat} {ro H : List Rng} {hs : List (Sym × Sym)}
    (hS : Sep m0.dmem (entryCells m0 fsz rest ++ H) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hH : heapOf hs ((Cut2.entry fsz rest [] [] ret).envAt k (entryG m0 fsz []) m0) = H)
    (hO : ∀ c ∈ entryCells m0 fsz rest ++ H, 0 < c.2 → ∀ o ∈ O, Apart c.1 c.2 o.1 o.2)
    (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entry fsz rest [] [] ret, heap := hs } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCells m0 fsz rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  have hE := At2H.entryV (k := k) (ret := ret) hS.pre hpos
    (fun c hc o ho => hO c (List.mem_append_left _ hc) (hp c hc) o ho) honw
  have hH' : Cut2H.H { toCut2 := Cut2.entry fsz rest [] [] ret, heap := hs } k (entryG m0 fsz []) m0 = H := hH
  have hmem : ∀ x ∈ H, x ∈ entryCells m0 fsz rest ++ H ++ ro := fun x hx => by simp [hx]
  have hpw := List.pairwise_append.mp hS.pw
  refine ⟨hE.pc, hE.fixed, hE.wf, hE.m, hE.kept, hE.df, fun _ _ => rfl, hE.outer, hE.onw, hE.born, ?_, ?_, ?_, ?_,
    (fun _ hq => by cases hq), ?_, trivial⟩
  · rw [hH']; exact fun x hx => hS.nw x (hmem x hx)
  · rw [hH']; exact fun x hx => hS.map x (hmem x hx)
  · rw [hH']; exact fun x hx => hO x (List.mem_append_right _ hx)
  · rw [hH']; exact hpw.2.1
  · intro r b n hb _ y hy
    rw [hH'] at hy
    have hb' : (entryCells m0 fsz rest)[r]? = some (b, n) := by
      rw [← entry_regions (k := k) (ret := ret)]; exact hb
    exact hpw.2.2 _ (List.mem_of_getElem? hb') y hy

end

end

open Lean Elab Tactic Meta

/-- `cut_to [c₁ => (t₁), …]`: on a walk's leaf at a cut, the tactic of the cut it stops at (`Stop.at c.i`); a step
whose walk reaches several cuts names each one's arm. An element-placement goal the arm leaves over a target with no
element region (`∀ q ∈ [], …`) is closed. -/
syntax "cut_to " "[" (term:max " => " "(" tacticSeq ")"),* "]" : tactic

elab_rules : tactic
  | `(tactic| cut_to [$[$cs => ($ts)],*]) => withMainContext do
    let tgt := (← instantiateMVars (← getMainTarget)).headBeta
    let some e := tgt.find? (·.isAppOf ``X86.Sym.Stop.at) | throwError "cut_to: not a leaf at a cut"
    for i in [0:cs.size] do
      let ci ← Term.elabTerm (← `(($(cs[i]!) : X86.Cfg.Cut2H).i)) (some (mkConst ``Nat))
      if ← withNewMCtxDepth (isDefEq e.appArg! ci) then
        evalTactic (← `(tactic| ($(ts[i]!))))
        evalTactic (← `(tactic| all_goals try exact fun _ h => absurd h List.not_mem_nil))
        return
    throwError "cut_to: no arm for {e}"

end X86.Auto.V
