module

public import X86.Auto.ViewFn
public import X86.Auto.Frame

/-!
# Stack arguments (generic; meant for X86/Auto)

A function with more than six arguments reads the rest above its return address, outside region 0
(`[rsp - fsz, rsp + 8)`). The entry's `rest` regions are named by register ghosts, none of which holds `rsp + 8`, so
the arguments get a region of their own: base ghost `18` (`entryA`: `rsp + o` at the entry, `o = 8` for the first
stack argument), reached by aliases of the frame's pointer (`.ptr 0 (fsz + 8)`: `Cut2.entry`'s walks of the entry and
of a cut right after a call return take them as `SState` aliases, `At2H.walkStk`, since a template after a call may
only alias a region's base ghost). `At2.entry2A`, `At2H.entryHA` are `At2.entry2`, `At2H.entryH` for that ghost.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV]

/-- The entry's ghosts with ghost `18` the first stack argument's address, `rsp + o`. -/
def entryA (m0 : MachineData) (fsz o : Nat) (j : Nat) : BitVec 64 :=
  if j = 18 then rspOf m0 + BitVec.ofNat 64 o else entryG m0 fsz [] j

theorem entryA_low {m0 : MachineData} {fsz o j : Nat} (hj : j < 18) : entryA m0 fsz o j = fixedG m0 fsz j := by
  unfold entryA
  split
  · omega
  · exact entryG_low hj

/-- **`At2.entry2` for the stack arguments' ghost** (no label regions), the entry template with aliases `al`. -/
theorem At2.entry2A {k : Nat} {m0 : MachineData} {fsz o : Nat} {rest : List (Nat × Nat)} {ret : Nat}
    {al : List (Sym × Nat × Int)} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryA m0 fsz o) m0).WF)
    (hal : ∀ p ∈ al, p.1.eval (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env (entryA m0 fsz o) m0
      (Host.addrOf (k + ret)).toBitVec) = (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env
      (entryA m0 fsz o) m0 (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).regions (entryA m0 fsz o))[r]? = some (b, n) →
      ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) (hP : P (entryA m0 fsz o) m0) :
    At2 k m0 fsz O { Cut2.entry fsz rest [] [] ret with aliases := al } P (entryA m0 fsz o) ⟨m0, Host.addrOf k⟩ := by
  let c : Cut2 := { Cut2.entry fsz rest [] [] ret with aliases := al }
  let g := entryA m0 fsz o
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryA_low hj
  have hb : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [hlow 17 (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hwf.mapped 0 _ _ rfl (fsz + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hb] at this
  have hfix : Fixed m0 fsz g := ⟨fun r => (hlow r.idx (by cases r <;> decide)).trans (fixedG_reg m0 fsz r),
    hlow 16 (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => (by cases hp)) hal,
    Kept.refl _, rfl, SameOutside.refl _ _, hout, honw, fun r hr => (by cases hr), hP⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 8) rfl fsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true,
        ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((c.regions g)[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [c, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
      · show m0.regs.get64 r = g r.idx
        rw [hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut2.entry, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    show m0.dmem.get? (g 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (g 16) i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
    exact get?_of_word hmap hi

omit [XHostV] in
theorem lookup_append_some {α β : Type} [BEq α] [LawfulBEq α] (a : α) (l1 l2 : List (α × β)) {v : β}
    (h : (l1 ++ l2).lookup a = some v) : (∃ p ∈ l1, p.1 = a ∧ p.2 = v) ∨ l2.lookup a = some v := by
  induction l1 with
  | nil => exact .inr h
  | cons p l ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.cons_append, List.lookup] at h
    by_cases hp : (a == k) = true
    · rw [hp] at h
      simp only [Option.some.injEq] at h
      exact .inl ⟨(k, w), List.mem_cons_self .., (beq_iff_eq.mp hp).symm, h⟩
    · rw [show (a == k) = false by simpa using hp] at h
      rcases ih h with ⟨q, hq, h'⟩ | h'
      · exact .inl ⟨q, List.mem_cons_of_mem _ hq, h'⟩
      · exact .inr h'

/-- **Aliases a state satisfies may be added** to a walk's start. -/
theorem _root_.X86.Sym.Match.withAliases {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {al : List (Sym × Nat × Int)}
    (h : ∀ p ∈ al, p.1.eval env = env.base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match env { S with aliases := al ++ S.aliases } m :=
  { hm with
    aliases := fun x r o hl => by
      rcases lookup_append_some x al S.aliases hl with ⟨p, hp, rfl, e⟩ | hl
      · have := h p hp
        rw [e] at this
        exact this
      · exact hm.aliases x r o hl }

/-- **A walk from a cut with the stack arguments reachable** (`aliases` added to the cut's state). -/
theorem At2H.walkStk {k fsz : Nat} {m0 : MachineData} {code : List Directive} {jt : List
    (Nat × Nat)} {cuts : List Nat} {O : List (BitVec 64 × Nat)}
    {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2H k m0 fsz O A P g st) {al : List (Sym × Nat × Int)}
    (hal : ∀ p ∈ al, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    {lv : List Leaf} (hw : run code jt cuts A.i { A.toCut2.S with aliases := al ++ A.toCut2.S.aliases } = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc (hA.m.withAliases hal) cont

/-- The entry's regions with the stack arguments' region among `rest`: the frame (`fsz + 8` bytes), then `rest`'s. -/
def entryCellsA (m0 : MachineData) (fsz o : Nat) (rest : List (Nat × Nat)) : List Rng :=
  ((17, fsz + 8) :: rest).map fun p => (entryA m0 fsz o p.1, p.2)

/-- The aliases of the first `n` stack words, through the frame's pointer, into region `r`. -/
def stkAliases (fsz r n : Nat) : List (Sym × Nat × Int) :=
  (List.range n).map fun i => (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int), r, ((8 * i : Nat) : Int))

theorem entry_regionsA {rest : List (Nat × Nat)} {ret : Nat} {al : List (Sym × Nat × Int)} {k fsz o : Nat}
    {m0 : MachineData} :
    (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryA m0 fsz o) m0).regions =
      entryCellsA m0 fsz o rest := by
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, Cut2.entry, Cut.entry, List.mapIdx_nil,
    List.append_nil, entryCellsA]

/-- **The entry from views with stack arguments**: the frame and the caller's regions (the arguments' region `r` of
`rest`, ghost `18`, among them) separated cells at the entry, apart from the outer ranges `O`; the template's aliases
are `stkAliases fsz r n`. -/
theorem At2H.entryVA {k fsz o r n sz : Nat} {m0 : MachineData} [AllocModel] {O : List (BitVec 64 × Nat)}
    {rest : List (Nat × Nat)} {ret : Nat} {ro : List Rng}
    (hr : rest[r - 1]? = some (18, sz)) (hr0 : 0 < r) (ho : o = 8)
    (hS : Sep m0.dmem (entryCellsA m0 fsz o rest) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hO : ∀ c ∈ entryCellsA m0 fsz o rest, ∀ x ∈ O, Apart c.1 c.2 x.1 x.2) (honw : ∀ x ∈ O, NoWrap x.1 x.2) :
    At2H k m0 fsz O { toCut2 := { Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } }
      (fun _ _ => True) (entryA m0 fsz o) ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCellsA m0 fsz o rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  have hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).envAt k
      (entryA m0 fsz o) m0).WF := by
    refine Env.wf_of ?_ ?_
    · rw [entry_regionsA]
      exact allOf_of_forall fun c hc => ⟨hS.map c (List.mem_append_left _ hc), hS.nw c (List.mem_append_left _ hc)⟩
    · rw [entry_regionsA]
      exact hS.pw.imp_of_mem fun ha hb h => h.apart (hp _ ha) (hp _ hb)
  have hal : ∀ p ∈ stkAliases fsz r n, p.1.eval (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } :
      Cut2).env (entryA m0 fsz o) m0 (Host.addrOf (k + ret)).toBitVec) =
      (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryA m0 fsz o) m0
      (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hr' : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryA m0 fsz o)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[r]? = some (entryA m0 fsz o 18, sz) := by
      have := entry_regionsA (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k) (fsz := fsz) (o := o)
        (m0 := m0)
      change (Cut.envAt _ k (entryA m0 fsz o) m0).regions[r]? = _
      rw [this]
      unfold entryCellsA
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [List.getElem?_map, List.getElem?_cons_succ]
      simp only [Nat.add_sub_cancel] at hr
      rw [hr]
      rfl
    have h0 : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryA m0 fsz o)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[0]? = some (entryA m0 fsz o 17, fsz + 8) := by
      have := entry_regionsA (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k) (fsz := fsz) (o := o)
        (m0 := m0)
      change (Cut.envAt _ k (entryA m0 fsz o) m0).regions[0]? = _
      rw [this]
      rfl
    show (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int)).eval _ = Env.base _ r + _
    rw [eval_ptr h0, Env.base_eq hr', BitVec.ofInt_natCast]
    have e17 : entryA m0 fsz o 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [entryA_low (by omega)]
      unfold fixedG
      simp
    have e18 : entryA m0 fsz o 18 = rspOf m0 + BitVec.ofNat 64 o := by
      unfold entryA
      simp
    rw [e17, e18, ho]
    simp only [BitVec.ofNat_add]
    bv_omega
  refine At2H.ofAt2 (At2.entry2A (O := O ++ []) hwf hal ?_ ?_ trivial) rfl (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) List.Pairwise.nil
  · intro r' b n' hb x hx
    have hb' : (entryCellsA m0 fsz o rest)[r']? = some (b, n') := by
      rw [← entry_regionsA (k := k) (ret := ret) (al := stkAliases fsz r n)]; exact hb
    exact hO _ (List.mem_of_getElem? hb') x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)
  · exact fun x hx => honw x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)

end

end

end X86.Auto.V
