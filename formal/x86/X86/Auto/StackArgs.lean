module

public import X86.Auto.RoundKit
public import X86.Auto.Cuts
public import X86.Auto.FrameArr

/-!
# Stack arguments as a region (generic)

The words above the return address are an entry region (`(a, 8 n)` among the entry's `rest`, base ghost `a`, any ghost
from 18 on that no named value uses: `entryAG a`, `rsp + 8` at the entry), reached through the frame's pointer
(`stackAl fsz r n`: `.ptr 0 (fsz + 8 + 8 i)` is word `i` of region `r`). The skeleton names them once
(`Skel.stack := some (a, n)`, the entry `entryCutS`); every walk starts from `sk.startS c` (the aliases added when the
cut keeps the region).

- `At2H.entryVAG`: the entry from views (`At2H.entryVA` for any ghost `a`).
- `stack_hal`: at any cut keeping the region, the aliases hold given `g a = g 17 + (fsz + 8)` (carry it in the
  invariant, or `stack_ghost` at the entry).
- `At2H.walkSA`: a walk from a cut with the aliases and a bound (`Skel.bounds`), `At2H.walkStk` + `At2H.walkB`.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV]

/-- The entry's ghosts with ghost `18` the first stack argument's address, `rsp + o`. -/
def entryAG (a : Nat) (m0 : MachineData) (fsz o : Nat) (j : Nat) : BitVec 64 :=
  if j = a then rspOf m0 + BitVec.ofNat 64 o else entryG m0 fsz [] j

theorem entryAG_low {a : Nat} {m0 : MachineData} {fsz o j : Nat} (ha : 18 ≤ a) (hj : j < 18) :
    entryAG a m0 fsz o j = fixedG m0 fsz j := by
  unfold entryAG
  split
  · omega
  · exact entryG_low hj

/-- **`At2.entry2` for the stack arguments' ghost** (no label regions), the entry template with aliases `al`. -/
theorem At2.entry2AG {a k : Nat} {m0 : MachineData} {fsz o : Nat} {rest : List (Nat × Nat)} {ret : Nat}
    {al : List (Sym × Nat × Int)} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
    (ha : 18 ≤ a)
    (hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryAG a m0 fsz o) m0).WF)
    (hal : ∀ p ∈ al, p.1.eval (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env (entryAG a m0 fsz o)
      m0
      (Host.addrOf (k + ret)).toBitVec) = (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env
      (entryAG a m0 fsz o) m0 (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).regions (entryAG a m0 fsz o))[r]? = some (b, n) →
      ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) (hP : P (entryAG a m0 fsz o) m0) :
    At2 k m0 fsz O { Cut2.entry fsz rest [] [] ret with aliases := al } P (entryAG a m0 fsz o)
      ⟨m0, Host.addrOf k⟩ := by
  let c : Cut2 := { Cut2.entry fsz rest [] [] ret with aliases := al }
  let g := entryAG a m0 fsz o
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryAG_low ha hj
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

/-- The entry's regions with the stack arguments' region among `rest`: the frame (`fsz + 8` bytes), then `rest`'s. -/
def entryCellsAG (a : Nat) (m0 : MachineData) (fsz o : Nat) (rest : List (Nat × Nat)) : List Rng :=
  ((17, fsz + 8) :: rest).map fun p => (entryAG a m0 fsz o p.1, p.2)

theorem entry_regionsAG {a : Nat} {rest : List (Nat × Nat)} {ret : Nat} {al : List (Sym × Nat × Int)}
    {k fsz o : Nat}
    {m0 : MachineData} :
    (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryAG a m0 fsz o) m0).regions =
      entryCellsAG a m0 fsz o rest := by
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, Cut2.entry, Cut.entry, List.mapIdx_nil,
    List.append_nil, entryCellsAG]

/-- **The entry from views with stack arguments**: the frame and the caller's regions (the arguments' region `r` of
`rest`, ghost `18`, among them) separated cells at the entry, apart from the outer ranges `O`; the template's aliases
are `stkAliases fsz r n`. -/
theorem At2H.entryVAG {a k fsz o r n sz : Nat} {m0 : MachineData} [AllocModel] {O : List (BitVec 64 × Nat)}
    {rest : List (Nat × Nat)} {ret : Nat} {ro : List Rng}
    (ha : 18 ≤ a) (hr : rest[r - 1]? = some (a, sz)) (hr0 : 0 < r) (ho : o = 8)
    (hS : Sep m0.dmem (entryCellsAG a m0 fsz o rest) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hO : ∀ c ∈ entryCellsAG a m0 fsz o rest, ∀ x ∈ O, Apart c.1 c.2 x.1 x.2)
    (honw : ∀ x ∈ O, NoWrap x.1 x.2) :
    At2H k m0 fsz O { toCut2 := { Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } }
      (fun _ _ => True) (entryAG a m0 fsz o) ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCellsAG a m0 fsz o rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  have hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).envAt k
      (entryAG a m0 fsz o) m0).WF := by
    refine Env.wf_of ?_ ?_
    · rw [entry_regionsAG]
      exact allOf_of_forall fun c hc => ⟨hS.map c (List.mem_append_left _ hc), hS.nw c (List.mem_append_left _ hc)⟩
    · rw [entry_regionsAG]
      exact hS.pw.imp_of_mem fun ha hb h => h.apart (hp _ ha) (hp _ hb)
  have hal : ∀ p ∈ stkAliases fsz r n, p.1.eval
      (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } :
      Cut2).env (entryAG a m0 fsz o) m0 (Host.addrOf (k + ret)).toBitVec) =
      (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAG a m0 fsz o) m0
      (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hr' : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAG a m0 fsz o)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[r]? = some (entryAG a m0 fsz o a, sz) := by
      have := entry_regionsAG (a := a) (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k) (fsz := fsz)
        (o := o) (m0 := m0)
      change (Cut.envAt _ k (entryAG a m0 fsz o) m0).regions[r]? = _
      rw [this]
      unfold entryCellsAG
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [List.getElem?_map, List.getElem?_cons_succ]
      simp only [Nat.add_sub_cancel] at hr
      rw [hr]
      rfl
    have h0 : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAG a m0 fsz o)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[0]? = some (entryAG a m0 fsz o 17, fsz + 8) := by
      have := entry_regionsAG (a := a) (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k) (fsz := fsz)
        (o := o) (m0 := m0)
      change (Cut.envAt _ k (entryAG a m0 fsz o) m0).regions[0]? = _
      rw [this]
      rfl
    show (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int)).eval _ = Env.base _ r + _
    rw [eval_ptr h0, Env.base_eq hr', BitVec.ofInt_natCast]
    have e17 : entryAG a m0 fsz o 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [entryAG_low ha (by omega)]
      unfold fixedG
      simp
    have e18 : entryAG a m0 fsz o a = rspOf m0 + BitVec.ofNat 64 o := by
      unfold entryAG
      simp
    rw [e17, e18, ho]
    simp only [BitVec.ofNat_add]
    bv_omega
  refine At2H.ofAt2 (At2.entry2AG (O := O ++ []) ha hwf hal ?_ ?_ trivial) rfl (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) List.Pairwise.nil
  · intro r' b n' hb x hx
    have hb' : (entryCellsAG a m0 fsz o rest)[r']? = some (b, n') := by
      rw [← entry_regionsAG (k := k) (ret := ret) (al := stkAliases fsz r n)]; exact hb
    exact hO _ (List.mem_of_getElem? hb') x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)
  · exact fun x hx => honw x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)


omit [XHostV] in
theorem stackAl_eq (fsz r n : Nat) : stackAl fsz r n = stkAliases fsz r n := rfl

/-- The stack arguments' ghost at the entry. -/
theorem stack_ghost {a : Nat} {m0 : MachineData} {fsz : Nat} (ha : 18 ≤ a) :
    entryAG a m0 fsz 8 a = entryAG a m0 fsz 8 17 + BitVec.ofNat 64 (fsz + 8) := by
  rw [entryAG_low (j := 17) ha (by omega)]
  unfold entryAG fixedG
  simp only [ite_true, show (17 : Nat) ≠ 16 from by decide, ite_false]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The stack arguments' aliases at any cut** keeping their region `r` (base ghost `a`), from one ghost equation. -/
theorem stack_hal {A : Cut2H} {g : Nat → BitVec 64} {d : MachineData} {kk fsz r a n' : Nat}
    (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr : A.rs[r]? = some (a, n'))
    (hj : g a = g 17 + BitVec.ofNat 64 (fsz + 8)) (n : Nat) :
    ∀ p ∈ stackAl fsz r n, p.1.eval (A.envAt kk g d) = (A.envAt kk g d).base p.2.1 + BitVec.ofInt 64 p.2.2 := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  have h0 : (A.envAt kk g d).regions[0]? = some (g 17, fsz + 8) := regionAt hr0
  have h1 : (A.envAt kk g d).regions[r]? = some (g a, n') := regionAt hr
  show (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int)).eval _ = Env.base _ r + _
  rw [eval_ptr h0, Env.base_eq h1, BitVec.ofInt_natCast, hj, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A walk from a cut with aliases `al` and a bound `x < N`** (`sk.startS c` with `stack` and `bounds`). -/
theorem At2H.walkSA {k fsz : Nat} {m0 : MachineData} {code : List Directive} {jt : List (Nat × Nat)}
    {cuts : List Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k) (hA : At2H k m0 fsz O A P g st)
    {al : List (Sym × Nat × Int)}
    (hal : ∀ p ∈ al, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    {x : Sym} {N : Nat} (hb : (x.eval (A.envAt k g st.data)).toNat < N) {lv : List Leaf}
    (hw : run code jt cuts A.i ({ A.toCut2.S with aliases := al ++ A.toCut2.S.aliases }.withBound x N) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc ((hA.m.withAliases hal).withBound hb) cont

end

end

end X86.Auto.V
