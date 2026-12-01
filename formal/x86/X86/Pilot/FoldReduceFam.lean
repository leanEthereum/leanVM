module

public import X86.Pilot.FoldReduceDefs

/-!
# `fold_reduce`'s dispatch family

`fold_reduce` calls `dispatch(blocks, New_call_29, &closure)`. The family `famG`: stack 2928 (`GrindTask.Pre`'s frame
from 2928 below the task's RSP), inputs the closure, `n`'s, `blocks`' and the captures' pointer's slots, the captures,
the template and the tables (`insQ`), range `s..e`'s outputs its slots of 16 bytes, its result `GrindTask.Post`. At
the call (`AtCall`) the inputs are the frame's slots and the entry's (`insQ_eq`), and a task's entry reads the entry's
values (`Same`, `same`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

/-! ## The closure seen from the dispatch entry -/

def cw (d : MachineData) (o : Nat) : BitVec 64 := word d.dmem (dataOf d + BitVec.ofNat 64 o)
def nPQ (d : MachineData) : BitVec 64 := cw d 8
def bPQ (d : MachineData) : BitVec 64 := cw d 16
def r1Q (d : MachineData) : BitVec 64 := cw d 24
def outQ (d : MachineData) : BitVec 64 := cw d 32
def p1Q (d : MachineData) : BitVec 64 := word d.dmem (r1Q d)
def bcQ (d : MachineData) : BitVec 64 := word d.dmem (p1Q d)
def wPQ (d : MachineData) : BitVec 64 := word d.dmem (p1Q d + BitVec.ofNat 64 8)
def tplQ (d : MachineData) : BitVec 64 := word d.dmem (bcQ d)
def lanePQ (d : MachineData) : BitVec 64 := word d.dmem (bcQ d + BitVec.ofNat 64 8)
def fromPQ (d : MachineData) : BitVec 64 := word d.dmem (bcQ d + BitVec.ofNat 64 16)
def bitsPQ (d : MachineData) : BitVec 64 := word d.dmem (bcQ d + BitVec.ofNat 64 24)

/-- The frame's slots the task reads: the closure, `n`, `blocks`, the captures' pointer. -/
def frL (m : MachineData) : List (BitVec 64 × Nat) :=
  [(B0 m + BitVec.ofNat 64 40, 40), (B0 m + BitVec.ofNat 64 16, 8), (B0 m + BitVec.ofNat 64 32, 8),
    (B0 m + BitVec.ofNat 64 24, 8)]

section
variable [XHostV]

/-- The inputs, over the closure at the dispatch entry. -/
def insQ (d : MachineData) : List (BitVec 64 × Nat) :=
  [(dataOf d, 40), (nPQ d, 8), (bPQ d, 8), (r1Q d, 8), (p1Q d, 16), (bcQ d, 32), (wPQ d, 8), (lanePQ d, 8),
    (fromPQ d, 8), (bitsPQ d, 1), (tplQ d, 200), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

/-- Range `s..e`'s slots. -/
def slotR (d : MachineData) (s e : Nat) : BitVec 64 × Nat := (outQ d + BitVec.ofNat 64 (16 * s), 16 * (e - s))

/-- **The task family**, outputs bounded by `n_tasks`. -/
def famG : Family where
  S := 2928
  ro := fun d q ↦ ∃ x ∈ insQ d, InRange x.1 x.2 q
  out := fun d s e q ↦ e ≤ nOf d ∧ InRange (slotR d s e).1 (slotR d s e).2 q
  post := fun _ _ _ m1 m1' ↦ GrindTask.Post m1 m1'

end

section
variable [AllocModel] [XHostV]

/-- **At `dispatch`'s call** (`d`): RSP at `B0`, the closure at 40, the buffer `p` fresh and live, the slots the task
reads, the rest outside the stack, the registry and the buffer as at the entry. -/
structure AtCall (D : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  rdi : reg d .rdi = BitVec.ofNat 64 (nb m)
  rdx : reg d .rdx = B0 m + BitVec.ofNat 64 40
  c8 : word d.dmem (B0 m + BitVec.ofNat 64 48) = B0 m + BitVec.ofNat 64 16
  c16 : word d.dmem (B0 m + BitVec.ofNat 64 56) = B0 m + BitVec.ofNat 64 32
  c24 : word d.dmem (B0 m + BitVec.ofNat 64 64) = B0 m + BitVec.ofNat 64 24
  c32 : word d.dmem (B0 m + BitVec.ofNat 64 72) = p
  cf : CallFrame m (B0 m) (wsA m) d
  p0 : p ≠ 0
  own : Fresh m.dmem d.dmem p (16 * nb m)
  lvp : live d.dmem p = some (16 * nb m)
  lv : ∀ q, q ≠ p → live d.dmem q = live m.dmem q
  f : SameOutside m.dmem d.dmem (Fr D m)
  df : d.df = false

omit [XHostV] in
theorem cw_eq {D : Nat} {m d : MachineData} {p : BitVec 64} (hA : AtCall D m p d) (o : Nat) :
    cw d o = word d.dmem (B0 m + BitVec.ofNat 64 (40 + o)) := by
  unfold cw dataOf
  rw [hA.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] [XHostV] in
theorem wd0 {d d' : DataMem} {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (ho : 8 ≤ n)
    (h : ∀ q, InRange a n q → d'.get? q = d.get? q) : word d' a = word d a := by
  have := word_of_agree hn ho h (o := 0)
  rwa [BitVec.add_zero] at this

/-- The values at the call. -/
structure Vals (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  data : dataOf d = B0 m + BitVec.ofNat 64 40
  nP : nPQ d = B0 m + BitVec.ofNat 64 16
  bP : bPQ d = B0 m + BitVec.ofNat 64 32
  r1 : r1Q d = B0 m + BitVec.ofNat 64 24
  out : outQ d = p
  p1 : p1Q d = pE m
  bc : bcQ d = bcE m
  wP : wPQ d = wPE m
  tpl : tplQ d = tplE m
  lP : lanePQ d = lanePE m
  fP : fromPQ d = fromPE m
  bP' : bitsPQ d = bitsPE m
  n : nOf d = nb m
  w16 : word d.dmem (B0 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nE m)
  w32 : word d.dmem (B0 m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (nb m)

omit [AllocModel] in
theorem mem_caps {m : MachineData} {x : BitVec 64 × Nat} (h : x ∈ capsE m) : x ∈ insE m :=
  List.mem_append.2 (.inl h)

theorem vals {D : Nat} {m d : MachineData} {p : BitVec 64} (h : Pre D m) (hA : AtCall D m p d) : Vals m p d := by
  have hN := nums h
  have ag : ∀ x ∈ insE m, ∀ q, InRange x.1 x.2 q → d.dmem.get? q = m.dmem.get? q := fun x hx ↦ keepIn h hA.f hx
  have hp1 : p1Q d = pE m :=
    (congrArg (word d.dmem) ((cw_eq hA 24).trans hA.c24)).trans (hA.cf.words (24, pE m) (by simp [wsA]))
  have pIn : (pE m, 16) ∈ insE m := mem_caps (by simp [capsE])
  have bIn : (bcE m, 32) ∈ insE m := mem_caps (by simp [capsE])
  have pnw : NoWrap (pE m) 16 := (h.ins _ pIn).2.1
  have bnw : NoWrap (bcE m) 32 := (h.ins _ bIn).2.1
  have hbc : bcQ d = bcE m := (congrArg (word d.dmem) hp1).trans (wd0 pnw (by decide) (ag _ pIn))
  have bo : ∀ o, o + 8 ≤ 32 → word d.dmem (bcE m + BitVec.ofNat 64 o) = word m.dmem (bcE m + BitVec.ofNat 64 o) :=
    fun o ho ↦ word_of_agree bnw ho (ag _ bIn)
  have hnb := hN.nb128
  exact ⟨hA.rdx, (cw_eq hA 8).trans hA.c8, (cw_eq hA 16).trans hA.c16, (cw_eq hA 24).trans hA.c24,
    (cw_eq hA 32).trans hA.c32, hp1, hbc,
    (congrArg (fun a ↦ word d.dmem (a + BitVec.ofNat 64 8)) hp1).trans (word_of_agree pnw (by decide) (ag _ pIn)),
    (congrArg (word d.dmem) hbc).trans (wd0 bnw (by decide) (ag _ bIn)),
    (congrArg (fun a ↦ word d.dmem (a + BitVec.ofNat 64 8)) hbc).trans (bo 8 (by decide)),
    (congrArg (fun a ↦ word d.dmem (a + BitVec.ofNat 64 16)) hbc).trans (bo 16 (by decide)),
    (congrArg (fun a ↦ word d.dmem (a + BitVec.ofNat 64 24)) hbc).trans (bo 24 (by decide)),
    (congrArg BitVec.toNat hA.rdi).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))),
    (hA.cf.words (16, reg m .rdi) (by simp [wsA])).trans (ofNatT _),
    hA.cf.words (32, BitVec.ofNat 64 (nb m)) (by simp [wsA])⟩

omit [AllocModel] in
theorem insQ_eq {m d : MachineData} {p : BitVec 64} (hV : Vals m p d) : insQ d = frL m ++ insE m := by
  unfold insQ
  rw [hV.data, hV.nP, hV.bP, hV.r1, hV.p1, hV.bc, hV.wP, hV.lP, hV.fP, hV.bP', hV.tpl]
  rfl

/-! ## A task's entry -/

/-- The values the task reads are the entry's. -/
structure Same (m : MachineData) (p : BitVec 64) (s e : Nat) (m1 : MachineData) : Prop where
  cl : GrindTask.clOf m1 = B0 m + BitVec.ofNat 64 40
  nP : GrindTask.nPOf m1 = B0 m + BitVec.ofNat 64 16
  bP : GrindTask.bPOf m1 = B0 m + BitVec.ofNat 64 32
  r1 : GrindTask.r1Of m1 = B0 m + BitVec.ofNat 64 24
  out : GrindTask.outBOf m1 = p
  n : GrindTask.nOf m1 = BitVec.ofNat 64 (nE m)
  nb : GrindTask.nbOf m1 = BitVec.ofNat 64 (nb m)
  p1 : GrindTask.p1Of m1 = pE m
  bc : GrindTask.bcOf m1 = bcE m
  wP : GrindTask.wPOf m1 = wPE m
  w : GrindTask.wOf m1 = wE m
  tpl : GrindTask.tplOf m1 = tplE m
  lP : GrindTask.lanePOf m1 = lanePE m
  lane : GrindTask.laneOf m1 = laneE m
  fP : GrindTask.fromPOf m1 = fromPE m
  frm : GrindTask.fromOf m1 = fromE m
  bP' : GrindTask.bitsPOf m1 = bitsPE m
  bits : GrindTask.bitsOf m1 = bitsE m
  lanes : lanesAt m1.dmem (tplE m) = lanesAt m.dmem (tplE m)
  s : GrindTask.sOf m1 = s
  e : GrindTask.eOf m1 = e

omit [AllocModel] in
/-- The inputs agree at a task's entry: the frame's slots with the call, the rest with the entry. -/
theorem agF {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (hV : Vals m p d)
    (hi : TaskIn famG d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ frL m) :
    ∀ q, InRange x.1 x.2 q → m1.dmem.get? q = d.dmem.get? q := fun q hq ↦
  hi.shared q (.inl ⟨x, by rw [insQ_eq hV]; exact List.mem_append.2 (.inl hx), hq⟩)

theorem agE {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ insE m) :
    ∀ q, InRange x.1 x.2 q → m1.dmem.get? q = m.dmem.get? q := fun q hq ↦
  (hi.shared q (.inl ⟨x, by rw [insQ_eq (vals h hA)]; exact List.mem_append.2 (.inr hx), hq⟩)).trans
    (keepIn h hA.f hx q hq)

omit [AllocModel] [XHostV] in
theorem fr40 (m : MachineData) : (B0 m + BitVec.ofNat 64 40, 40) ∈ frL m := List.mem_cons_self
omit [AllocModel] [XHostV] in
theorem fr16 (m : MachineData) : (B0 m + BitVec.ofNat 64 16, 8) ∈ frL m := List.mem_cons_of_mem _ List.mem_cons_self
omit [AllocModel] [XHostV] in
theorem fr32 (m : MachineData) : (B0 m + BitVec.ofNat 64 32, 8) ∈ frL m :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
omit [AllocModel] [XHostV] in
theorem fr24 (m : MachineData) : (B0 m + BitVec.ofNat 64 24, 8) ∈ frL m :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The closure's words at a task's entry. -/
theorem sameC {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) {o : Nat} (ho : o + 8 ≤ 40) :
    word m1.dmem (GrindTask.clOf m1 + BitVec.ofNat 64 o) = word d.dmem (B0 m + BitVec.ofNat 64 (40 + o)) := by
  obtain ⟨-, b0n, -, -⟩ := reg0 h
  have hV := vals h hA
  have hcl : GrindTask.clOf m1 = B0 m + BitVec.ofNat 64 40 := hi.data.trans hV.data
  have e2 : B0 m + BitVec.ofNat 64 40 + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (40 + o) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a1 : NoWrap (B0 m + BitVec.ofNat 64 40) 40 := b0n.shift (o := 40) (n' := 40) (by decide) (by decide)
  have a2 := agF hV hi (fr40 m)
  have e1 := word_of_agree a1 ho a2
  calc word m1.dmem (GrindTask.clOf m1 + BitVec.ofNat 64 o)
      = word m1.dmem (B0 m + BitVec.ofNat 64 40 + BitVec.ofNat 64 o) := by rw [hcl]
    _ = word d.dmem (B0 m + BitVec.ofNat 64 40 + BitVec.ofNat 64 o) := e1
    _ = word d.dmem (B0 m + BitVec.ofNat 64 (40 + o)) := by rw [e2]

/-- A frame slot's word at a task's entry. -/
theorem sameF {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) {o : Nat} (hx : (B0 m + BitVec.ofNat 64 o, 8) ∈ frL m) (ho : o + 8 ≤ 120) :
    word m1.dmem (B0 m + BitVec.ofNat 64 o) = word d.dmem (B0 m + BitVec.ofNat 64 o) := by
  obtain ⟨-, b0n, -, -⟩ := reg0 h
  have a1 : NoWrap (B0 m + BitVec.ofNat 64 o) 8 := b0n.shift ho (by decide)
  have a2 := agF (vals h hA) hi hx
  exact wd0 a1 (by decide) a2

/-- An input's word at a task's entry. -/
theorem sameE {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) {a : BitVec 64} {n o : Nat} (hx : (a, n) ∈ insE m) (ho : o + 8 ≤ n) :
    word m1.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree (h.ins _ hx).2.1 ho (agE h hA hi hx)

theorem sameE0 {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) {a : BitVec 64} {n : Nat} (hx : (a, n) ∈ insE m) (ho : 8 ≤ n) :
    word m1.dmem a = word m.dmem a :=
  wd0 (h.ins _ hx).2.1 ho (agE h hA hi hx)

theorem same {D : Nat} {m d m1 : MachineData} {p : BitVec 64} {s e : Nat} (h : Pre D m) (hA : AtCall D m p d)
    (hi : TaskIn famG d s e m1) (hs : s < e) (he : e ≤ nb m) : Same m p s e m1 := by
  have hN := nums h
  have hV := vals h hA
  have hnP : GrindTask.nPOf m1 = B0 m + BitVec.ofNat 64 16 := (sameC h hA hi (o := 8) (by decide)).trans hA.c8
  have hbP : GrindTask.bPOf m1 = B0 m + BitVec.ofNat 64 32 := (sameC h hA hi (o := 16) (by decide)).trans hA.c16
  have hr1 : GrindTask.r1Of m1 = B0 m + BitVec.ofNat 64 24 := (sameC h hA hi (o := 24) (by decide)).trans hA.c24
  have hp1 : GrindTask.p1Of m1 = pE m := (congrArg (word m1.dmem) hr1).trans
    ((sameF h hA hi (fr24 m) (by decide)).trans (hA.cf.words (24, pE m) (by simp [wsA])))
  have pIn : (pE m, 16) ∈ insE m := mem_caps (by simp [capsE])
  have bIn : (bcE m, 32) ∈ insE m := mem_caps (by simp [capsE])
  have wIn : (wPE m, 8) ∈ insE m := mem_caps (by simp [capsE])
  have lIn : (lanePE m, 8) ∈ insE m := mem_caps (by simp [capsE])
  have fIn : (fromPE m, 8) ∈ insE m := mem_caps (by simp [capsE])
  have tIn : (tplE m, 200) ∈ insE m := by simp [insE]
  have bitIn : (bitsPE m, 1) ∈ insE m := mem_caps (by simp [capsE])
  have hbc : GrindTask.bcOf m1 = bcE m := (congrArg (word m1.dmem) hp1).trans (sameE0 h hA hi pIn (by decide))
  have hwP : GrindTask.wPOf m1 = wPE m :=
    (congrArg (fun a ↦ word m1.dmem (a + BitVec.ofNat 64 8)) hp1).trans (sameE h hA hi pIn (by decide))
  have hlP : GrindTask.lanePOf m1 = lanePE m :=
    (congrArg (fun a ↦ word m1.dmem (a + BitVec.ofNat 64 8)) hbc).trans (sameE h hA hi bIn (by decide))
  have hfP : GrindTask.fromPOf m1 = fromPE m :=
    (congrArg (fun a ↦ word m1.dmem (a + BitVec.ofNat 64 16)) hbc).trans (sameE h hA hi bIn (by decide))
  have hbP' : GrindTask.bitsPOf m1 = bitsPE m :=
    (congrArg (fun a ↦ word m1.dmem (a + BitVec.ofNat 64 24)) hbc).trans (sameE h hA hi bIn (by decide))
  have hn64 := hN.n64
  have hnb := hN.nb128
  have bnw : NoWrap (bitsPE m) 1 := (h.ins _ bitIn).2.1
  exact ⟨hi.data.trans hV.data, hnP, hbP, hr1, (sameC h hA hi (o := 32) (by decide)).trans hA.c32,
    (congrArg (word m1.dmem) hnP).trans ((sameF h hA hi (fr16 m) (by decide)).trans hV.w16),
    (congrArg (word m1.dmem) hbP).trans ((sameF h hA hi (fr32 m) (by decide)).trans hV.w32), hp1, hbc, hwP,
    (congrArg (word m1.dmem) hwP).trans (sameE0 h hA hi wIn (by decide)),
    (congrArg (word m1.dmem) hbc).trans (sameE0 h hA hi bIn (by decide)), hlP,
    (congrArg (word m1.dmem) hlP).trans (sameE0 h hA hi lIn (by decide)), hfP,
    (congrArg (word m1.dmem) hfP).trans (sameE0 h hA hi fIn (by decide)), hbP',
    congrArg BitVec.toNat ((congrArg (fun a ↦ wordN m1.dmem a 1) hbP').trans
      (wordN_congr fun i hi' ↦ agE h hA hi bitIn _ (DispatchKit.inRange_self bnw hi'))),
    GrindTask.lanesAt_congr fun j hj ↦ sameE h hA hi tIn (by omega),
    (congrArg BitVec.toNat hi.start).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))),
    (congrArg BitVec.toNat hi.stop).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))⟩

omit [AllocModel] in
/-- The predicate at a task's entry is the entry's. -/
theorem pred_eq {m m1 : MachineData} {p : BitVec 64} {s e : Nat} (hS : Same m p s e m1) (i : Nat) :
    GrindTask.predOf m1 i ↔ predE m i := by
  rw [predOf_eq, hS.tpl, hS.lanes, hS.lane, hS.w, hS.frm, hS.bits]
  rfl

end

end

end X86.Pilot.FoldReduce
