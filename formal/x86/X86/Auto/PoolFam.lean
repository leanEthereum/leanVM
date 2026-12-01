module

public import X86.Auto.Pool

/-!
# Slots families: a `map_collect` wrapper's tasks, generically

A wrapper's `dispatch` data is `cb` bytes of the caller's closure (at its RDX, copied to the frame; none for `cb = 0`)
and the buffer's pointer after them, at the call's RSP + 8. A `SlotsFam` names the tasks' family `F m` over the
wrapper's entry `m`, its stack `S`, the elements' size `es`, the task's code, the read-only ranges `ro m` the tasks read
besides the data (the closure's source, tables), and slot `i`'s item `R m i`. `SD` is what `dispatch`'s entry knows,
generically; `SlotsFam.Laws` the family's shape (its outputs are the slots), `SlotsFam.Ok` the tasks' obligations at
an entry (inputs, the tasks' contracts, the join's items): what a new family proves. From them, `dispatch`'s
precondition's caller part (`preF_of`), its entry condition on one thread (`inline_of`), and the slots on the join
(`afterDisp`) are generic.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.PoolInline
open X86.End (dispatchLabel stackWin)

@[expose] public section

/-- **A slots family.** -/
structure SlotsFam where
  F : MachineData → Family
  S : Nat
  es : Nat
  cb : Nat
  task : Label
  ro : MachineData → List (BitVec 64 × Nat)
  R : MachineData → Nat → DataMem → BitVec 64 → Prop
  /-- The closure is the caller's RDX itself (`cb = 8`: the data's first word), not `cb` bytes copied from RDX. -/
  cp : Bool := false

/-- **The family's shape**: its stack, its outputs the slots of the buffer word after the closure, items local to
their slot. -/
structure SlotsFam.Laws (Q : SlotsFam) : Prop where
  S : ∀ m, (Q.F m).S = Q.S
  out : ∀ m d s e p, (Q.F m).out d s e p ↔
    e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 Q.cb) + BitVec.ofNat 64 (Q.es * s)) (Q.es * (e - s)) p
  R : ∀ m i (d d' : DataMem) a, (∀ j < Q.es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
    Q.R m i d a → Q.R m i d' a

/-- The buffer at `dispatch`'s entry: none for `n = 0`, else `es n` bytes fresh at the wrapper's entry, apart from the
registry, data memory. -/
def BufE [AllocModel] (es : Nat) (m d : MachineData) (G : BitVec 64) : Prop :=
  nIn m = 0 ∨ (NoWrap G (es * nIn m) ∧ Mapped d.dmem G (es * nIn m) ∧ Apart G (es * nIn m) base size ∧
    ∀ i < es * nIn m, m.dmem.get? (G + BitVec.ofNat 64 i) = none)

/-- **What `dispatch`'s entry `d` knows**: the frame's facts, the data at the call's RSP + 8, the count, the task's
code, the closure's bytes the caller's, the buffer's word `G`, the buffer. -/
structure SD [XHostV] [AllocModel] (Q : SlotsFam) (fsz c : Nat) (m d : MachineData) (G : BitVec 64) : Prop where
  ent : DispEntry fsz c m d
  data : dataOf d = rspOf d + 8#64
  n : nOf d = nIn m
  call : reg d .rsi = (Labels.label Q.task).toBitVec
  clo : if Q.cp = true then word d.dmem (dataOf d) = reg m .rdx else
    ∀ i < Q.cb, d.dmem.get? (dataOf d + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i)
  buf : word d.dmem (dataOf d + BitVec.ofNat 64 Q.cb) = G
  bf : BufE Q.es m d G

/-- **The tasks' obligations at a wrapper entry `m`**: at every `dispatch` entry `SD` gives, the family's inputs are
the data's bytes or `ro m`, the tasks' contracts hold, and the join gives every slot's item. -/
structure SlotsFam.Ok [XHostV] [AllocModel] (Q : SlotsFam) (fsz c : Nat) (m : MachineData) : Prop where
  ro : ∀ d G, SD Q fsz c m d G → ∀ p, (Q.F m).ro d p →
    InRange (dataOf d) (Q.cb + 8) p ∨ ∃ x ∈ Q.ro m, InRange x.1 x.2 p
  tasks : ∀ d G, SD Q fsz c m d G → Tasks (Q.F m) d
  join : ∀ d d' G, SD Q fsz c m d G → Joined (Q.F m) d d' →
    ∀ i < nIn m, Q.R m i d'.dmem (G + BitVec.ofNat 64 (Q.es * i))

section
variable [AllocModel] {m d : MachineData} {es : Nat} {G : BitVec 64}

omit [AllocModel] in
/-- The empty range's bytes: none. -/
theorem not_inRange_zero {x p : BitVec 64} : ¬ InRange x 0 p := by unfold InRange; omega

/-- A byte of the buffer is not data memory at the entry, nor the registry's. -/
theorem BufE.none (hb : BufE es m d G) {p : BitVec 64} (hp : InRange G (es * nIn m) p) :
    m.dmem.get? p = none ∧ ¬ InRange base size p := by
  rcases hb with h0 | ⟨hnw, -, hg, hf⟩
  · rw [h0, Nat.mul_zero] at hp
    exact absurd hp not_inRange_zero
  · have h' := (inRange_iff hnw).mp hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact ⟨hf i hi, fun h => not_in_apart hnw base_nw hg hp h⟩

theorem BufE.nw (hb : BufE es m d G) : NoWrap G (es * nIn m) := by
  rcases hb with h0 | ⟨h, -⟩
  · rw [h0, Nat.mul_zero]; unfold NoWrap; exact Nat.le_of_lt (by simpa using G.isLt)
  · exact h

theorem BufE.map (hb : BufE es m d G) : Mapped d.dmem G (es * nIn m) := by
  rcases hb with h0 | ⟨-, h, -⟩
  · rw [h0, Nat.mul_zero]; exact fun _ h => absurd h (by omega)
  · exact h

end

section
variable [XHostV] [AllocModel] {Q : SlotsFam} {fsz c : Nat} {m d : MachineData} {G : BitVec 64}

/-- Range `0..n`'s outputs are the buffer's `es n` bytes. -/
theorem SD.out0 (hL : Q.Laws) (hD : SD Q fsz c m d G) {p : BitVec 64} :
    (Q.F m).out d 0 (nOf d) p ↔ InRange G (Q.es * nIn m) p := by
  rw [hL.out, hD.buf, hD.n, Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_refl _, h⟩⟩

/-- Range `s..e`'s outputs inside the buffer. -/
theorem SD.outIn (hL : Q.Laws) (hD : SD Q fsz c m d G) {s e : Nat} {p : BitVec 64} (hs : s < e) (he : e ≤ nOf d)
    (h : (Q.F m).out d s e p) : InRange G (Q.es * nIn m) p := by
  have h2 := ((hL.out m d s e p).mp h).2
  rw [hD.buf] at h2
  exact slots_sub hD.bf.nw hs (hD.n ▸ he) h2

/-- **The data's bytes** (`cb + 8` from the call's RSP + 8): in the wrapper's stack window, apart from `dispatch`'s
window. -/
theorem SD.dataIn (hW : MCWin fsz c m) (hD : SD Q fsz c m d G) (hf : Q.cb + 16 ≤ fsz + 8) {p : BitVec 64}
    (hp : InRange (dataOf d) (Q.cb + 8) p) : InRange (winBase m fsz c) (stack + c + fsz + 8) p := by
  have := (frame_at hW hD.ent (o := 8) (n := Q.cb + 8) (by omega) (by omega)).2.2
  rw [hD.data] at hp
  exact this p hp

/-- **`dispatch`'s precondition's caller part** over a slots family. -/
theorem preF_of (hL : Q.Laws) (hok : Q.Ok fsz c m) (hW : MCWin fsz c m) (hro : ROk fsz c m (Q.ro m))
    (hD : SD Q fsz c m d G) (hf : Q.cb + 16 ≤ fsz + 8) {D : Nat} (hK : D + Q.S ≤ stack + c)
    (hwin : ∀ a, InRange (stackWin (D + (Q.F m).S) d) (D + (Q.F m).S + 8) a →
      InOuter (allocO m fsz c) a ∨ InRange (rspOf d) 8 a) : PreF D (Q.F m) d := by
  have hnw := hD.bf.nw
  have hnotRo : ∀ p, InRange G (Q.es * nIn m) p → ¬ (Q.F m).ro d p := fun p hp hr => by
    have hb := hD.bf.none hp
    rcases hok.ro d G hD p hr with h | ⟨x, hx, h⟩
    · have := hW.mapped (.inl (hD.dataIn hW hf h))
      rw [hb.1] at this
      cases this
    · have := mapped_at (hro.map x hx) (hro.nw x hx) h
      rw [hb.1] at this
      cases this
  refine ⟨fun p hp hx => ?_, fun s e p hs he h => ⟨(hD.out0 hL).mpr (hD.outIn hL hs he h),
    hnotRo p (hD.outIn hL hs he h)⟩, fun s1 e1 s2 e2 p h1 h12 h2 he hp1 hp2 => ?_, hok.tasks d G hD⟩
  · rcases hx with hx | hx
    · rcases hok.ro d G hD p hx with h | ⟨x, hx, h⟩
      · -- the data lies above the return address's slot, the window below it
        obtain ⟨-, fn, -⟩ := frame_at hW hD.ent (o := 8) (n := Q.cb + 8) (by omega) (by omega)
        have hsp := hW.win.sp
        unfold NoWrap at fn
        have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hD.ent.rsp, toNat_below (by omega)]
        rw [hL.S] at hp
        have hK0 : D + Q.S ≤ (rspOf d).toNat := by omega
        have hp' : InRange (rspOf d - BitVec.ofNat 64 (D + Q.S)) (D + Q.S + 8) p := hp
        rw [inRange_iff (by rw [toNat_below hK0]; omega), toNat_below hK0] at hp'
        rw [hD.data, inRange_iff fn, toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rcases win_in hW hD.ent (hwin p hp) with h' | h'
        · exact not_in_apart (hro.nw x hx) hW.win.nw (hro.win x hx) h h'
        · exact not_in_apart (hro.nw x hx) base_nw (hro.reg x hx) h h'
    · have hb := hD.bf.none ((hD.out0 hL).mp hx)
      rcases win_in hW hD.ent (hwin p hp) with h | h
      · have := hW.mapped (.inl h)
        rw [hb.1] at this
        cases this
      · exact hb.2 h
  · have q1 := ((hL.out m d s1 e1 p).mp hp1).2
    have q2 := ((hL.out m d s2 e2 p).mp hp2).2
    rw [hD.buf] at q1 q2
    exact slots_disj hnw h1 h12 h2 (hD.n ▸ he) q1 q2

/-- Back from `dispatch`: the header's capacity and pointer, the buffer, its slots' items. -/
def InvDQ (Q : SlotsFam) (al : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ word d.dmem (outOf m) = reg m .rsi ∧ (nIn m = 0 → ptrOf m d.dmem = BitVec.ofNat 64 al) ∧
    (0 < nIn m → Fresh m.dmem d.dmem (ptrOf m d.dmem) (Q.es * nIn m)) ∧
    ∀ i < nIn m, Q.R m i d.dmem (ptrOf m d.dmem + BitVec.ofNat 64 (Q.es * i))

/-- **Back from `dispatch`**: the header's capacity and pointer kept, the slots' items from the join, the buffer
fresh. -/
theorem afterDispQ (hL : Q.Laws) (hok : Q.Ok fsz c m) (hW : MCWin fsz c m) (hD : SD Q fsz c m d G) {al : Nat}
    (h0 : nIn m = 0 → G = BitVec.ofNat 64 al) (hcap : word d.dmem (outOf m) = reg m .rsi) (hptr : ptrOf m d.dmem = G)
    {D : Nat} (hK : D + Q.S ≤ stack + c) {d' : MachineData} (hq : DispatchKit.Post D (Q.F m) d d')
    {g : Nat → BitVec 64} (h18 : g 18 = reg m .rsi) : InvDQ Q al m g d' := by
  have hof : ∀ p, (Q.F m).out d 0 (nOf d) p → m.dmem.get? p = none := fun p h =>
    (hD.bf.none ((hD.out0 hL).mp h)).1
  have hK' : D + (Q.F m).S ≤ stack + c := by rw [hL.S]; exact hK
  have hh := fun p (hp : InRange (outOf m) 24 p) => post_header hW hD.ent hK' hof hq hp
  have hP : ptrOf m d'.dmem = G := by
    rw [← hptr]
    exact word_congr fun i hi => hh _ (inRange_off hW.oNw (o := 8) (by omega))
  refine ⟨h18, ?_, fun hn => hP.trans (h0 hn), fun hn => ?_, fun i hi => ?_⟩
  · rw [← hcap]
    exact word_congr fun i hi => hh _ (DispatchKit.inRange_self hW.oNw (by omega))
  · rcases hD.bf with h | ⟨hnw, hmap, hg, hf⟩
    · omega
    · rw [hP]
      exact ⟨hnw, hf, hmap.of_kept hq.2.2.2.1, hg⟩
  · rw [hP]
    exact hok.join d d' G hD hq.1 i hi

open X86.End (numThreadsAddr inTaskAddr) in
/-- **`dispatch`'s inline entry** from the wrapper's ambient state, `IN_TASK` outside the header and `ro m`. -/
theorem inline_ofQ (hL : Q.Laws) (hok : Q.Ok fsz c m) (hW : MCWin fsz c m) (ha : Amb (stack + c + fsz) m)
    (hno : Apart numThreadsAddr 8 (outOf m) 24) (hio : ¬ InRange (outOf m) 24 (inTaskAddr m))
    (hit : ∀ x ∈ Q.ro m, ¬ InRange x.1 x.2 (inTaskAddr m)) (hD : SD Q fsz c m d G) (hf : Q.cb + 16 ≤ fsz + 8)
    {D : Nat} (hK : D + Q.S ≤ stack + c) : InlineEntry D (Q.F m) d := by
  have hia : inTaskAddr d = inTaskAddr m := by simp only [inTaskAddr, hD.ent.fs]
  have hsw : stackWin (stack + c + fsz) m = winBase m fsz c := rfl
  refine inline_of_amb hW ha hno hio hD.ent (by rw [hL.S]; exact hK) ?_ ?_
  · rw [hia]
    intro h
    rcases hok.ro d G hD _ h with h | ⟨x, hx, h⟩
    · exact ha.inTaskWin (by rw [hsw]; exact inRange_mono (hD.dataIn hW hf h) (Nat.le_refl _))
    · exact hit x hx h
  · intro h
    have := (hD.bf.none ((hD.out0 hL).mp h)).1
    rw [hia, ha.inTask] at this
    cases this

/-! ## The standard slots family -/

/-- **The standard slots family** over the wrapper's entry's read-only ranges `ro`: inputs the data's bytes and `ro`,
outputs the slots, range `s..e`'s result slot `t`'s item `Rd d t` (over `dispatch`'s entry `d`). -/
def slotsF (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (Rd : MachineData → Nat → DataMem → BitVec 64 → Prop) :
    Family where
  S := S
  ro := fun d p => InRange (dataOf d) (cb + 8) p ∨ ∃ x ∈ ro, InRange x.1 x.2 p
  out := fun d s e p =>
    e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) + BitVec.ofNat 64 (es * s)) (es * (e - s)) p
  post := fun d s e _ m1' => ∀ t, s ≤ t → t < e →
    Rd d t m1'.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 cb) + BitVec.ofNat 64 (es * t))

/-- **A standard slots family**: `slotsF` at every entry, the wrapper's item `R`. -/
def SlotsFam.std (S es cb : Nat) (task : Label) (ro : MachineData → List (BitVec 64 × Nat))
    (Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop) (cp : Bool := false) : SlotsFam :=
  { F := fun m => slotsF S es cb (ro m) Rd, S := S, es := es, cb := cb, task := task, ro := ro, R := R, cp := cp }

omit [XHostV] [AllocModel] in
theorem SlotsFam.std_laws {S es cb : Nat} {task : Label} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} {cp : Bool}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) : (SlotsFam.std S es cb task ro Rd R cp).Laws :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => Iff.rfl, hR⟩

omit [XHostV] [AllocModel] in
theorem inOffS {B : BitVec 64} {a b n : Nat} (ha : a ≤ b) (hb : b < a + n) :
    InRange (B + BitVec.ofNat 64 a) n (B + BitVec.ofNat 64 b) := by
  unfold InRange
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **A standard family's obligations** from the tasks' contracts (`hT`, the task's semantics) and its items: local to
their slot (`hloc`), the wrapper's `R` (`hRd`, e.g. the tables read the same). -/
theorem SlotsFam.std_ok {S es cb : Nat} {task : Label} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} {cp : Bool}
    (hT : ∀ d G, SD (SlotsFam.std S es cb task ro Rd R cp) fsz c m d G → Tasks (slotsF S es cb (ro m) Rd) d)
    (hloc : ∀ d i (dd dd' : DataMem) a,
      (∀ j < es, dd'.get? (a + BitVec.ofNat 64 j) = dd.get? (a + BitVec.ofNat 64 j)) → Rd d i dd a → Rd d i dd' a)
    (hRd : ∀ d G, SD (SlotsFam.std S es cb task ro Rd R cp) fsz c m d G → ∀ i dd a, Rd d i dd a → R m i dd a) :
    (SlotsFam.std S es cb task ro Rd R cp).Ok fsz c m where
  ro _ _ _ _ h := h
  tasks := hT
  join d d' G hD hj i hi := by
    have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
    refine hRd d G hD i _ _ (hj.each (Res := fun i dd => Rd d i dd (G + BitVec.ofNat 64 (es * i)))
      (fun s e m1 m1' _ _ _ hout t h1 h2 => ?_) (fun s e t dd dd' h1 h2 he hag hr => ?_) i (by rw [hD.n]; exact hi))
    · have := hout.1 t h1 h2
      rwa [hb] at this
    · refine hloc d t dd dd' _ (fun j hj => hag _ ⟨he, ?_⟩) hr
      show InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) + _) _ _
      rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have h3 : es * (t + 1) ≤ es * e := Nat.mul_le_mul_left _ h2
      have h4 : es * s + es * (e - s) = es * e := by rw [← Nat.mul_add]; congr 1; omega
      have h5 : es * s ≤ es * t := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_succ] at h3
      exact inOffS (by omega) (by omega)

end

end

end X86.Auto
