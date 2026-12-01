module

public import X86.Auto.PoolWrap

/-!
# A wrapper's tasks from the task's program theorem (the standard slots view)

`MCW.StdFam.hT` asks each wrapper's caller for the tasks' contracts in the family's own terms. Here the family is
the task's contract itself: `slotsT … TQ` (a range's result is the task's postcondition `TQ`), so `dispatch`'s
`Tasks` follow from the task's program theorem `Spec (Labels.label task) TP TQ` and what every task entry is
(`TaskEntry`, the standard slots view, stated at the wrapper's entry: its data, the read-only ranges as at the entry,
its slots, its stack apart from all three). The wrapper's caller gives `TaskOk`: `TP` at every task entry, and `TQ`
writing only the range's slots and its stack, the slots' items `R`. `MCW.specT` is a wrapper's contract with no
hypothesis but the task's program theorem.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.MallocKit
open X86.End (stackWin)

@[expose] public section

/-- **The tasks' family of a task contract**: inputs the data's bytes and `ro`, outputs the slots, a range's result
the task's postcondition `TQ`. -/
def slotsT (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (TQ : MachineData → MachineData → Prop) : Family where
  S := S
  ro := fun d p => InRange (dataOf d) (cb + 8) p ∨ ∃ x ∈ ro, InRange x.1 x.2 p
  out := fun d s e p =>
    e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) + BitVec.ofNat 64 (es * s)) (es * (e - s)) p
  post := fun _ _ _ m1 m1' => TQ m1 m1'

/-- The slots family of a task contract, the wrapper's item `R`. -/
def SlotsFam.ofTask (S es cb : Nat) (task : Label) (ro : MachineData → List (BitVec 64 × Nat))
    (TQ : MachineData → MachineData → Prop) (R : MachineData → Nat → DataMem → BitVec 64 → Prop) (cp : Bool := false) :
    SlotsFam :=
  { F := fun m => slotsT S es cb (ro m) TQ, S := S, es := es, cb := cb, task := task, ro := ro, R := R, cp := cp }

/-- Range `s..e`'s slots, from the buffer `G`. -/
abbrev slotsAt (es : Nat) (G : BitVec 64) (s e : Nat) (p : BitVec 64) : Prop :=
  InRange (G + BitVec.ofNat 64 (es * s)) (es * (e - s)) p

/-- **A task's entry over `s..e` from a wrapper entered at `m`** (the standard slots view): its range, its stack, its
data at RDI (the closure's `cb` bytes as at `m`'s RDX, the buffer `G` after them), the buffer's bytes not data
memory at `m` nor the registry's, range `s..e`'s slots data memory, the read-only ranges `ro` as at `m`, the stack
apart from the data, `ro` and the slots, the data apart from `ro` and the buffer. -/
structure TaskEntry [AllocModel] (cp : Bool) (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (m : MachineData) (s e : Nat)
    (G : BitVec 64) (m1 : MachineData) : Prop where
  lt : s < e
  le : e ≤ nIn m
  start : reg m1 .rsi = BitVec.ofNat 64 s
  stop : reg m1 .rdx = BitVec.ofNat 64 e
  stack : StackOk m1 S
  align : (rspOf m1).toNat % 16 = 8
  df : m1.df = false
  dMap : Mapped m1.dmem (reg m1 .rdi) (cb + 8)
  dNw : NoWrap (reg m1 .rdi) (cb + 8)
  clo : if cp = true then word m1.dmem (reg m1 .rdi) = reg m .rdx else
    ∀ i < cb, m1.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i)
  buf : word m1.dmem (reg m1 .rdi + BitVec.ofNat 64 cb) = G
  bNw : NoWrap G (es * nIn m)
  bNone : ∀ p, InRange G (es * nIn m) p → m.dmem.get? p = none ∧ ¬ InRange base size p
  bMap : Mapped m1.dmem (G + BitVec.ofNat 64 (es * s)) (es * (e - s))
  roAt : ∀ x ∈ ro, ∀ p, InRange x.1 x.2 p → m1.dmem.get? p = m.dmem.get? p
  stk : ∀ p, InRange (stackWin S m1) (S + 8) p →
    ¬ (InRange (reg m1 .rdi) (cb + 8) p ∨ (∃ x ∈ ro, InRange x.1 x.2 p) ∨ slotsAt es G s e p)
  dRo : ∀ p, InRange (reg m1 .rdi) (cb + 8) p → ¬ ∃ x ∈ ro, InRange x.1 x.2 p
  dSl : ∀ p, InRange (reg m1 .rdi) (cb + 8) p → ¬ InRange G (es * nIn m) p

/-- **The wrapper caller's facts about its tasks**: the task's precondition `TP` at every task entry; its
postcondition `TQ` writing only the range's slots and its stack, `Saved`, each slot's item `R`. -/
structure TaskOk [AllocModel] (cp : Bool) (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (TP : MachineData → Prop)
    (TQ : MachineData → MachineData → Prop) (R : MachineData → Nat → DataMem → BitVec 64 → Prop)
    (m : MachineData) : Prop where
  pre : ∀ s e G m1, TaskEntry cp S es cb ro m s e G m1 → TP m1
  post : ∀ s e G m1 m1', TaskEntry cp S es cb ro m s e G m1 → TQ m1 m1' →
    SameOutside m1.dmem m1'.dmem (fun p => slotsAt es G s e p ∨ InRange (stackWin S m1) S p) ∧ Saved m1 m1' ∧
      ∀ t, s ≤ t → t < e → R m t m1'.dmem (G + BitVec.ofNat 64 (es * t))

section
variable [XHostV] [AllocModel] {cp : Bool} {S es cb fsz c : Nat} {task : Label}
  {ro : MachineData → List (BitVec 64 × Nat)}
  {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
  {R : MachineData → Nat → DataMem → BitVec 64 → Prop} {m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

/-- **A task's entry is a `TaskEntry`**: from what `dispatch`'s entry knows (`SD`) and the task's `TaskIn`. -/
theorem taskEntry_of (hW : MCWin fsz c m) (hro : ROk fsz c m (ro m)) (hf : cb + 16 ≤ fsz + 8)
    (hD : SD (SlotsFam.ofTask S es cb task ro TQ R cp) fsz c m d G) (hs : s < e) (he : e ≤ nOf d)
    (hi : TaskIn (slotsT S es cb (ro m) TQ) d s e m1) : TaskEntry cp S es cb (ro m) m s e G m1 := by
  have hdi : reg m1 .rdi = dataOf d := hi.data
  have hda : dataOf d = rspOf d + BitVec.ofNat 64 8 := hD.data
  obtain ⟨fm, fn, fw⟩ := frame_at hW hD.ent (o := 8) (n := cb + 8) (by omega) (by omega)
  rw [← hda] at fm fn fw
  have hro' : ∀ p, (InRange (dataOf d) (cb + 8) p ∨ ∃ x ∈ ro m, InRange x.1 x.2 p) →
      m1.dmem.get? p = d.dmem.get? p := fun p h => hi.shared p (.inl h)
  have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
  have hout : ∀ p, slotsAt es G s e p → m1.dmem.get? p = d.dmem.get? p := fun p h =>
    hi.shared p (.inr (show e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) +
      BitVec.ofNat 64 (es * s)) (es * (e - s)) p by rw [hb]; exact ⟨he, h⟩))
  have hsh : ∀ p, InRange (dataOf d) (cb + 8) p → m1.dmem.get? p = d.dmem.get? p := fun p h => hro' p (.inl h)
  have hn : nOf d = nIn m := hD.n
  refine ⟨hs, hn ▸ he, hi.start, hi.stop, hi.stack, hi.align, hi.df, ?_, hdi ▸ fn, ?_, ?_, hD.bf.nw,
    fun p hp => hD.bf.none hp, ?_, fun x hx p hp => ?_, fun p hp h => ?_, fun p hp h => ?_, fun p hp h => ?_⟩
  · intro i hi'
    rw [hdi, hsh _ (DispatchKit.inRange_self fn hi')]
    exact fm i hi'
  · have hclo : if cp = true then word d.dmem (dataOf d) = reg m .rdx else
        ∀ i < cb, d.dmem.get? (dataOf d + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) := hD.clo
    by_cases hcp : cp = true
    · simp only [hcp, ↓reduceIte] at hclo ⊢
      rw [hdi, ← hclo]
      exact word_congr fun i hi' => hsh _ (DispatchKit.inRange_self fn (by omega))
    · simp only [hcp] at hclo ⊢
      intro i hi'
      rw [hdi, hsh _ (DispatchKit.inRange_self fn (by omega))]
      exact hclo i hi'
  · rw [hdi, ← hb]
    exact word_congr fun i hi' => hsh _ (inRange_off fn (by omega))
  · intro i hi'
    have hnw : NoWrap G (es * nIn m) := hD.bf.nw
    have he' : e ≤ nIn m := hn ▸ he
    unfold NoWrap at hnw
    have h1 : es * s + es * (e - s) ≤ es * nIn m := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hG := G.isLt
    have hnw' : NoWrap (G + BitVec.ofNat 64 (es * s)) (es * (e - s)) := by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [hout _ (DispatchKit.inRange_self hnw' hi'), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hlt : es * s + i < es * nIn m := by omega
    exact (hD.bf.map : Mapped d.dmem G (es * nIn m)) _ hlt
  · rw [hro' p (.inr ⟨x, hx, hp⟩)]
    exact hro.same hW hD.ent hx hp
  · have hap := hi.apart p hp
    rcases h with h | h | h
    · exact hap (.inl (show InRange (dataOf d) (cb + 8) p ∨ _ from .inl (hdi ▸ h)))
    · exact hap (.inl (show _ ∨ ∃ x ∈ ro m, InRange x.1 x.2 p from .inr h))
    · exact hap (.inr (show e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) +
        BitVec.ofNat 64 (es * s)) (es * (e - s)) p by rw [hb]; exact ⟨he, h⟩))
  · obtain ⟨x, hx, h⟩ := h
    exact not_in_apart (hro.nw x hx) hW.win.nw (hro.win x hx) h (fw p (hdi ▸ hp))
  · have := hW.mapped (.inl (fw p (hdi ▸ hp)))
    rw [(hD.bf.none h).1] at this
    cases this

/-- **A task family's obligations** from the task's program theorem and the caller's `TaskOk`. -/
theorem SlotsFam.ofTask_ok (hW : MCWin fsz c m) (hro : ROk fsz c m (ro m)) (hf : cb + 16 ≤ fsz + 8)
    (ht : Spec (Labels.label task) TP TQ) (hT : TaskOk cp S es cb (ro m) TP TQ R m)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    (SlotsFam.ofTask S es cb task ro TQ R cp).Ok fsz c m where
  ro _ _ _ _ h := h
  tasks d G hD := by
    have hc : callOf d = Labels.label task := by
      unfold callOf
      rw [hD.call]
      exact Int64.ofBitVec_toBitVec _
    refine tasks_of (hc ▸ ht) (fun s e m1 hs he hi => hT.pre s e G m1 (taskEntry_of hW hro hf hD hs he hi))
      fun s e m1 m1' hs he hi hq => ?_
    obtain ⟨hfr, hsv, -⟩ := hT.post s e G m1 m1' (taskEntry_of hW hro hf hD hs he hi) hq
    have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
    refine ⟨hq, hfr.mono fun p hp => ?_, hsv⟩
    rcases hp with hp | hp
    · exact .inl (show e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) +
        BitVec.ofNat 64 (es * s)) (es * (e - s)) p by rw [hb]; exact ⟨he, hp⟩)
    · exact .inr hp
  join d d' G hD hj i hi := by
    have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
    have hn : nOf d = nIn m := hD.n
    refine hj.each (Res := fun i dd => R m i dd (G + BitVec.ofNat 64 (es * i)))
      (fun s e m1 m1' hs he hin hout t h1 h2 =>
        (hT.post s e G m1 m1' (taskEntry_of hW hro hf hD hs he hin) hout.1).2.2 t h1 h2)
      (fun s e t dd dd' h1 h2 he hag hr => ?_) i (by rw [hn]; exact hi)
    refine hR m t dd dd' _ (fun j hj => hag _ ⟨he, ?_⟩) hr
    show InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) + _) _ _
    rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h3 : es * (t + 1) ≤ es * e := Nat.mul_le_mul_left _ h2
    have h4 : es * s + es * (e - s) = es * e := by rw [← Nat.mul_add]; congr 1; omega
    have h5 : es * s ≤ es * t := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_succ] at h3
    exact inOffS (by omega) (by omega)

end

/-- **A wrapper's precondition over a task contract**: `MCPreI` over the task's family, the caller's `TaskOk`. -/
structure MCPreT [XHostV] [AllocModel] (W : MCW) (S es cb : Nat) (task : Label)
    (ro : MachineData → List (BitVec 64 × Nat)) (TP : MachineData → Prop) (TQ : MachineData → MachineData → Prop)
    (R : MachineData → Nat → DataMem → BitVec 64 → Prop) (D : Nat) (m : MachineData) : Prop where
  toPre : MCPreI W (SlotsFam.ofTask S es cb task ro TQ R W.cp) D m
  tasks : TaskOk W.cp S es cb (ro m) TP TQ R m

section
variable [XHostV] [AllocModel] {W : MCW} {k D S es cb : Nat} {task : Label}
  {ro : MachineData → List (BitVec 64 × Nat)} {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
  {R : MachineData → Nat → DataMem → BitVec 64 → Prop}

/-- **A wrapper over a task contract, on one thread**: from the task's program theorem, items `R` local to their
slot. -/
theorem MCW.specT (hp : Placed W.code k) (hx : ExtFs) (hok : W.ok es cb task = true)
    (hd : DispatchKit.DispatchSpecI D) (ht : Spec (Labels.label task) TP TQ)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide)) :
    Spec (Host.addrOf k) (MCPreT W S es cb task ro TP TQ R D) (MCPostL es W.al W.fsz (D + S) R) :=
  MCW.specI (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hp hx hok ⟨fun _ => rfl, fun _ _ _ _ _ => Iff.rfl, hR⟩
    hd (fun _ h => h.toPre) (fun _ h => SlotsFam.ofTask_ok h.toPre.toPre.w h.toPre.toPre.ro
      (MCW.facts (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hok).cbf ht h.tasks hR) hmal hra hpm

end

end

end X86.Auto
