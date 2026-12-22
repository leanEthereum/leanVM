module

public import NativeRustcVmX64.Bus.AccumulateSide.Keep

/-! The table-turn invariant and the common geometry of its calls. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

@[expose] public section

abbrev localAt (m0 : MachineData) (o : Nat) := off (fb m0) (o + 8)
abbrev formSide (m0 : MachineData) := off (reg m0 .rsi) (formBufBytes * (reg m0 .rcx).toNat)
abbrev formSlot (m0 : MachineData) (o : Nat) :=
  off (reg m0 .rsi) (formBufBytes * (3 * o + (reg m0 .rcx).toNat))

variable [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}

/-- The word values at table `j`; stack offsets are spelled as in the assembly. -/
def TV (_h : Pre L rows bl Fm SL m0) (j : Nat) : Nat → UInt64
  | 0 => (16 * bl.length).toUInt64
  | 1 => .ofBitVec (reg m0 .rdx)
  | 2 => (knA SL m0 (cA SL m0)).c1
  | 3 => (knA SL m0 (cA SL m0)).c2
  | 4 => (knA SL m0 (cA SL m0)).c0
  | 5 => .ofBitVec (reg m0 .rdi)
  | 6 => .ofBitVec (formSide m0)
  | 7 => .ofBitVec (reg m0 .r8)
  | 8 => .ofBitVec (off (reg m0 .rdx) 8)
  | 9 => (16 * j).toUInt64
  | 10 => (stA L rows bl Fm SL m0 j).2.c0
  | 11 => (stA L rows bl Fm SL m0 j).2.c1
  | 12 => (stA L rows bl Fm SL m0 j).2.c2
  | 13 => (onesT SL (ptA m0) j).c0
  | 14 => (onesT SL (ptA m0) j).c1
  | 15 => (onesT SL (ptA m0) j).c2
  | 16 => .ofBitVec (localAt m0 208)
  | 17 => 0
  | 18 => 8
  | 19 => .ofBitVec (stackArg m0 7)
  | 20 => .ofBitVec (stackArg m0 8)
  | 21 => (onesT SL (ptA m0) (j + 1)).c0
  | 22 => (onesT SL (ptA m0) (j + 1)).c1
  | 23 => (onesT SL (ptA m0) (j + 1)).c2
  | 27 => (bkA L rows bl j).owner.toUInt64
  | 29 => (fmA L rows bl m0 j).size.toUInt64
  | 31 => twA (4 * (bkA L rows bl j).owner + 2)
  | 32 => twA (4 * (bkA L rows bl j).owner + 3)
  | 33 => .ofBitVec (rodataAddr .padding + BitVec.ofNat 64 (24 * (twA (4 * (bkA L rows bl j).owner + 2)).toNat))
  | _ => 0

def DTableCore : List (Sym × Nat) :=
  [(Lw 56, 0), (Lw 72, 1), (Lw 104, 2), (Lw 112, 3), (Lw 120, 4), (Lw 128, 5),
    (Lw 136, 6), (Lw 144, 7), (Lw 152, 8)]

def DTableHead : List (Sym × Nat) :=
  DTableCore ++ [(Rg .r15, 9), (Rg .rax, 10), (Rg .r9, 11), (Rg .rsi, 12),
    (Rg .r13, 13), (Rg .rbp, 14), (Rg .rbx, 15), (Rg .rdi, 16), (Rg .r8, 17),
    (Rg .r10, 18), (Rg .r11, 19), (Rg .r14, 20)]

def DTablePad : List (Sym × Nat) := [(Lw 80, 12), (Lw 88, 11), (Lw 96, 10)]
def DTableOnes : List (Sym × Nat) := [(Rg .r13, 21), (Rg .rbp, 22), (Rg .rbx, 23)]

def DSelector : List (Sym × Nat) := DTableCore ++ DTablePad ++
  [(Rg .r13, 13), (Rg .rbp, 14), (Rg .rbx, 15), (Rg .r15, 9), (Rg .r14, 16)]

def DBlockForm : List (Sym × Nat) := DTableCore ++ DTablePad ++ DTableOnes ++ [(Rg .r15, 9), (Rg .r14, 16)]

def DOwner : List (Sym × Nat) := DTableCore ++ DTablePad ++ DTableOnes ++ [(Rg .r15, 9), (Rg .r14, 27), (Rg .rcx, 16)]

def DAdded : List (Sym × Nat) := DTableCore ++ DTablePad ++ DTableOnes ++
  [(Lw 64, 9), (Lw 16, 31), (Lw 8, 32), (Rg .r14, 27), (Rg .r12, 8), (Rg .r15, 29)]

def DPadded : List (Sym × Nat) := DTableCore ++ DTablePad ++ DTableOnes ++
  [(Lw 64, 9), (Lw 16, 33), (Lw 8, 32), (Rg .r12, 8), (Rg .r15, 29), (Rg .r14, 20)]

def DAddedProduct : List (Sym × Nat) := DTableCore ++ DTablePad ++ DTableOnes ++ [(Lw 64, 9), (Rg .r14, 20)]

/-- At the head or just after the closing turn. The scratch need not hold any particular form. -/
structure TableAt (h : Pre L rows bl Fm SL m0) (j : Nat) (m : MachineData) : Prop where
  st : St m0 (outs m0) (TV h j) DTableHead 8 m
  forms : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1

abbrev TableDone (h : Pre L rows bl Fm SL m0) (m : MachineData) := TableAt h bl.length m

end

public section

variable [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 m : MachineData}

omit [Kraken.Labels] in
theorem table_slot (a : BitVec 64) (o s : Nat) :
    off (off a (formBufBytes * s)) (23736 * o) = off a (formBufBytes * (3 * o + s)) := by
  rw [off_off, show formBufBytes = 7912 from rfl]
  congr 1
  omega

omit [Kraken.Labels] in
theorem stA_succ_fst (j : Nat) : (stA L rows bl Fm SL m0 (j + 1)).1 =
    (stA L rows bl Fm SL m0 j).1.modify (bkA L rows bl j).owner (fun row ↦
      row.modify (reg m0 .rcx).toNat fun f ↦ f.addScaled (fmA L rows bl m0 j) (tsel SL (ptA m0) j)) := by
  unfold stA
  rw [stAt_succ]; rfl

omit [Kraken.Labels] in
theorem stA_succ_snd (j : Nat) : (stA L rows bl Fm SL m0 (j + 1)).2 =
    (stA L rows bl Fm SL m0 j).2 +
      tsel SL (ptA m0) j * pwA L rows bl m0 j * (evA L rows bl m0 j + 1) := by
  unfold stA
  rw [stAt_succ]; rfl

theorem table_owner (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    (bkA L rows bl j).owner = bl[j].owner ∧ (bkA L rows bl j).owner < 6 := by
  unfold bkA
  rw [BA_getD L rows bl hj]
  have ho := (h.bown _ (List.getElem_mem hj)).1
  rw [show nTables = 6 by decide +kernel] at ho
  exact ⟨rfl, ho⟩

/-- The owner's form of the side after a turn. -/
theorem table_slot_succ (h : Pre L rows bl Fm SL m0) (j : Nat) (ho : (bkA L rows bl j).owner < 6) :
    slotOf (stA L rows bl Fm SL m0 (j + 1)).1 (bkA L rows bl j).owner (reg m0 .rcx).toNat =
      (slotOf (stA L rows bl Fm SL m0 j).1 (bkA L rows bl j).owner (reg m0 .rcx).toNat).addScaled
        (fmA L rows bl m0 j) (tsel SL (ptA m0) j) := by
  rw [stA_succ_fst, slotOf_modify]
  obtain ⟨g1, g2⟩ := sta_shape h j
  have hoS : (bkA L rows bl j).owner < (stA L rows bl Fm SL m0 j).1.size := by rw [g1]; exact ho
  have hs : (reg m0 .rcx).toNat < ((stA L rows bl Fm SL m0 j).1.getD (bkA L rows bl j).owner #[]).size := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hoS, Option.getD_some, g2 _ hoS]
    exact h.side
  rw [ite_eq_left ⟨rfl, rfl, hoS, hs⟩]

theorem local_arg (h : Pre L rows bl Fm SL m0) {V D} (hs : St m0 (outs m0) V D 0 m)
    {Nc o : Nat} (hle : F + Nc ≤ N) (ho : o + 8 + 24 ≤ F) : EWArgOk m (localAt m0 o) Nc :=
  hs.slotArg h hle (j := o+8) (by omega) ho

omit [Kraken.Labels] in
/-- Unfolding cubic addition at its three stored limbs. -/
theorem ew_add_words (x y : EW) : x + y = ⟨x.c0 ^^^ y.c0, x.c1 ^^^ y.c1, x.c2 ^^^ y.c2⟩ := rfl

/-- Track a fixed frame word in an environment extended with read-only inputs. -/
theorem table_load {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {vs : Nat → BitVec 64}
    {V D} (h : Holds [(fb m0, F + 8)] V D m) {o i : Nat} (hi : (Lw o, i) ∈ D) :
    (envRo m0 m rest ret vs).load 0 (o + 8) 8 = (V i).toBitVec := by
  change (Env.ofMachine m [(fb m0, F + 8)]).load 0 (o+8) 8 = _
  exact h.load (r := 0) hi

omit [Kraken.Labels] in
theorem table_u64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt h

omit [Kraken.Labels] in
theorem table_add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

omit [Kraken.Labels] in
theorem table_xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem table_holds_reg {rs : List (BitVec 64 × Nat)} {V : Nat → UInt64} {D : List (Sym × Nat)}
    {r : Reg64} {i : Nat} (h : m.regs.get64 r = (V i).toBitVec) (hD : Holds rs V D m) :
    Holds rs V ((Rg r, i) :: D) m :=
  holds_cons (by unfold tval; rw [Sym.eval, Env.ofMachine_regs, h]) hD

end

public section
variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}

/-- A leaf writing one cubic element into the table frame. -/
theorem table_call_local (h : Pre L rows bl Fm SL m0) {env : Env} {st : MachineState}
    {l : Label} {next : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {D V} {Nc o : Nat} (hst : St m0 (outs m0) V D 0 st.data) (hle : F + Nc ≤ N)
    (ho : o + 8 + 24 ≤ 240) (hD : D.all (fun p ↦ callOk (o + 8) 24 p.1) = true)
    (hspec : Spec (Kraken.Labels.label! l) P Q) (hpc : PcOk env (.call l) next st) (hpre : P st.data)
    (hpost : ∀ m', Q st.data m' → Changes st.data m' Nc (localAt m0 o) 24 ∧ Saved st.data m')
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) V D 8 m' → Q st.data m' →
      NativeRustcVm.SameOutside st.data.dmem m'.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data Nc) Nc q ∨
        NativeRustcVm.InRange (localAt m0 o) 24 q ∨ False) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have post : ∀ m', Q st.data m' →
      NativeRustcVm.SameOutside st.data.dmem m'.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data Nc) Nc q ∨
        NativeRustcVm.InRange (localAt m0 o) 24 q ∨ False) ∧ Saved st.data m' := fun m' hq ↦
    let ⟨hs, hsv⟩ := hpost m' hq
    ⟨NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim (.inr ∘ .inl) .inl, hsv⟩
  exact St.call h hst hle ho hD hspec hpc hpre (W := fun _ ↦ False) (fun _ hz ↦ hz.elim) post
    fun m' hs hq ↦ cont m' hs hq (post m' hq).1

end

end NativeRustcVmX64.Bus.AccumulateSide
