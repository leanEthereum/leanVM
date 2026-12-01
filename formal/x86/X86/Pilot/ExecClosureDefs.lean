module

public import X86.Pilot.ExecErrorNew

/-!
# `execute_scalars`' error closures: the model

`m.put(..).map_err(|f| fail(0, *f))` and `next.map_err(|fault| fail(pc, *fault))` in `cpu::execute::execute_scalars`
(`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`), with `fail = |pc, fault| ExecError::new(program, pc, fault)`:
the boxed fault moved out onto the stack, `ExecError::new`, the box freed by a tail jump. `closure#2` has `pc` 0 and
the box in RDX, `closure#5` `pc` in EDX and the box in RCX. The model is `ExecError::new`'s, read at `view m pc` (the
entry with RDX holding `pc`). This module: the contract, and `ExecError::new`'s model over two machines that agree
on the bytes it reads (`Agree`).
-/

namespace X86.Pilot.ExecClosure

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.ExecErrorNew (outOf progOf pcOf fpOf cntOf entA startOf lenOf hit nameP nameL spOf slOf lineA lineOf
  Name anonB)

@[expose] public section

/-- The entry with RDX holding `pc`: where `ExecError::new`'s model reads its arguments. -/
def view (m : MachineData) (pc : BitVec 64) : MachineData := { m with regs := m.regs.set64 .rdx pc }

theorem view_dmem (m : MachineData) (pc : BitVec 64) : (view m pc).dmem = m.dmem := rfl
theorem view_prog (m : MachineData) (pc : BitVec 64) : progOf (view m pc) = progOf m := rfl
theorem view_out (m : MachineData) (pc : BitVec 64) : outOf (view m pc) = outOf m := rfl
theorem view_pc (m : MachineData) (pc : BitVec 64) : pcOf (view m pc) = pc.toNat % 2 ^ 32 := rfl

/-- The bytes `ExecError::new`'s model reads: the program's 96, `fn_ranges`, and the line when there is one. -/
def Reads (b : MachineData) (x : BitVec 64) : Prop :=
  InRange (progOf b) 96 x ∨ InRange (fpOf b) (32 * cntOf b) x ∨ (pcOf b < slOf b ∧ InRange (lineA b) 4 x)

/-- `a` reads as `b`: the same program and `pc`, the same bytes where the model reads. -/
structure Agree (a b : MachineData) : Prop where
  prog : progOf a = progOf b
  pc : pcOf a = pcOf b
  pnw : NoWrap (progOf b) 96
  fnw : NoWrap (fpOf b) (32 * cntOf b)
  lnw : pcOf b < slOf b → NoWrap (lineA b) 4
  mem : ∀ x, Reads b x → a.dmem.get? x = b.dmem.get? x

theorem inR {p : BitVec 64} {n o i : Nat} (hnw : NoWrap p n) (h : o + i < n) :
    InRange p n (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  range_omega

section
variable {a b : MachineData} (h : Agree a b)
include h

theorem Agree.progW {o : Nat} (ho : o + 8 ≤ 96) :
    word a.dmem (progOf a + BitVec.ofNat 64 o) = word b.dmem (progOf b + BitVec.ofNat 64 o) := by
  rw [h.prog]
  exact word_congr fun i hi => h.mem _ (.inl (inR h.pnw (by omega)))

theorem Agree.fp : fpOf a = fpOf b := h.progW (o := 56) (by decide)
theorem Agree.cnt : cntOf a = cntOf b := by unfold cntOf; rw [h.progW (o := 64) (by decide)]
theorem Agree.sp : spOf a = spOf b := h.progW (o := 80) (by decide)
theorem Agree.sl : slOf a = slOf b := by unfold slOf; rw [h.progW (o := 88) (by decide)]
theorem Agree.ent (j : Nat) : entA a j = entA b j := by unfold entA; rw [h.fp]

theorem Agree.entW {j o w : Nat} (hj : j < cntOf b) (ho : o + w ≤ 32) :
    wordN a.dmem (entA a j + BitVec.ofNat 64 o) w = wordN b.dmem (entA b j + BitVec.ofNat 64 o) w := by
  rw [h.ent]
  have hf := h.fnw
  unfold NoWrap at hf
  refine wordN_congr fun i hi => h.mem _ (.inr (.inl ?_))
  unfold entA
  range_omega

theorem Agree.entW8 {j o : Nat} (hj : j < cntOf b) (ho : o + 8 ≤ 32) :
    word a.dmem (entA a j + BitVec.ofNat 64 o) = word b.dmem (entA b j + BitVec.ofNat 64 o) := by
  rw [h.ent]
  have hf := h.fnw
  unfold NoWrap at hf
  refine word_congr fun i hi => h.mem _ (.inr (.inl ?_))
  unfold entA
  range_omega

theorem Agree.nameP {j : Nat} (hj : j < cntOf b) : nameP a j = nameP b j := h.entW8 hj (o := 8) (by decide)
theorem Agree.nameL {j : Nat} (hj : j < cntOf b) : nameL a j = nameL b j := h.entW8 hj (o := 16) (by decide)

theorem Agree.hit {j : Nat} (hj : j < cntOf b) : hit a j ↔ hit b j := by
  unfold ExecErrorNew.hit startOf lenOf
  rw [h.entW hj (o := 24) (w := 4) (by decide),
    h.entW hj (o := 28) (w := 4) (by decide), h.pc]

theorem Agree.lineA : ExecErrorNew.lineA a = ExecErrorNew.lineA b := by
  unfold ExecErrorNew.lineA; rw [h.sp, h.pc]

theorem Agree.line : lineOf a = lineOf b := by
  unfold lineOf
  rw [h.pc, h.sl]
  split
  · rename_i hl
    have hn := h.lnw hl
    unfold NoWrap at hn
    rw [h.lineA, wordN_congr fun i hi => h.mem _ (.inr (.inr ⟨hl, by range_omega⟩))]
  · rfl

variable [XHostV] in
theorem Agree.name {src L : BitVec 64} : Name a src L ↔ Name b src L := by
  unfold Name
  rw [h.cnt]
  constructor
  · rintro (⟨J, hJ, hh, hm, hs, hL⟩ | ⟨hn, hs, hL⟩)
    · exact .inl ⟨J, hJ, (h.hit hJ).mp hh, fun j hj => fun hb => hm j hj ((h.hit (by omega)).mpr hb),
        hs.trans (h.nameP hJ), hL.trans (h.nameL hJ)⟩
    · exact .inr ⟨fun j hj hb => hn j hj ((h.hit hj).mpr hb), hs, hL⟩
  · rintro (⟨J, hJ, hh, hm, hs, hL⟩ | ⟨hn, hs, hL⟩)
    · exact .inl ⟨J, hJ, (h.hit hJ).mpr hh, fun j hj => fun ha => hm j hj ((h.hit (by omega)).mp ha),
        hs.trans (h.nameP hJ).symm, hL.trans (h.nameL hJ).symm⟩
    · exact .inr ⟨fun j hj ha => hn j hj ((h.hit hj).mp ha), hs, hL⟩

end

variable [AllocModel]

/-- `ExecError::new`'s red zone, at the closure's entry. -/
def Zw (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 184

/-- Bytes the closure reads: mapped, not wrapping, apart from the stack window, the red zone and the registry. -/
structure Src (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  w : Apart a n (WR 144 m) (stack + 184)
  z : Apart a n (Zw m) 48
  g : Apart a n base size

variable [XHostV]

/-- The precondition: `ExecError::new`'s at `view m pc` over the closure's stack (`RStk 144`: `ExecError::new`'s
window, the frame and the return address) and red zone, each source apart from both; the box 56 bytes, nonnull, live,
apart from `out`. -/
structure Pre (pc box : BitVec 64) (m : MachineData) : Prop where
  stk : RStk 144 m
  al : (rspOf m).toNat % 16 = 8
  zLo : 184 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (Zw m) 48
  zNw : NoWrap (Zw m) 48
  zG : Apart (Zw m) 48 base size
  out : Src m (outOf m) 88
  prog : Src m (progOf m) 96
  bx : Src m box 56
  nz : box ≠ 0
  own : live m.dmem box = some 56
  bo : Apart box 56 (outOf m) 88
  fns : Src m (fpOf (view m pc)) (32 * cntOf (view m pc))
  nLen : ∀ j < cntOf (view m pc), (nameL (view m pc) j).toNat < 2 ^ 63
  names : ∀ j < cntOf (view m pc), Src m (nameP (view m pc) j) (nameL (view m pc) j).toNat
  anon : Src m anonB 12
  line : pcOf (view m pc) < slOf (view m pc) → Src m (lineA (view m pc)) 4 ∧
    Apart (lineA (view m pc)) 4 (progOf m) 96

/-- The postcondition: `out` is `ExecError::new(program, pc, *box)` as `ExecErrorNew.Post` states it at `view m pc`
(the name's block fresh and live when nonempty, the fault the box's seven words); the box freed (its bytes no longer
data memory, its entry gone); every other entry, and every byte outside `out`, the name's block, the box, the
registry, the window and the red zone, as it was; the callee-saved registers kept. -/
def Post (pc box : BitVec 64) (m m' : MachineData) : Prop :=
  (∃ src L, Name (view m pc) src L ∧ word m'.dmem (outOf m) = L ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = L ∧
    (L = 0 → word m'.dmem (outOf m + BitVec.ofNat 64 8) = 1 ∧ ∀ q, q ≠ box → live m'.dmem q = live m.dmem q) ∧
    (L ≠ 0 → Fresh m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat ∧
      bytesOf m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat = bytesOf m.dmem src L.toNat ∧
      live m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) = some L.toNat ∧
      ∀ q, q ≠ box → q ≠ word m'.dmem (outOf m + BitVec.ofNat 64 8) → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 88 a ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat a ∨ InRange box 56 a ∨ InRange base size a ∨
      InRange (WR 144 m) (stack + 176) a ∨ InRange (Zw m) 40 a)) ∧
  (∀ j < 7, word m'.dmem (outOf m + BitVec.ofNat 64 (24 + 8 * j)) = word m.dmem (box + BitVec.ofNat 64 (8 * j))) ∧
  wordN m'.dmem (outOf m + BitVec.ofNat 64 80) 4 = BitVec.ofNat 64 (pcOf (view m pc)) ∧
  wordN m'.dmem (outOf m + BitVec.ofNat 64 84) 4 = lineOf (view m pc) ∧
  live m'.dmem box = none ∧ (∀ i < 56, m'.dmem.get? (box + BitVec.ofNat 64 i) = none) ∧
  SavedOut m m' (InRange box 56)

end

end X86.Pilot.ExecClosure
