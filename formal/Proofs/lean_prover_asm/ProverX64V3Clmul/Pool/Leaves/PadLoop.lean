module

public import ProverX64V3Clmul.Pool.Leaves.LoopWalks
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# `build_leaves`' trampoline: a padding's loop

The products' slots past `live` set to `F192::ONE` (a `PadLoop` whose walk state and walk are
`PadLoop.Ok` and `PadLoop.Walk`): from the offset `o` to the end `E`, each iteration copies
`F192::ONE`'s 24 bytes to the slot at `o` and adds 24 to `o` until it is `E`.

- `PadHead P R E o d`: the machine state at the loop's head, RSP `R`;
- `pad_iter`: one iteration;
- `padLoop_spec`: from the head at `o`, the loop's exit with every slot from `o` to `E` holding
  `F192::ONE`'s bytes (`oneByte`), memory written only there, the registers but RAX kept.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Witness.X64.Tramp (add_ofNat_add toNat_add_ofNat_of)

@[expose] public section

/-- Byte `j` of `F192::ONE`'s 24: its limbs `1`, `0`, `0`. -/
def oneByte (j : Nat) : UInt8 := byteOf (BitVec.ofNat 64 (if j / 8 = 0 then 1 else 0)) (j % 8)

/-- The padding's ghosts: RSP (90), the slot's offset (91), the end (92). -/
def padVars (R : BitVec 64) (E o : Nat) (j : Nat) : BitVec 64 :=
  if j = 90 then R else if j = 91 then BitVec.ofNat 64 o else if j = 92 then BitVec.ofNat 64 E else 0

/-- The slot at offset `o` from RSP `R`. -/
def padSlot (P : PadLoop) (R : BitVec 64) (o : Nat) : BitVec 64 := R + BitVec.ofNat 64 (P.o0 + o)

/-- `F192::ONE`'s address. -/
def oneA [Kraken.Labels] : BitVec 64 := (Kraken.label! oneL).toBitVec

/-- The padding's environment. -/
def padEnv [Kraken.Labels] (P : PadLoop) (d : MachineData) (R : BitVec 64) (E o : Nat) : Env :=
  (padT P.bnd P.o0).env d [(padSlot P R o, 24), (oneA, 24)] (padVars R E o)

/-- **The padding's head** at offset `o` to the end `E`, RSP `R`: the registers; `E - o` a positive
multiple of 24; the slots from `o` mapped, not wrapping, apart from `F192::ONE`'s bytes, which are
in place. -/
structure PadHead [Kraken.Labels] (P : PadLoop) (R : BitVec 64) (E o : Nat) (d : MachineData) : Prop where
  rsp : d.regs.get64 .rsp = R
  rax : d.regs.get64 .rax = BitVec.ofNat 64 o
  bnd : d.regs.get64 P.bnd = BitVec.ofNat 64 E
  oE : o + 24 ≤ E
  mod : (E - o) % 24 = 0
  Elt : E < 2 ^ 64
  slots : Mapped d.dmem (padSlot P R o) (E - o)
  slotsNoWrap : NoWrap (padSlot P R o) (E - o)
  one : ∀ i < 24, d.dmem.get? (oneA + BitVec.ofNat 64 i) = some (oneByte i)
  oneNoWrap : NoWrap oneA 24
  apart : Apart (padSlot P R o) (E - o) oneA 24

/-- What a padding keeps: the registers but RAX, and the direction flag. -/
def PadKeep (d d' : MachineData) : Prop :=
  (∀ r, r ≠ .rax → d'.regs.get64 r = d.regs.get64 r) ∧ d'.df = d.df

end

public section

theorem PadKeep.trans {a b c : MachineData} (h1 : PadKeep a b) (h2 : PadKeep b c) : PadKeep a c :=
  ⟨fun r h ↦ (h2.1 r h).trans (h1.1 r h), h2.2.trans h1.2⟩

theorem padSlot_next (P : PadLoop) (R : BitVec 64) (o i : Nat) :
    padSlot P R o + BitVec.ofNat 64 (24 + i) = padSlot P R (o + 24) + BitVec.ofNat 64 i := by
  unfold padSlot
  rw [add_ofNat_add, add_ofNat_add]
  congr 2
  omega

theorem oneByte_word (k i : Nat) (hi : i < 8) :
    oneByte (8 * k + i) = byteOf (BitVec.ofNat 64 (if k = 0 then 1 else 0)) i := by
  unfold oneByte
  rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]

theorem PadLoop.keep {P : PadLoop} (hP : P.Ok) {r : Reg64} (hr : r ≠ .rax) :
    P.S0.reg r = (padT P.bnd P.o0).S.reg r :=
  (hP.2.1 r (mem_allRegs r)).resolve_left hr

section
variable [Kraken.Labels] {P : PadLoop} {R : BitVec 64} {E o : Nat} {d : MachineData}

theorem padSlot_toNat (h : PadHead P R E o d) {i : Nat} (hi : i < E - o) :
    (padSlot P R o + BitVec.ofNat 64 i).toNat = (padSlot P R o).toNat + i :=
  toNat_add_ofNat_of (by have := h.slotsNoWrap; unfold NoWrap at this; omega)

theorem pad_wf (h : PadHead P R E o d) : (padEnv P d R E o).WFRo := by
  have hs := h.slotsNoWrap
  have hn := h.oneNoWrap
  have hap := h.apart
  have hoE := h.oE
  unfold NoWrap at hs hn
  unfold Apart at hap
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hr hne hb hb' ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ h.slots i (by omega), show (padSlot P R o).toNat + 24 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [h.one i hi]; rfl, hn⟩
  · have hr0 : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (List.mem_singleton_self 1) hr
      · simp at hb
    subst hr0
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · simp at hb'

theorem pad_match (h : PadHead P R E o d) : Match (padEnv P d R E o) (padT P.bnd P.o0).S d := by
  refine Tpl.match_of (by simp [RegionsOk, padT]) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [padT] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [padT] at hp)
  · simp only [padT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h.rsp
    · exact h.rax
    · exact h.bnd
  · simp only [padT, List.mem_singleton] at hp
    subst hp
    rfl
  · simp only [padT, List.mem_singleton] at hp
    subst hp
    show R + BitVec.ofNat 64 o = padSlot P R o + BitVec.ofInt 64 (-(P.o0 : Int))
    unfold padSlot
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · simp only [padT, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
    · change d.dmem.get? (oneA + BitVec.ofNat 64 (0 + i)) = _
      rw [h.one _ (by omega), show 0 + i = 8 * 0 + i by omega, oneByte_word 0 i hi]; rfl
    · change d.dmem.get? (oneA + BitVec.ofNat 64 (8 + i)) = _
      rw [h.one _ (by omega), show 8 + i = 8 * 1 + i by omega, oneByte_word 1 i hi]; rfl
    · change d.dmem.get? (oneA + BitVec.ofNat 64 (16 + i)) = _
      rw [h.one _ (by omega), show 16 + i = 8 * 2 + i by omega, oneByte_word 2 i hi]; rfl

theorem pad_cond (h : PadHead P R E o d) :
    padCond.eval (padEnv P d R E o) = decide (o + 24 ≠ E) := by
  have hE := h.Elt
  have hoE := h.oE
  have h91 : (padEnv P d R E o).vars 91 = BitVec.ofNat 64 o := rfl
  have h92 : (padEnv P d R E o).vars 92 = BitVec.ofNat 64 E := rfl
  simp only [padCond, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, h91, h92, low_W64, ext_W64]
  by_cases he : o + 24 = E
  · subst he
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_eq_false', beq_iff_eq]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  · have hne : BitVec.ofNat 64 E ≠ BitVec.ofNat 64 24 + BitVec.ofNat 64 o := fun e ↦ he (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at this
      omega)
    simp [hne, he]

/-- **A padding's iteration's slot**: `F192::ONE`'s bytes. -/
theorem pad_bytes (hP : P.Ok) {d' : MachineData} (hm : Match (padEnv P d R E o) P.S0 d') :
    ∀ i < 24, d'.dmem.get? (padSlot P R o + BitVec.ofNat 64 i) = some (oneByte i) := by
  intro i hi
  rw [hm.mem 0 (padSlot P R o) 24 rfl i hi]
  unfold memByte
  rw [hP.2.2.2.1 i hi]
  rfl

/-- **A padding's iteration writes only its slot.** -/
theorem pad_same (hP : P.Ok) (h : PadHead P R E o d) {d' : MachineData}
    (hm : Match (padEnv P d R E o) P.S0 d') :
    SameOutside d.dmem d'.dmem (InRange (padSlot P R o) 24) := by
  refine ((hm.sameOutside_within (pad_wf h) hP.2.2.2.2.1).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (padSlot P R o, 24) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := h.slotsNoWrap
  have := h.oE
  unfold NoWrap at *
  rw [inRange_iff (by omega)]
  omega

theorem pad_regs (hP : P.Ok) (h : PadHead P R E o d) {d' : MachineData}
    (hm : Match (padEnv P d R E o) P.S0 d') {r : Reg64} (hr : r ≠ .rax) :
    d'.regs.get64 r = d.regs.get64 r := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hP.2.2.1 r (mem_allRegs r))
  exact (pad_match h).reg_eq hm hv ((PadLoop.keep hP hr).trans hv)

/-- **The padding's head at the next slot.** -/
theorem pad_next (hP : P.Ok) (h : PadHead P R E o d) {d' : MachineData}
    (hm : Match (padEnv P d R E o) P.S0 d') (hk : Kept d.dmem d'.dmem) (hlt : o + 24 ≠ E)
    (hsame : SameOutside d.dmem d'.dmem (InRange (padSlot P R o) 24)) :
    PadHead P R E (o + 24) d' := by
  obtain ⟨hrax, -, -, -, -, hbr, hbs⟩ := id hP
  have hs := h.slotsNoWrap
  have hn := h.oneNoWrap
  have hap := h.apart
  have hoE := h.oE
  have hmod := h.mod
  unfold NoWrap at hs hn
  unfold Apart at hap
  have hE : o + 48 ≤ E := by omega
  have hsl : (padSlot P R (o + 24)).toNat = (padSlot P R o).toNat + 24 := by
    have e0 := padSlot_next P R o 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e0
    rw [← e0, toNat_add_ofNat_of (by omega)]
  refine ⟨(pad_regs hP h hm (by decide)).trans h.rsp, ?_, (pad_regs hP h hm hbr).trans h.bnd,
    hE, by omega, h.Elt, fun i hi ↦ ?_, by unfold NoWrap; omega, fun i hi ↦ ?_, h.oneNoWrap,
    by unfold Apart; omega⟩
  · rw [hm.regs _ _ hrax]
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 o = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  · rw [← padSlot_next]
    exact hk _ (h.slots _ (by omega))
  · rw [hsame _ fun hin ↦ by
      rw [inRange_iff (by omega), toNat_add_ofNat_of (by omega)] at hin
      omega]
    exact h.one i hi

end

section
variable [Host] {k : Nat} {P : PadLoop} {R : BitVec 64} {E : Nat}

/-- **A padding's iteration**: the slot at `o` set to `F192::ONE`, then the head at `o + 24` or the
exit. -/
theorem pad_iter (hp : Placed code k) (hP : P.Ok) (hw : P.Walk) {o : Nat} {d : MachineData}
    (h : PadHead P R E o d) :
    Eventually (step1 Host.exe) (fun st ↦
      (∀ i < 24, st.data.dmem.get? (padSlot P R o + BitVec.ofNat 64 i) = some (oneByte i)) ∧
      SameOutside d.dmem st.data.dmem (InRange (padSlot P R o) 24) ∧
      Kept d.dmem st.data.dmem ∧ PadKeep d st.data ∧
      (o + 24 ≠ E → st.pc = Host.addrOf (k + P.head) ∧ PadHead P R E (o + 24) st.data) ∧
      (o + 24 = E → st.pc = Host.addrOf (k + P.out))) ⟨d, Host.addrOf (k + P.head)⟩ := by
  have hwf := pad_wf h
  have hcond := pad_cond h
  have done : ∀ st : MachineState, Match (padEnv P d R E o) P.S0 st.data →
      (∀ i < 24, st.data.dmem.get? (padSlot P R o + BitVec.ofNat 64 i) = some (oneByte i)) ∧
      SameOutside d.dmem st.data.dmem (InRange (padSlot P R o) 24) ∧
      Kept d.dmem st.data.dmem ∧ PadKeep d st.data := fun st hm ↦
    ⟨pad_bytes hP hm, pad_same hP h hm, hm.kept_ro hwf, fun r hr ↦ pad_regs hP h hm hr, hm.df⟩
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (pad_match h)
    ⟨fun st ⟨hm, hc', hpc⟩ ↦ ?_, fun st ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hne : o + 24 ≠ E := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun _ ↦ ⟨hpc, pad_next hP h hm h3 hne h2⟩, fun h' ↦ absurd h' hne⟩
  · have heq : o + 24 = E := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun h' ↦ absurd heq h', fun _ ↦ hpc⟩

/-- **A padding's loop**: from its head at `o`, the machine reaches its exit with every slot from
`o` to `E` holding `F192::ONE`'s bytes, memory written only there, the registers but RAX kept. -/
theorem padLoop_spec (hp : Placed code k) (hP : P.Ok) (hw : P.Walk) :
    ∀ (n : Nat) {o : Nat} {d : MachineData}, E - o = 24 * (n + 1) → PadHead P R E o d →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + P.out) ∧
        (∀ i < E - o, st.data.dmem.get? (padSlot P R o + BitVec.ofNat 64 i) = some (oneByte (i % 24))) ∧
        SameOutside d.dmem st.data.dmem (InRange (padSlot P R o) (E - o)) ∧
        Kept d.dmem st.data.dmem ∧ PadKeep d st.data) ⟨d, Host.addrOf (k + P.head)⟩ := by
  intro n
  induction n with
  | zero =>
    intro o d hn h
    refine (pad_iter hp hP hw h).mono fun st ⟨hb, hs, hk, hK, _, hout⟩ ↦ ?_
    rw [show E - o = 24 by omega]
    refine ⟨hout (by omega), fun i hi ↦ ?_, hs, hk, hK⟩
    rw [Nat.mod_eq_of_lt hi]
    exact hb i hi
  | succ n ih =>
    intro o d hn h
    have hs := h.slotsNoWrap
    unfold NoWrap at hs
    refine (pad_iter hp hP hw h).bind fun st1 ⟨hb1, hs1, hk1, hK1, hnext, _⟩ ↦ ?_
    obtain ⟨hpc, h1⟩ := hnext (by omega)
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc
    subst hpc
    refine (ih (o := o + 24) (by omega) h1).mono fun st ⟨hpc, hb2, hs2, hk2, hK2⟩ ↦ ?_
    have hsl24 : (padSlot P R (o + 24)).toNat = (padSlot P R o).toNat + 24 := by
      have e0 := padSlot_next P R o 0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e0
      rw [← e0, toNat_add_ofNat_of (by omega)]
    refine ⟨hpc, fun i hi ↦ ?_, fun q hq ↦ ?_, hk1.trans hk2, hK1.trans hK2⟩
    · by_cases hi24 : i < 24
      · rw [hs2 _ fun hin ↦ by
          rw [inRange_iff (by omega), padSlot_toNat h hi, hsl24] at hin
          omega, hb1 i hi24, Nat.mod_eq_of_lt hi24]
      · have e := padSlot_next P R o (i - 24)
        rw [show 24 + (i - 24) = i by omega] at e
        rw [e, hb2 (i - 24) (by omega)]
        congr 2
        omega
    · rw [hs2 q fun hin ↦ hq (by
        rw [inRange_iff (by omega)] at hin ⊢
        omega), hs1 q fun hin ↦ hq (by
        rw [inRange_iff (by omega)] at hin ⊢
        omega)]

end

end

end ProverX64V3Clmul.Pool.Leaves
