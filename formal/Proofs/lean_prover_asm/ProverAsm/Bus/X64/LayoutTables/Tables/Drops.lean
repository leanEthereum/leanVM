module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Free

/-!
# `tables`' drops before `h343`

From `dPair`, `Flushes::pair`'s return, to `h343`: the four temporary `Vec<Form>`s `t₁` (header at the frame's
408), `t₂` (432), `t₃` (200), `t₄` (224) dropped and their buffers freed, in that order (`drops`). `t₁` and `t₃`
hold one form each, their buffers in R12 and R14 (ghosts 27 and 28); `t₂`'s and `t₄`'s buffers and lengths the
code reloads from their headers. At `h343` phase H's facts hold, JUMP's flushes at 280 and no new block besides.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

theorem all_and_left {l : List (Nat × Nat)} {f f' : Nat × Nat → Bool} (h : (l.all fun q => f q && f' q) = true) :
    l.all f = true :=
  List.all_eq_true.mpr fun q hq => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h q hq)).1

theorem all_and_right {l : List (Nat × Nat)} {f f' : Nat × Nat → Bool} (h : (l.all fun q => f q && f' q) = true) :
    l.all f' = true :=
  List.all_eq_true.mpr fun q hq => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h q hq)).2

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- RSP at a leaf whose RSP is the frame's base. -/
theorem rsp_leaf {A : Cut2} (hA0 : Std0 A = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P g st) {Sy : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d) (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf d = fr0 m0 := by
  rw [show rspOf d = _ from hm.regs .rsp (.ptr 0 0) h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (frame_region hA hA0)]
  exact BitVec.add_zero _

/-- A word of the frame the cut's environment loads. -/
theorem frame_load {A : Cut2} (hA0 : Std0 A = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P g st) {o n : Nat}
    (hu : UsizeAt st.data.dmem (off (fr0 m0) o) n) :
    (A.envAt k g st.data).load 0 o 8 = BitVec.ofNat 64 n := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hmap : Mapped (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o) 8 :=
    fun i hi => by
      show (st.data.dmem.get? _).isSome = true
      rw [Env.base_eq hb0, bytes_of_usizeAt hu i hi]
      rfl
  rw [load_word hmap, Env.base_eq hb0]
  exact word_of_usizeAt hu

omit [Host] in
/-- A header's word `j` (`0` capacity, `8` pointer, `16` length) of the frame's `Vec` at `o`. -/
theorem off_off (a : BitVec 64) (o j : Nat) : off (off a o) j = off a (o + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The capacity test at a header: `0` exactly when the capacity is. -/
theorem cap_load {A : Cut2} (hA0 : Std0 A = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P g st) {o : Nat} {b : Buf} {len : Nat}
    (hh : VecHdrAt st.data.dmem (off (fr0 m0) o) b len) :
    (A.envAt k g st.data).load 0 o 8 = 0 ↔ b.cap = 0 := by
  rw [frame_load hA0 hA hh.1]
  have := hh.2.2.2.2.1
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
    exact h'
  · intro h
    rw [h]
    rfl

/-! ## The cuts' facts -/

/-- At `dPair`: the four temporaries; R12 `t₁`'s buffer, R14 `t₃`'s. -/
def PPair [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₁ t₂ t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => FStage rt σ0 m0 [t₁, t₂, t₃, t₄] g d ∧ (g 27 = t₁.s.buf.ptr ∧ g 28 = t₃.s.buf.ptr)

def PD1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₁ t₂ t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => DStage rt σ0 m0 408 t₁.s.buf [t₂, t₃, t₄] g d ∧ (g 27 = t₁.s.buf.ptr ∧ g 28 = t₃.s.buf.ptr)

def PF1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₂ t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => FStage rt σ0 m0 [t₂, t₃, t₄] g d ∧ g 28 = t₃.s.buf.ptr

def PD2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₂ t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => DStage rt σ0 m0 432 t₂.s.buf [t₃, t₄] g d ∧ (g 29 = t₂.s.buf.ptr ∧ g 28 = t₃.s.buf.ptr)

def PF2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => FStage rt σ0 m0 [t₃, t₄] g d ∧ g 28 = t₃.s.buf.ptr

def PD3 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₃ t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => DStage rt σ0 m0 200 t₃.s.buf [t₄] g d ∧ g 28 = t₃.s.buf.ptr

def PF3 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => FStage rt σ0 m0 [t₄] g d ∧ True

def PD4 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (t₄ : Temp) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => DStage rt σ0 m0 224 t₄.s.buf [] g d ∧ g 30 = t₄.s.buf.ptr

/-- The temporaries' shapes at `dPair`: their headers' offsets, `t₁` and `t₃` one form each. -/
structure TempsOk (t₁ t₂ t₃ t₄ : Temp) : Prop where
  o₁ : t₁.o = 408
  o₂ : t₂.o = 432
  o₃ : t₃.o = 200
  o₄ : t₄.o = 224
  l₁ : t₁.fs.length = 1
  l₃ : t₃.fs.length = 1

/-! ## The steps -/

/-- A drop's `RSI`, a header's length reloaded: the forms' count. -/
theorem len_load {A : Cut2} (hA0 : Std0 A = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P g st) {t : Temp}
    (hf : FormsAt st.data.dmem (off (fr0 m0) t.o) t.fs t.s) :
    ((A.envAt k g st.data).load 0 (t.o + 16) 8).toNat = t.fs.length ∧
      (A.envAt k g st.data).load 0 (t.o + 8) 8 = t.s.buf.ptr := by
  have hh := hf.1
  have h16 := hh.2.2.1
  have h8 := hh.2.1
  rw [off_off] at h16 h8
  rw [frame_load hA0 hA h16, frame_load hA0 hA h8, ofNat_toNat, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by have := hh.2.2.2.1; have := hh.2.2.2.2.1; omega), rfl⟩

/-- **From `dPair`**: `t₁`'s forms dropped. -/
theorem dPair_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp} (hok : TempsOk t₁ t₂ t₃ t₄) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 dPair (PPair rt σ0 m0 t₁ t₂ t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dD1 (PD1 rt σ0 m0 t₁ t₂ t₃ t₄) g' st') st := by
  obtain ⟨hF, h27, h28⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDPair ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have := drop_call hdrop hSr hpre (A := dPair) (B := dD1) rfl rfl rfl rfl rfl rfl hA hF hm hpc dPair_call
    (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dPair_regs.1)
    ((hm.regs .rdi _ dPair_regs.2.1).trans h27)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ dPair_regs.2.2, hok.l₁]; rfl) dPair_writes
    (X := fun g => g 27 = t₁.s.buf.ptr ∧ g 28 = t₃.s.buf.ptr) (fun _ => ⟨h27, h28⟩)
  rw [hok.o₁] at this
  exact this

/-- **From `dD1`**: `t₁`'s buffer freed, or its capacity `0`. -/
theorem dD1_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 dD1 (PD1 rt σ0 m0 t₁ t₂ t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dF1 (PF1 rt σ0 m0 t₂ t₃ t₄) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hD, h27, h28⟩ := hA.p
  obtain ⟨len, hh⟩ := hD.2.1
  have hcap := cap_load rfl hA hh
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDD1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, skip_edge hpre hS (A := dD1) (B := dF1) rfl rfl rfl rfl rfl rfl hA hD
      (hcap.mp ((eq_test (.load 0 408 8) 0 hc.1).mp rfl)) hm hpc dD1_skip (by decide +kernel) rfl rfl
      (all_and_left dD1_writes) (X := fun g => g 28 = t₃.s.buf.ptr) h28⟩
  · exact free_call hfree hSr hpre (A := dD1) (B := dF1) rfl rfl rfl rfl rfl rfl hA hD
      (fun h0 => by have := (eq_test (.load 0 408 8) 0 hc.1).mpr (hcap.mpr h0); cases this) hm hpc dD1_call
      (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dD1_regs.1)
      ((hm.regs .rdi _ dD1_regs.2).trans h27) (all_and_right dD1_writes)
      (X := fun g => g 28 = t₃.s.buf.ptr) (fun _ => h28)

/-- **From `dF1`**: `t₂`'s forms dropped. -/
theorem dF1_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp} (hok : TempsOk t₁ t₂ t₃ t₄) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 dF1 (PF1 rt σ0 m0 t₂ t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dD2 (PD2 rt σ0 m0 t₂ t₃ t₄) g' st') st := by
  obtain ⟨hF, h28⟩ := hA.p
  have hl := len_load rfl hA (hF.2 t₂ List.mem_cons_self).1
  rw [hok.o₂] at hl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDF1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have := drop_call hdrop hSr hpre (A := dF1) (B := dD2) rfl rfl rfl rfl rfl rfl hA hF hm hpc dF1_call
    (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dF1_regs.1)
    ((hm.regs .rdi _ dF1_regs.2.1).trans hl.2)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ dF1_regs.2.2]; exact hl.1) dF1_writes
    (X := fun g => g 29 = t₂.s.buf.ptr ∧ g 28 = t₃.s.buf.ptr) (fun _ => ⟨hl.2, h28⟩)
  rw [hok.o₂] at this
  exact this

/-- **From `dD2`**: `t₂`'s buffer freed, or its capacity `0`. -/
theorem dD2_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₂ t₃ t₄ : Temp} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 dD2 (PD2 rt σ0 m0 t₂ t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dF2 (PF2 rt σ0 m0 t₃ t₄) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hD, h29, h28⟩ := hA.p
  obtain ⟨len, hh⟩ := hD.2.1
  have hcap := cap_load rfl hA hh
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDD2 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, skip_edge hpre hS (A := dD2) (B := dF2) rfl rfl rfl rfl rfl rfl hA hD
      (hcap.mp ((eq_test (.load 0 432 8) 0 hc.1).mp rfl)) hm hpc dD2_skip (by decide +kernel) rfl rfl
      (all_and_left dD2_writes) (X := fun g => g 28 = t₃.s.buf.ptr) h28⟩
  · exact free_call hfree hSr hpre (A := dD2) (B := dF2) rfl rfl rfl rfl rfl rfl hA hD
      (fun h0 => by have := (eq_test (.load 0 432 8) 0 hc.1).mpr (hcap.mpr h0); cases this) hm hpc dD2_call
      (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dD2_regs.1)
      ((hm.regs .rdi _ dD2_regs.2).trans h29) (all_and_right dD2_writes)
      (X := fun g => g 28 = t₃.s.buf.ptr) (fun _ => h28)

/-- **From `dF2`**: `t₃`'s forms dropped. -/
theorem dF2_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp} (hok : TempsOk t₁ t₂ t₃ t₄) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 dF2 (PF2 rt σ0 m0 t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dD3 (PD3 rt σ0 m0 t₃ t₄) g' st') st := by
  obtain ⟨hF, h28⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDF2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have := drop_call hdrop hSr hpre (A := dF2) (B := dD3) rfl rfl rfl rfl rfl rfl hA hF hm hpc dF2_call
    (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dF2_regs.1)
    ((hm.regs .rdi _ dF2_regs.2.1).trans h28)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ dF2_regs.2.2, hok.l₃]; rfl) dF2_writes
    (X := fun g => g 28 = t₃.s.buf.ptr) (fun _ => h28)
  rw [hok.o₃] at this
  exact this

/-- **From `dD3`**: `t₃`'s buffer freed, or its capacity `0`. -/
theorem dD3_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₃ t₄ : Temp} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 dD3 (PD3 rt σ0 m0 t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dF3 (PF3 rt σ0 m0 t₄) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hD, h28⟩ := hA.p
  obtain ⟨len, hh⟩ := hD.2.1
  have hcap := cap_load rfl hA hh
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDD3 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ ⟨_, skip_edge hpre hS (A := dD3) (B := dF3) rfl rfl rfl rfl rfl rfl hA hD
      (hcap.mp ((eq_test (.load 0 200 8) 0 hc.1).mp rfl)) hm hpc dD3_skip (by decide +kernel) rfl rfl
      (all_and_left dD3_writes) (X := fun _ => True) trivial⟩
  · exact free_call hfree hSr hpre (A := dD3) (B := dF3) rfl rfl rfl rfl rfl rfl hA hD
      (fun h0 => by have := (eq_test (.load 0 200 8) 0 hc.1).mpr (hcap.mpr h0); cases this) hm hpc dD3_call
      (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dD3_regs.1)
      ((hm.regs .rdi _ dD3_regs.2).trans h28) (all_and_right dD3_writes) (X := fun _ => True) (fun _ => trivial)

/-- **From `dF3`**: `t₄`'s forms dropped. -/
theorem dF3_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp} (hok : TempsOk t₁ t₂ t₃ t₄) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 dF3 (PF3 rt σ0 m0 t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 dD4 (PD4 rt σ0 m0 t₄) g' st') st := by
  obtain ⟨hF, -⟩ := hA.p
  have hl := len_load rfl hA (hF.2 t₄ List.mem_cons_self).1
  rw [hok.o₄] at hl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDF3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have := drop_call hdrop hSr hpre (A := dF3) (B := dD4) rfl rfl rfl rfl rfl rfl hA hF hm hpc dF3_call
    (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dF3_regs.1)
    ((hm.regs .rdi _ dF3_regs.2.1).trans hl.2)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ dF3_regs.2.2]; exact hl.1) dF3_writes
    (X := fun g => g 30 = t₄.s.buf.ptr) (fun _ => hl.2)
  rw [hok.o₄] at this
  exact this

/-- **From `dD4` to `h343`**: `t₄`'s buffer freed, or its capacity `0`; phase H's facts. -/
theorem dD4_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {t₄ : Temp} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 dD4 (PD4 rt σ0 m0 t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 h343 (HFacts rt σ0 m0 280 []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hD, h30⟩ := hA.p
  obtain ⟨len, hh⟩ := hD.2.1
  have hcap := cap_load rfl hA hh
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wDD4 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h := skip_edge hpre hS (A := dD4) (B := h343) rfl rfl rfl rfl rfl rfl hA hD
      (hcap.mp ((eq_test (.load 0 224 8) 0 hc.1).mp rfl)) hm hpc dD4_skip (by decide +kernel) rfl rfl
      (all_and_left dD4_writes) (X := fun _ => True) trivial
    exact .done _ ⟨_, { h with p := h.p.1.1 }⟩
  · refine Eventually.mono (free_call hfree hSr hpre (A := dD4) (B := h343) rfl rfl rfl rfl rfl rfl hA hD
      (fun h0 => by have := (eq_test (.load 0 224 8) 0 hc.1).mpr (hcap.mpr h0); cases this) hm hpc dD4_call
      (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (rsp_leaf rfl hA hm dD4_regs.1)
      ((hm.regs .rdi _ dD4_regs.2).trans h30) (all_and_right dD4_writes) (X := fun _ => True)
      (fun _ => trivial)) fun st2 ⟨g', h⟩ => ⟨g', { h with p := h.p.1.1 }⟩

/-- **The drops**, from `dPair` to `h343`: the four temporaries dropped and their buffers freed; the drops with `Sg`
bytes of stack, the frees with `Sr`. -/
theorem drops (hp : Placed code k) {Sg : Nat} (hdrop : DropFormsSpec rt Sg) (hSg : Sg + 2064 ≤ S)
    (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) {t₁ t₂ t₃ t₄ : Temp}
    (hok : TempsOk t₁ t₂ t₃ t₄) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 dPair (PPair rt σ0 m0 t₁ t₂ t₃ t₄) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 h343 (HFacts rt σ0 m0 280 []) g' st') st := by
  refine Eventually.bind (dPair_step hp hdrop hSg hpre hok hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dD1_step hp hfree hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dF1_step hp hdrop hSg hpre hok hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dD2_step hp hfree hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dF2_step hp hdrop hSg hpre hok hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dD3_step hp hfree hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (dF3_step hp hdrop hSg hpre hok hA) fun st ⟨g, hA⟩ => ?_
  exact dD4_step hp hfree hSr hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
