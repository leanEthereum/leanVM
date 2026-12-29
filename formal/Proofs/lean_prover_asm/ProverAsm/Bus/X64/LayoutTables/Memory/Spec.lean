module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Run
public import ProverAsm.Bus.X64.LayoutTables.Memory.W3
public import ProverAsm.Heavy

/-!
# `Flushes::memory` meets its contract

From `c3`: `Flushes::pair` (`c3_step`), the drop of the prefix (`c4_step`), the return (`c5_step`). The cuts in order
give `memory_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- `RowsPost`'s arguments for `memory`. -/
abbrev rwM (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node) (vs : Vector FormRs 3) :
    Rw :=
  ⟨reg m0 .rdi, bP, bL, lP, lL, rowM m0 fA vs 1, rowM m0 fA vs 0, formBlocks tA⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

theorem rwM_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : (rwM m0 bP bL lP lL fA tA vs).Ok σ0 S m0 :=
  rw_ok h.1.1 h.2.1 h.2.2.2.2.2.2.1 (List.sublist_append_left _ _) fun _ hx => Tables.formBlocks_pos hx

/-- **`pair`**, from `c3` to `c4`. -/
theorem c3_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 208 S σ0 m0 c3 (Held rt σ0 m0 208 (AddrG m0 (reg m0 .rsi)) (rM [(32, constant eGen)]
        ([] ++ [(104, rowM m0 fA vs 1)] ++ [(152, rowM m0 fA vs 0)])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ t0 g', AtTail k 208 S σ0 m0 (rwM m0 bP bL lP lL fA tA vs) c4
      (TailP rt σ0 m0 (rwM m0 bP bL lP lL fA tA vs) ([t0, tA].flatMap formBlocks) fun d =>
        FormSliceAt d.dmem (frB 208 m0 + BitVec.ofNat 64 32) [constant eGen, fA] [t0, tA]) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC3 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := c3_regs
  exact mem_pair (A := c3) (B := c4) (oP := 104) (oL := 152) (op := 32) (f0 := constant eGen) hpair (memArgs h)
    (rwM_ok h) rfl (ctxM h (by omega)) hSr ⟨.inl rfl, rfl, rfl, rfl⟩ ⟨.inl rfl, rfl, rfl, rfl⟩ (by decide)
    (by decide) hA hm hpc c3_call
    (by decide +kernel) (by decide) (by decide) (by decide) hr1 ((hm.regs .rdi _ hr2).trans (hA.fixed.regs .rdi)) hr3
    hr4 (by decide) (by decide) c3_writes c3_addr

/-- **`drop_glue::<[Form]>(&prefix, 2)`**, from `c4` to `c5`. -/
theorem c4_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {t0 : Option Node} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtTail k 208 S σ0 m0 (rwM m0 bP bL lP lL fA tA vs) c4
      (TailP rt σ0 m0 (rwM m0 bP bL lP lL fA tA vs) ([t0, tA].flatMap formBlocks) fun d =>
        FormSliceAt d.dmem (frB 208 m0 + BitVec.ofNat 64 32) [constant eGen, fA] [t0, tA]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 208 S σ0 m0 (rwM m0 bP bL lP lL fA tA vs) c5
      (TailP rt σ0 m0 (rwM m0 bP bL lP lL fA tA vs) [] fun _ => True) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC4 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := c4_regs
  exact slice_drop (A := c4) (B := c5) (op := 32) hdrop (rwM_ok h) (ctxM h (by omega)) hSr ⟨.inl rfl, rfl, rfl, rfl⟩
    ⟨.inl rfl, rfl, rfl, rfl⟩ (by decide) hA hm hpc c4_call (by decide +kernel) (by decide) (by simp) (by simp) hr1 hr2
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; rfl)
    (List.all_eq_true.mp c4_writes (32, 48) (List.mem_singleton_self _))

/-- **The return**, from `c5`. -/
theorem c5_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtTail k 208 S σ0 m0 (rwM m0 bP bL lP lL fA tA vs) c5
      (TailP rt σ0 m0 (rwM m0 bP bL lP lL fA tA vs) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      MemoryPost rt S σ0 bP bL lP lL fA tA vs m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC5 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact tail_exit (A := c5) (rwM_ok h) (ctxM h hS) ⟨.inl rfl, rfl, rfl, rfl⟩ hA hm hpc c5_exit (by decide) c5_within

/-- **`Flushes::memory` meets its contract**, with `malloc`'s, `col`'s, `counted`'s, `Flushes::pair`'s and
`drop_glue::<[Form]>`'s contracts for `Sr` bytes of stack. -/
theorem memory_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcol : ColSpec rt Sr)
    (hcnt : CountedClosureSpec rt Sr) (hpair : PairSpec rt Sr) (hdrop : DropFormsSpec rt Sr) : MemorySpec rt Sr := by
  intro S H σ0 bP bL lP lL fA tA vs tv hS m0 h
  have hSc : countedClosureStack Sr H + 208 ≤ S := hS
  have hSr : Sr + 208 ≤ S := by unfold memoryStack countedClosureStack specExtendStack at hS; omega
  have hS0 : 208 ≤ S := by omega
  rw [show Kraken.label! memoryLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr h) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b1_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (x1_step hp hcol hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c1_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c2_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m2_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b2_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m3_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b3_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (x3_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c3_step hp hpair hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨t0, g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c4_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (c5_step hp h hS0 hA) fun _ h => .inl h

end

#guard_axioms memory_spec

end

end ProverAsm.Bus.X64.LayoutTables.Memory
