module

public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Kit
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.W2
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.W3

/-!
# `Flushes::memory_cols`: the three values

`present`: a limb with a column, from the read of the column (`a i`) to the free of the zero leaf (`d1 i`). `limb0`,
`limb1` and `limb2`: from a limb's zero leaf (`z i`) to the next limb's, or to `v` with the three values.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk)
open ProverX64V3Clmul.Verifier.FlushesMemoryCols

set_option Elab.async false

@[expose] public section

/-- The records' bytes on the frame, whatever the forms. -/
local macro "recsIn" : term => `(by simp [RecsIn, Tables.GRecs.recs])

/-- The ghosts' facts once column `c` is read. -/
abbrev PV (cs : List Nat) (m0 : MachineData) (c : Nat) (g : Nat → BitVec 64) : Prop := PC cs m0 g ∧ (g 40).toNat = c

/-- A cut whose blocks are the zero leaf. -/
theorem blkZ [Kraken.Labels] {c : Cut2} (h1 : c.rs = rs0 ++ [(50, 544)]) (h2 : c.born = [8]) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ [(g 50, 544)], x ∈ L) : BlkIn 8 c g L :=
  mk_blkIn (rs0 := rs0) (bl := [(50, 544)]) h1 rfl (fun q hq => by
    have hq : q < 1 := hq
    obtain rfl : q = 0 := by omega
    rw [h2]; exact List.mem_singleton_self _) (fun j hj => by
    rw [h2] at hj; exact (List.mem_singleton.mp hj).ge) hL

/-- A cut whose blocks are the zero leaf and a key's buffer. -/
theorem blkK [Kraken.Labels] {c : Cut2} (h1 : c.rs = rs0 ++ [(50, 544), (51, 8)]) (h2 : c.born = [8, 9])
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ [(g 50, 544), (g 51, 8)], x ∈ L) : BlkIn 8 c g L :=
  mk_blkIn (rs0 := rs0) (bl := [(50, 544), (51, 8)]) h1 rfl (fun q hq => by
    have hq : q < 2 := hq
    rw [h2]
    interval_cases q <;> decide) (fun j hj => by
    rw [h2] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    show 8 ≤ j
    omega) hL

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {cs : List Nat} {m0 : MachineData}

/-- The state at the zero leaf of a limb, the records `fs`. -/
abbrev AtZ (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (cs : List Nat) (c : Cut2)
    (fs : List (Nat × FormRs)) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k 224 S σ0 m0 c (fun g d => Held rt σ0 m0 224 (PC cs m0) (rK fs) [(g 50, 544)] g d) g st

/-- The state after the free of the zero leaf of a limb with the column `c`. -/
abbrev AtD (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (cs : List Nat) (B : Cut2)
    (fs : List (Nat × FormRs)) (c : Nat) (st : MachineState) : Prop :=
  ∃ y l b s g, PadOk [(l, 544), (b, 8)] ∧ AtF k 224 S σ0 m0 B (Own rt σ0 m0 (PN cs m0 y l)
    ([(l, 544), (b, 8)] ++ s.blocks (rK fs)) (XN m0 (rK fs) s l b c)) g st

/-- **Limb 0 with a column**, from its read to the free of the zero leaf. -/
theorem present0 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hi : 0 < cs.length) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtZ k rt S σ0 m0 cs (a 0) [] g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      AtD k rt S σ0 m0 cs (d1 0) [] cs[0] st') st := by
  have hS : 224 ≤ S := by omega
  have hrc : g 2 = colA cs m0 0 := by
    have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
    rw [colA_of hi, h2]
    simp
  have hrd := col_read h hS hA (by decide) hi (rc := colR 0) (congrArg (fun b => some (b, 8)) hrc)
  refine Eventually.bind (mal_step (r := rK []) (A := a 0) (B := i1 0) (padF := fun g => [(g 50, 544)])
    (j := 51) (p := 9) (Q := PV cs m0 cs[0]) hp hmal hSr h wA0 rfl (by decide) (by decide) rfl rfl (fun _ h => h)
    (fun g L hL => blkZ rfl rfl hL) a0_call (by decide) (by decide) a0_regs (by decide) (by decide) a0_un recsIn hA
    (fun _ => rfl) (fun _ => rfl) fun _ hg => ⟨hg, hrd⟩) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK []) (A := i1 0) (B := j1 0) (j := 51) (sz := 8)
    (padF := fun g => [(g 50, 544)]) (P := PV cs m0 cs[0]) hp h hS wI0 rfl (by decide) rfl (by decide) rfl (by decide)
    (by decide) (fun _ h => h.1) (fun g => blkZ rfl rfl fun _ hx => hx) i0_edge (by decide) hA fun _ _ hq => nomatch hq)
    fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (mal_step (r := rK []) (A := j1 0) (B := k1 0)
    (padF := fun g => [(g 50, 544), (g 51, 8)]) (j := 52) (p := 10) (Q := PV cs m0 cs[0]) hp hmal hSr h wJ0 rfl
    (by decide) (by decide) rfl rfl (fun _ h => h.1) (fun g L hL => blkK rfl rfl hL) j0_call (by decide) (by decide)
    j0_regs (by decide) (by decide) j0_un recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK []) (A := k1 0) (B := l1 0) (j := 52) (sz := 544)
    (padF := fun g => [(g 50, 544), (g 51, 8)]) (P := PV cs m0 cs[0]) hp h hS wK0 rfl (by decide) rfl (by decide) rfl
    (by decide) (by decide) (fun _ h => h.1) (fun g => blkK rfl rfl fun _ hx => hx) k0_edge (by decide) hA fun _ _ hq =>
    nomatch hq) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (node_step (A := l1 0) (B := e1 0) (r := rK []) hp h hS wL0
    (by decide) rfl rfl (by decide) rfl rfl l0_edge (by decide) (by decide +kernel) l0_un recsIn l0_node l0_len hA)
    fun st ⟨y, l, b, s, g, hpk, hA⟩ => ?_
  exact Eventually.mono (free_step (r := rK []) (A := e1 0) (B := d1 0) hp hfree hSr h wE0 rfl (by decide) (by decide)
    rfl (by decide) rfl rfl e0_call (by decide +kernel) e0_regs e0_un recsIn hA)
    fun st ⟨g, hA⟩ => .inr ⟨y, l, b, s, g, hpk, hA⟩

/-- **Limb 1 with a column**, from its read to the free of the zero leaf. -/
theorem present1 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hi : 1 < cs.length) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtZ k rt S σ0 m0 cs (a 1) [(104, val cs 0)] g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      AtD k rt S σ0 m0 cs (d1 1) [(104, val cs 0)] cs[1] st') st := by
  have hS : 224 ≤ S := by omega
  have hrd := col_read h hS hA (by decide) hi (rc := colR 1) (congrArg (fun b => some (b, 8)) hA.p.2.1.1)
  refine Eventually.bind (mal_step (r := rK [(104, val cs 0)]) (A := a 1) (B := i1 1) (padF := fun g => [(g 50, 544)])
    (j := 51) (p := 9) (Q := PV cs m0 cs[1]) hp hmal hSr h wA1 rfl (by decide) (by decide) rfl rfl (fun _ h => h)
    (fun g L hL => blkZ rfl rfl hL) a1_call (by decide) (by decide) a1_regs (by decide) (by decide) a1_un recsIn hA
    (fun _ => rfl) (fun _ => rfl) fun _ hg => ⟨hg, hrd⟩) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK [(104, val cs 0)]) (A := i1 1) (B := j1 1) (j := 51) (sz := 8)
    (padF := fun g => [(g 50, 544)]) (P := PV cs m0 cs[1]) hp h hS wI1 rfl (by decide) rfl (by decide) rfl (by decide)
    (by decide) (fun _ h => h.1) (fun g => blkZ rfl rfl fun _ hx => hx) i1_edge (by decide) hA fun _ _ hq => nomatch hq)
    fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (mal_step (r := rK [(104, val cs 0)]) (A := j1 1) (B := k1 1)
    (padF := fun g => [(g 50, 544), (g 51, 8)]) (j := 52) (p := 10) (Q := PV cs m0 cs[1]) hp hmal hSr h wJ1 rfl
    (by decide) (by decide) rfl rfl (fun _ h => h.1) (fun g L hL => blkK rfl rfl hL) j1_call (by decide) (by decide)
    j1_regs (by decide) (by decide) j1_un recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK [(104, val cs 0)]) (A := k1 1) (B := l1 1) (j := 52) (sz := 544)
    (padF := fun g => [(g 50, 544), (g 51, 8)]) (P := PV cs m0 cs[1]) hp h hS wK1 rfl (by decide) rfl (by decide) rfl
    (by decide) (by decide) (fun _ h => h.1) (fun g => blkK rfl rfl fun _ hx => hx) k1_edge (by decide) hA fun _ _ hq =>
    nomatch hq) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (node_step (A := l1 1) (B := e1 1) (r := rK [(104, val cs 0)]) hp h hS wL1
    (by decide) rfl rfl (by decide) rfl rfl l1_edge (by decide) (by decide +kernel) l1_un recsIn l1_node l1_len hA)
    fun st ⟨y, l, b, s, g, hpk, hA⟩ => ?_
  exact Eventually.mono (free_step (r := rK [(104, val cs 0)]) (A := e1 1) (B := d1 1) hp hfree hSr h wE1 rfl
    (by decide) (by decide) rfl (by decide) rfl rfl e1_call (by decide +kernel) e1_regs e1_un recsIn hA)
    fun st ⟨g, hA⟩ => .inr ⟨y, l, b, s, g, hpk, hA⟩

/-- **Limb 2 with a column**, from its read to the free of the zero leaf. -/
theorem present2 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hi : 2 < cs.length) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtZ k rt S σ0 m0 cs (a 2) [(104, val cs 0), (128, val cs 1)] g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      AtD k rt S σ0 m0 cs (d1 2) [(104, val cs 0), (128, val cs 1)] cs[2] st') st := by
  have hS : 224 ≤ S := by omega
  have hrd := col_read h hS hA (by decide) hi (rc := colR 2) (congrArg (fun b => some (b, 8)) hA.p.2.1.2.1)
  refine Eventually.bind (mal_step (r := rK [(104, val cs 0), (128, val cs 1)]) (A := a 2) (B := i1 2)
    (padF := fun g => [(g 50, 544)]) (j := 51) (p := 9) (Q := PV cs m0 cs[2]) hp hmal hSr h wA2 rfl (by decide)
    (by decide) rfl rfl (fun _ h => h) (fun g L hL => blkZ rfl rfl hL) a2_call (by decide) (by decide) a2_regs
    (by decide) (by decide) a2_un recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => ⟨hg, hrd⟩) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK [(104, val cs 0), (128, val cs 1)]) (A := i1 2) (B := j1 2) (j := 51)
    (sz := 8) (padF := fun g => [(g 50, 544)]) (P := PV cs m0 cs[2]) hp h hS wI2 rfl (by decide) rfl (by decide) rfl
    (by decide) (by decide) (fun _ h => h.1) (fun g => blkZ rfl rfl fun _ hx => hx) i2_edge (by decide) hA fun _ _ hq =>
    nomatch hq) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (mal_step (r := rK [(104, val cs 0), (128, val cs 1)]) (A := j1 2) (B := k1 2)
    (padF := fun g => [(g 50, 544), (g 51, 8)]) (j := 52) (p := 10) (Q := PV cs m0 cs[2]) hp hmal hSr h wJ2 rfl
    (by decide) (by decide) rfl rfl (fun _ h => h.1) (fun g L hL => blkK rfl rfl hL) j2_call (by decide) (by decide)
    j2_regs (by decide) (by decide) j2_un recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (blk_step (r := rK [(104, val cs 0), (128, val cs 1)]) (A := k1 2) (B := l1 2) (j := 52)
    (sz := 544) (padF := fun g => [(g 50, 544), (g 51, 8)]) (P := PV cs m0 cs[2]) hp h hS wK2 rfl (by decide) rfl
    (by decide) rfl (by decide) (by decide) (fun _ h => h.1) (fun g => blkK rfl rfl fun _ hx => hx) k2_edge (by decide)
    hA fun _ _ hq => nomatch hq) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.bind (node_step (A := l1 2) (B := e1 2) (r := rK [(104, val cs 0), (128, val cs 1)]) hp h hS wL2
    (by decide) rfl rfl (by decide) rfl rfl l2_edge (by decide) (by decide +kernel) l2_un recsIn l2_node l2_len hA)
    fun st ⟨y, l, b, s, g, hpk, hA⟩ => ?_
  exact Eventually.mono (free_step (r := rK [(104, val cs 0), (128, val cs 1)]) (A := e1 2) (B := d1 2) hp hfree hSr h
    wE2 rfl (by decide) (by decide) rfl (by decide) rfl rfl e2_call (by decide +kernel) e2_regs e2_un recsIn hA)
    fun st ⟨g, hA⟩ => .inr ⟨y, l, b, s, g, hpk, hA⟩

omit [Host] in
/-- A limb's value with a column. -/
theorem val_some {i : Nat} (hi : i < cs.length) : val cs i = col cs[i] 0 := by
  unfold val
  rw [List.getElem?_eq_getElem hi]

omit [Host] in
/-- A limb's value with no column. -/
theorem val_none {i : Nat} (hi : cs.length ≤ i) : val cs i = constant 0 := by
  unfold val
  rw [List.getElem?_eq_none hi]

/-- **`malloc(544)` and its test**, from `u i`, `i` values built, to the next zero leaf. -/
theorem next_zero (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {i : Nat} (hi : i < 2) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 224 S σ0 m0 (u i) (Held rt σ0 m0 224 (PC cs m0) (rK (recs cs (i + 1))) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtZ k rt S σ0 m0 cs (z (i + 1)) (recs cs (i + 1)) g' st')
      st := by
  have hS : 224 ≤ S := by omega
  match i, hi with
  | 0, _ =>
    refine Eventually.bind (mal_step (r := rK (recs cs 1)) (A := u 0) (B := p 1) (padF := fun _ => [])
      (j := 50) (p := 8) (Q := PC cs m0) hp hmal hSr h wU0 rfl (by decide) (by decide) rfl rfl (fun _ h => h)
      (fun g L _ => blkIn_none (by decide) rfl) u0_call (by decide) (by decide) u0_regs (by decide) (by decide) u0_un
      recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
    exact blk_step (r := rK (recs cs 1)) (j := 50) (sz := 544) (P := PC cs m0) (A := p 1) (B := z 1)
      (padF := fun _ => []) hp h hS wP1 rfl (by decide) rfl (by decide) rfl (by decide) (by decide) (fun _ h => h)
      (fun g => blkIn_none (by decide) rfl) p1_edge (by decide) hA fun d => lcpi_al h hA (by decide) rfl
  | 1, _ =>
    refine Eventually.bind (mal_step (r := rK (recs cs 2)) (A := u 1) (B := p 2) (padF := fun _ => [])
      (j := 50) (p := 8) (Q := PC cs m0) hp hmal hSr h wU1 rfl (by decide) (by decide) rfl rfl (fun _ h => h)
      (fun g L _ => blkIn_none (by decide) rfl) u1_call (by decide) (by decide) u1_regs (by decide) (by decide) u1_un
      recsIn hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
    exact blk_step (r := rK (recs cs 2)) (j := 50) (sz := 544) (P := PC cs m0) (A := p 2) (B := z 2)
      (padF := fun _ => []) hp h hS wP2 rfl (by decide) rfl (by decide) rfl (by decide) (by decide) (fun _ h => h)
      (fun g => blkIn_none (by decide) rfl) p2_edge (by decide) hA fun d => lcpi_al h hA (by decide) rfl

/-- **The first zero leaf**, from `s0`. -/
theorem first_zero (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 s0 (Held rt σ0 m0 224 (PC cs m0) (rK (recs cs 0)) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtZ k rt S σ0 m0 cs (z 0) (recs cs 0) g' st') st := by
  have hS : 224 ≤ S := by omega
  refine Eventually.bind (mal_step (r := rK []) (A := s0) (B := p 0) (padF := fun _ => []) (j := 50) (p := 8)
    (Q := PC cs m0) hp hmal hSr h wS0 rfl (by decide) (by decide) rfl rfl (fun _ h => h)
    (fun g L _ => blkIn_none (by decide) rfl) s0_call (by decide) (by decide) s0_regs (by decide) (by decide) rfl recsIn
    hA (fun _ => rfl) (fun _ => rfl) fun _ hg => hg) fun st ⟨g, hA⟩ => ?_
  exact blk_step (r := rK []) (j := 50) (sz := 544) (P := PC cs m0) (A := p 0) (B := z 0) (padF := fun _ => []) hp h hS
    wP0 rfl (by decide) rfl (by decide) rfl (by decide) (by decide) (fun _ h => h) (fun g => blkIn_none (by decide) rfl)
    p0_edge (by decide) hA fun d => lcpi_al h hA (by decide) rfl

/-! ## The limbs -/

/-- **The first limb**, from its zero leaf to `u 0`: its value at the frame's 104. -/
theorem limb0 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtZ k rt S σ0 m0 cs (z 0) (recs cs 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 224 S σ0 m0 (u 0)
      (Held rt σ0 m0 224 (PC cs m0) (rK (recs cs 1)) []) g' st') st := by
  have hS : 224 ≤ S := by omega
  have hi : 0 < cs.length := (cols_len h).2.1
  refine Eventually.bind (p := fun st => ∃ g', AtZ k rt S σ0 m0 cs (a 0) [] g' st)
    (At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ0 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => .done _
      ⟨_, col_edge (A := z 0) (B := aN 0) (r := rK []) h hS (by decide) rfl rfl rfl rfl rfl z0_col (by decide)
        (by decide +kernel) z0_un recsIn (i := 0) (rc := 1) hi (fun g _ h2 => by
          show some (g 2, 8) = _
          rw [h2, colA_of hi]
          simp) hA hm hpc⟩, trivial⟩) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (present0 hp hmal hfree hSr h hi hA) fun st h1 => ?_
  obtain h1 | ⟨y, l, b, s, g, hpk, hA⟩ := h1
  · exact .done _ (.inl h1)
  refine Eventually.mono (form_step (A := d1 0) (B := u 0) (p := 8) (fs := []) (o := 104) hp h hS wD0 (by decide)
    (by decide) rfl (by decide) rfl rfl d0_edge (by decide) (by decide +kernel) id rfl nofun (by decide) d0_form hpk hA)
    fun st ⟨g, hA⟩ => .inr ⟨g, ?_⟩
  have e : recs cs 1 = [(104, col cs[0] 0)] := by
    show [(104, val cs 0)] = _
    rw [val_some hi]
  rw [e]
  exact hA

/-- **The second limb**, from its zero leaf to `u 1`: its value at the frame's 128. -/
theorem limb1 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtZ k rt S σ0 m0 cs (z 1) (recs cs 1) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 224 S σ0 m0 (u 1)
      (Held rt σ0 m0 224 (PC cs m0) (rK (recs cs 2)) []) g' st') st := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hl, h0, -⟩ := cols_len h
  have h8 : ((z 1).envAt k g st.data).vars 8 = reg m0 .r8 := hA.fixed.regs .r8
  have hcmp : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.var 8) (.lit 2)).eval ((z 1).envAt k g st.data) = b →
      (b = true ↔ cs.length < 2) := fun {b} hc => by
    rw [← hc, ← hl, ← h8]
    simp [SBool.eval, Sym.eval, CmpOp.apply, low, BitVec.ult]
  refine Eventually.bind (p := fun st => (cs.length ≤ 1 ∧ ∃ g', AtF k 224 S σ0 m0 (u 1)
      (Held rt σ0 m0 224 (PC cs m0) (rK ([(104, val cs 0)] ++ [(128, constant 0)])) []) g' st) ∨
      (1 < cs.length ∧ ∃ g', AtZ k rt S σ0 m0 cs (a 1) [(104, val cs 0)] g' st))
    (At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ1 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩) fun st h1 => ?_
  · have := (hcmp hc.1).mp rfl
    refine ⟨by omega, _, zero_edge (A := z 1) (B := u 1) (p := 8) (fs := [(104, val cs 0)]) (o := 128) h hS (by decide)
      rfl rfl (by decide) rfl rfl z1_none (by decide) (by decide +kernel) id z1_kept (by simp)
      (by decide) z1_const z1_len hA hm hpc⟩
  · have hi : 1 < cs.length := by
      have : ¬cs.length < 2 := fun h => by
        have := (hcmp hc.1).mpr h
        cases this
      omega
    exact ⟨hi, _, col_edge (A := z 1) (B := aN 1) (r := rK [(104, val cs 0)]) h hS (by decide) rfl rfl rfl rfl rfl
      z1_col (by decide) (by decide +kernel) z1_un recsIn (i := 1) (rc := 6) hi (fun g hg _ => by
        show some (g 22, 8) = _
        rw [hg.1]) hA hm hpc⟩
  · obtain ⟨hi, g, hA⟩ | ⟨hi, g, hA⟩ := h1
    · refine .done _ (.inr ⟨g, ?_⟩)
      have e : recs cs 2 = [(104, val cs 0)] ++ [(128, constant 0)] := by
        show [(104, val cs 0), (128, val cs 1)] = _
        rw [val_none hi]
        rfl
      rw [e]
      exact hA
    refine Eventually.bind (present1 hp hmal hfree hSr h hi hA) fun st h1 => ?_
    obtain h1 | ⟨y, l, b, s, g, hpk, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.mono (form_step (A := d1 1) (B := u 1) (p := 8) (fs := [(104, val cs 0)]) (o := 128) hp h hS wD1
      (by decide) (by decide) rfl (by decide) rfl rfl d1_edge (by decide) (by decide +kernel) id d1_kept (by simp)
      (by decide) d1_form hpk hA) fun st ⟨g, hA⟩ => .inr ⟨g, ?_⟩
    have e : recs cs 2 = [(104, val cs 0)] ++ [(128, col cs[1] 0)] := by
      show [(104, val cs 0), (128, val cs 1)] = _
      rw [val_some hi]
      rfl
    rw [e]
    exact hA

/-- The three values at `v`. -/
abbrev recsV (cs : List Nat) : List (Nat × FormRs) := [(24, val cs 0), (48, val cs 1), (72, val cs 2)]

/-- **The third limb**, from its zero leaf to `v`: the three values at the frame's 24, 48 and 72. -/
theorem limb2 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 224 ≤ S)
    (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtZ k rt S σ0 m0 cs (z 2) (recs cs 2) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 224 S σ0 m0 v
      (Held rt σ0 m0 224 (PC cs m0) (rK (recsV cs)) []) g' st') st := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hl, h0, h3⟩ := cols_len h
  have h8 : ((z 2).envAt k g st.data).vars 8 = reg m0 .r8 := hA.fixed.regs .r8
  have hcmp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 8) (.lit 3)).not.eval ((z 2).envAt k g st.data) = b →
      (b = true ↔ ¬2 < cs.length) := fun {b} hc => by
    have he : (reg m0 .r8 = BitVec.ofNat 64 3) ↔ 2 < cs.length := by
      rw [← BitVec.toNat_inj, hl, BitVec.toNat_ofNat]
      omega
    have hc : (!CmpOp.apply .eq .W64 (((z 2).envAt k g st.data).vars 8) (BitVec.ofNat 64 3)) = b := hc
    rw [eq64, h8] at hc
    rw [← hc, ← he]
    simp
  refine Eventually.bind (p := fun st => (cs.length ≤ 2 ∧ ∃ g', AtF k 224 S σ0 m0 v
      (Held rt σ0 m0 224 (PC cs m0) (rK ([(24, val cs 0), (48, val cs 1)] ++ [(72, constant 0)])) []) g' st) ∨
      (2 < cs.length ∧ ∃ g', AtZ k rt S σ0 m0 cs (a 2) [(104, val cs 0), (128, val cs 1)] g' st))
    (At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ2 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩) fun st h1 => ?_
  · have : ¬2 < cs.length := (hcmp hc.1).mp rfl
    exact ⟨by omega, _, zero_edge (A := z 2) (B := v) (p := 1) (fs := [(104, val cs 0), (128, val cs 1)]) (o := 72) h hS
      (by decide) rfl rfl (by decide) rfl rfl z2_none (by decide) (by decide +kernel) (fun o => o - 80) z2_moved
      (by simp) (by decide) z2_const z2_len hA hm hpc⟩
  · have hi : 2 < cs.length := Decidable.not_not.mp fun h => by
      have := (hcmp hc.1).mpr h
      cases this
    exact ⟨hi, _, col_edge (A := z 2) (B := aN 2) (r := rK [(104, val cs 0), (128, val cs 1)]) h hS (by decide) rfl rfl
      rfl rfl rfl z2_col (by decide) (by decide +kernel) z2_un recsIn (i := 2) (rc := 7) hi (fun g hg _ => by
        show some (g 23, 8) = _
        rw [hg.2.1]) hA hm hpc⟩
  · obtain ⟨hi, g, hA⟩ | ⟨hi, g, hA⟩ := h1
    · refine .done _ (.inr ⟨g, ?_⟩)
      have e : recsV cs = [(24, val cs 0), (48, val cs 1)] ++ [(72, constant 0)] := by
        rw [recsV, val_none hi]
        rfl
      rw [e]
      exact hA
    refine Eventually.bind (present2 hp hmal hfree hSr h hi hA) fun st h1 => ?_
    obtain h1 | ⟨y, l, b, s, g, hpk, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.mono (form_step (A := d1 2) (B := v) (p := 1) (fs := [(104, val cs 0), (128, val cs 1)]) (o := 72)
      hp h hS wD2 (by decide) (by decide) rfl (by decide) rfl rfl d2_edge (by decide) (by decide +kernel)
      (fun o => o - 80) d2_moved (by simp) (by decide) d2_form hpk hA) fun st ⟨g, hA⟩ => .inr ⟨g, ?_⟩
    have e : recsV cs = [(24, val cs 0), (48, val cs 1)] ++ [(72, col cs[2] 0)] := by
      rw [recsV, val_some hi]
      rfl
    rw [e]
    exact hA

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
