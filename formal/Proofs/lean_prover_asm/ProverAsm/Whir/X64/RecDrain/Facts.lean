module

public import ProverAsm.Whir.X64.RecDrain.Cuts
public import ProverAsm.Whir.X64.FoldRows.Kit
public import ProverAsm.Runtime.Bytes

/-!
# The trampoline: its entry state and its memory

`Pre` is what the trampoline's contract gives on a claim (`JobSpec`'s precondition, with
`ClaimOf`), over the job's parameters `Prm`. The function's outer memory `Out` is the runtime's
memory at the entry and the stack below the frame. A byte the function reads (`Mine`: the
environment's words, `WORKER_ID`, the table, the slot, the rows) is data memory at the entry, not
the runtime's and not on the stack (`mine_of`): no dirty range of a cut reaches it but the slot's
(`mine_kept`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir


set_option Elab.async false

@[expose] public section

/-! ## Words -/

/-- A sum of digits is below the next power. -/
theorem digits_lt (b : Nat → Nat) (hb : ∀ i, b i < 256) :
    ∀ n, ((List.range n).map fun j => b j * 256 ^ j).sum < 256 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have := Nat.mul_le_mul_left (256 ^ n) (show b n + 1 ≤ 256 by have := hb n; omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (256 ^ n) (b n)] at this
    rw [Nat.pow_succ]
    omega

/-- The digits of a sum of digits. -/
theorem digit_sum (b : Nat → Nat) (hb : ∀ i, b i < 256) :
    ∀ n, ∀ i < n, ((List.range n).map fun j => b j * 256 ^ j).sum / 256 ^ i % 256 = b i := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hs := digits_lt b hb n
    rcases Nat.lt_or_ge i n with h | h
    · have hk : b n * 256 ^ n = 256 ^ i * (b n * 256 ^ (n - i)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (256 ^ i), Nat.mul_assoc, ← Nat.pow_add,
          Nat.add_sub_cancel' (Nat.le_of_lt h)]
      rw [hk, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mod]
      have h0 : b n * 256 ^ (n - i) % 256 = 0 := by
        obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
        rw [he, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      rw [h0, Nat.add_zero, Nat.mod_mod, ih i h]
    · have hin : i = n := by omega
      subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 256)),
        Nat.div_eq_of_lt hs, Nat.zero_add, Nat.mod_eq_of_lt (hb i)]

/-- **A word's bytes** are its digits. -/
theorem usizeAt_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    UsizeAt d a v := by
  obtain ⟨hm, hv⟩ := h
  have hd8 : ∀ i < 8, wordOf d a 8 / 256 ^ i % 256 = ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat :=
    digit_sum (fun j => ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) (fun j => UInt8.toNat_lt _) 8
  have hlt : v < 2 ^ 64 := by
    rw [← hv]
    exact Nat.lt_of_lt_of_le
      (digits_lt (fun j => ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) (fun j => UInt8.toNat_lt _) 8)
      (by decide)
  have hb : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
    intro i hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hm i hi)
    have hd := hd8 i hi
    rw [hv, hx] at hd
    simp only [Option.getD_some] at hd
    rw [hx]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', ← hd]
  have := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d) (a := a) (x := BitVec.ofNat 64 v)
    fun i hi => by
      rw [hb i hi]
      congr 1
      unfold byteOf
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this

/-- Two ranges of data memory side by side. -/
theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (a + BitVec.ofNat 64 n) n') : Mapped d a (n + n') := fun i hi => by
  by_cases hin : i < n
  · exact h i hin
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

/-- A byte of a range of data memory is data memory. -/
theorem Mapped.of_inRange {d : DataMem} {b : BitVec 64} {n : Nat} (h : Mapped d b n) {a : BitVec 64}
    (ha : InRange b n a) : (d.get? a).isSome := by
  have := h _ ha
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show b + (a - b) = a by bv_omega] at this

/-! ## The job's parameters and the entry state -/

/-- The job's parameters: `T` slots, the environment's addresses, `WORKER_ID` at `cell`, the
slots at `base`, the vectors `p` at `pp` and `eq` at `ep`. -/
structure Prm where
  T : Nat
  data : BitVec 64
  v : BitVec 64
  rc : BitVec 64
  mc : BitVec 64
  pv : BitVec 64
  ev : BitVec 64
  cell : BitVec 64
  base : BitVec 64
  pp : BitVec 64
  ep : BitVec 64
  p : List E
  eq : List E

namespace Prm
variable [Kraken.Labels] (P : Prm)

/-- The job's invariant. -/
abbrev Inv : DataMem → Prop :=
  RecDrainInv P.T P.data P.v P.rc P.mc P.pv P.ev P.cell P.base P.pp P.ep P.p P.eq

/-- The job's bytes. -/
abbrev J : BitVec 64 → Prop :=
  RecDrainJ P.T P.data P.v P.rc P.mc P.pv P.ev P.cell P.base P.pp P.ep P.p P.eq

/-- The tasks: `⌈n / 2048⌉`. -/
abbrev tasks : Nat := (P.p.length + roundChunk - 1) / roundChunk

/-- Worker `i`'s slot. -/
abbrev slot (i : Nat) : BitVec 64 := slotAddr P.base i

end Prm

/-- The `tls_index`'s address. -/
abbrev tlsA [Kraken.Labels] : BitVec 64 := (Kraken.label! tlsIdxLabel).toBitVec

/-- The table's address. -/
abbrev tabA [Kraken.Labels] : BitVec 64 := (Kraken.label! tabLabel).toBitVec

/-- **The entry state of claim `c`**, from the runtime at `σ0`: `JobSpec`'s precondition and
`ClaimOf`; no byte of the job's or of the stack is a GOT slot's (`OffRt`'s `GotApart`). -/
def Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (P : Prm) (c : Claim) (σ0 : RtState) (m : MachineData) :
    Prop :=
  reg m .rdi = P.data ∧ (reg m .rsi).toNat = c.start ∧ (reg m .rdx).toNat = c.stop ∧ StackOk m S ∧
    (∀ q, scratchRet m S q → ¬ P.J q) ∧ WordAt m.dmem P.cell 8 c.worker ∧ P.Inv m.dmem ∧
    m.df = false ∧ rt.Inv σ0 m.dmem ∧ (LiveApart σ0 m.dmem ∧ GotSlots σ0 m.dmem) ∧
    (∀ q, P.J q ∨ scratchRet m S q → ¬ σ0.own q) ∧
    c.start < c.stop ∧ c.stop ≤ P.tasks ∧ c.worker < P.T ∧
    ∀ q, P.J q ∨ scratchRet m S q → GotApart q 1

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 112) a

/-- No heap part: the function allocates nothing. -/
def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- A byte the function reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

section
variable [Host] {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState} {m0 : MachineData}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : Pre rt S P c σ0 m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.2.2.2.1.1, hpre.2.2.2.1.2.1⟩

/-- No byte of the job's or of the stack is a GOT slot's. -/
theorem got_apart (hpre : Pre rt S P c σ0 m0) {q : BitVec 64} (h : P.J q ∨ scratchRet m0 S q)
    {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : q ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun he => hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q h l hl i hi (by
    rw [← he]; show (q - q).toNat < 1; simp)

/-- **`__tls_get_addr`'s GOT slot** holds its address and is neither the runtime's nor on the
stack. -/
theorem tls_got (hpre : Pre rt S P c σ0 m0) :
    WordAt m0.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat ∧
      ∀ i < 8, ¬ σ0.own (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m0 S (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i) := by
  have hl : ("__tls_get_addr" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hw, -, ho⟩ := hpre.2.2.2.2.2.2.2.2.2.1.2.1 _ hl
  exact ⟨hw, fun i hi => ⟨ho i hi, fun hs => got_apart hpre (.inr hs) hl hi rfl⟩⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hpre.2.2.2.2.2.2.2.2.2.2.1 a (.inr h)⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hpre.2.2.2.1.2.2 i hi

/-- The frame's 120 bytes, from 112 below the entry's RSP. -/
theorem frame_stack (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 112 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 112 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's or the scratch stack. -/
theorem out_scratch (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- A byte the function reads is not outer memory. -/
theorem Mine.not_out (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => (out_cases hpre ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function reads is not where the entry had no data memory. -/
theorem Mine.not_unm {S : Nat} {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **A job byte that is data memory** is the function's. -/
theorem mine_of (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} (hJ : P.J a) (hm : (m0.dmem.get? a).isSome) :
    Mine σ0 S m0 a :=
  ⟨hm, hpre.2.2.2.2.2.2.2.2.2.2.1 a (.inl hJ), fun hs => hpre.2.2.2.2.1 a hs hJ⟩

end

end

end ProverAsm.Whir.X64.RecDrain
