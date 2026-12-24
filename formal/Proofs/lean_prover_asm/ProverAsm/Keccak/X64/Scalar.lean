module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Keccak.X64.ScalarHead
public import ProverAsm.Keccak.X64.ScalarMid

/-!
# The scalar `keccak_f` of the `x86v3clmul` tier meets its contract

`keccakF_specIn`: `keccak256_x86v3clmul::keccak_f`, placed anywhere in the program, meets
`KeccakFSpecIn`: from its entry, with the stack, the round constants and the 200 bytes at RDI as
`KeccakFPre` asks, it returns with those bytes Keccak-f[1600] of their lanes, having written only
them and its stack, the callee-saved registers and the direction flag kept; each step reads only
its frame, the state and the round constants (`keccakFRd`) and writes only its frame and the state
(`keccakFWr`). `keccakF_correct` is its `KeccakFSpec`, the check dropped.

The run, by its cuts (`Scalar.node`): the prologue's walk to the loop's head (`entry_edge`), then
from each cut the walk to the next, a round further (`round_edge`), until the last turn's second
round returns (`exit_post`); `Cfg.specAcc` chains them by the rounds left. Every walk's regions are
the frame, the state and, read-only, the round constants (`entry_in`, `cut_in`), so its steps stay
within them (`At.walkAcc`). The direction flag is the entry's at every cut (`Fact`).
-/

namespace ProverAsm.Keccak.X64.Scalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Keccak.Keccak256KeccakF
open ProverAsm.Statement (stackOf)

public section

theorem node_even (q : Nat) : node (2 * q) = head q := by
  simp [node]

theorem node_odd (q : Nat) : node (2 * q + 1) = mid q := by
  simp only [node, Nat.mul_add_mod_self_left, Nat.reduceMod, one_ne_zero, ↓reduceIte]
  congr 1
  omega

theorem entry_label : ProverX64V3Clmul.Keccak.Keccak256KeccakF.code[0]? = some (.label Statement.Keccak.keccakFSym) := rfl

section
variable [Kraken.Labels] {m0 : MachineData} {g : Nat → BitVec 64}

/-- The entry's regions, the frame of `n` bytes and the state, are within `keccakFRdAt n` and
`keccakFWrAt n`. -/
theorem entry_in {n : Nat} (hf : Fixed m0 n g) (d : MachineData) (ret : BitVec 64) :
    (∀ (r : Nat) (b : BitVec 64) (sz : Nat), ((Cut.entry n [(5, 200)]).env g d ret).regions[r]? = some (b, sz) →
      ∀ i < sz, keccakFRdAt n m0 (b + BitVec.ofNat 64 i)) ∧
    (∀ (r : Nat) (b : BitVec 64) (sz : Nat), ((Cut.entry n [(5, 200)]).env g d ret).regions[r]? = some (b, sz) →
      r ∉ ((Cut.entry n [(5, 200)]).env g d ret).roRegions → ∀ i < sz, keccakFWrAt n m0 (b + BitVec.ofNat 64 i)) := by
  have hr : ((Cut.entry n [(5, 200)]).env g d ret).regions = [(g 17, n + 8), (g 5, 200)] := rfl
  have h : ∀ (r : Nat) (b : BitVec 64) (sz : Nat), ((Cut.entry n [(5, 200)]).env g d ret).regions[r]? = some (b, sz) →
      ∀ i < sz, keccakFWrAt n m0 (b + BitVec.ofNat 64 i) := fun r b sz hb i hi => by
    rw [hr] at hb
    match r, hb with
    | 0, hb => cases hb; exact .inl (by rw [← frame_eq hf]; exact inRange_base_add hi)
    | 1, hb => cases hb; exact .inr (by rw [← rdi_eq hf]; exact inRange_base_add hi)
    | _ + 2, hb => simp at hb
  exact ⟨fun r b sz hb i hi => (h r b sz hb i hi).imp id .inl, fun r b sz hb _ => h r b sz hb⟩

/-- A cut's regions, the frame of `n` bytes, the state and the round constants (read-only), are within
`keccakFRdAt n` and `keccakFWrAt n`. -/
theorem cut_in {n : Nat} {c : Cut} (hc : c.rs = [(17, n + 8), (5, 200), (18, 192)]) (hro : c.ro = [2])
    (hf : Fixed m0 n g) (h18 : g 18 = rcAt) (d : MachineData) (ret : BitVec 64) :
    (∀ (r : Nat) (b : BitVec 64) (sz : Nat), (c.env g d ret).regions[r]? = some (b, sz) →
      ∀ i < sz, keccakFRdAt n m0 (b + BitVec.ofNat 64 i)) ∧
    (∀ (r : Nat) (b : BitVec 64) (sz : Nat), (c.env g d ret).regions[r]? = some (b, sz) →
      r ∉ (c.env g d ret).roRegions → ∀ i < sz, keccakFWrAt n m0 (b + BitVec.ofNat 64 i)) := by
  refine ⟨fun r b sz hb i hi => ?_, fun r b sz hb hr i hi => ?_⟩ <;> rw [cut_regions hc] at hb
  · match r, hb with
    | 0, hb => cases hb; exact .inl (by rw [← frame_eq hf]; exact inRange_base_add hi)
    | 1, hb => cases hb; exact .inr (.inl (by rw [← rdi_eq hf]; exact inRange_base_add hi))
    | 2, hb => cases hb; exact .inr (.inr (by rw [← h18]; exact inRange_base_add hi))
    | _ + 3, hb => simp at hb
  · match r, hb, hr with
    | 0, hb, _ => cases hb; exact .inl (by rw [← frame_eq hf]; exact inRange_base_add hi)
    | 1, hb, _ => cases hb; exact .inr (by rw [← rdi_eq hf]; exact inRange_base_add hi)
    | 2, _, hr => exact absurd (by rw [show (c.env g d ret).roRegions = c.ro from rfl, hro]; decide) hr
    | _ + 3, hb, _ => simp at hb

end

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The return the contract of a `keccak_f` with `n` bytes of stack asks for, the direction flag the
entry's. -/
abbrev DoneAt (n : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PostAt n m0 st.data ∧ st.data.df = m0.df

/-- The return `keccak_f`'s contract asks for, the direction flag the entry's. -/
abbrev Done (m0 : MachineData) (st : MachineState) : Prop := DoneAt Statement.Keccak.keccakFStack m0 st

/-- **From a cut**: the machine returns, or reaches the next cut, a round further, each step within
`keccakFRd` and `keccakFWr`. -/
theorem node_step (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) (hpre : Statement.Keccak.KeccakFPre m0) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k m0 280 (node j) (Xf 280) (Fact m0 j) g st) :
    Eventually (step1Acc (keccakFRd m0) (keccakFWr m0) Host.exe) (fun st' => Done m0 st' ∨ ∃ j' g',
      At k m0 280 (node j') (Xf 280) (Fact m0 j') g' st' ∧ 24 - j' < 24 - j) st := by
  have hj := hA.p.1
  have h18 := hA.p.2.1
  obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q ∨ j = 2 * q + 1 := ⟨j / 2, by omega⟩
  · rw [node_even] at hA
    obtain ⟨hRd, hWr⟩ := cut_in (n := 280) (c := head q) rfl rfl hA.fixed h18 st.data _
    refine At.walkAcc hp hA (runH q (by omega)) (by simp [AllOf, Stop.RetOk]) hRd hWr
      ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    have h := round_edge (A := head q) (B := mid q) (S := outH q) (σ := σH q) rfl rfl rfl rfl hpre hA
      hm hpc (chkH q (by omega)) (by omega)
    rw [← node_odd] at h
    exact .done _ (.inr ⟨_, _, h, by omega⟩)
  · rw [node_odd] at hA
    obtain ⟨hRd, hWr⟩ := cut_in (n := 280) (c := mid q) rfl rfl hA.fixed h18 st.data _
    by_cases hq : q < 11
    · refine At.walkAcc hp hA (runM q hq) (by simp [AllOf, Stop.RetOk]) hRd hWr
        ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
      have h := round_edge (A := mid q) (B := head (q + 1)) (S := outM q) (σ := σM q) rfl rfl rfl rfl
        hpre hA hm hpc (chkM q hq) (by omega)
      rw [← node_even, show 2 * q + 1 + 1 = 2 * (q + 1) by omega] at h
      exact .done _ (.inr ⟨_, _, h, by omega⟩)
    · obtain rfl : q = 11 := by omega
      exact At.walkAcc hp hA runM11 (by simp [AllOf, Stop.RetOk]) hRd hWr
        ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl (exit_post hpre hA hm hpc chkX)), trivial⟩

/-- **`keccak_f`'s run**: from its entry, in a state `KeccakFPre` describes, the machine returns
as `KeccakFPost` says, the direction flag the entry's, each step within `keccakFRd` and
`keccakFWr`. -/
theorem keccakF_run (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) (hpre : Statement.Keccak.KeccakFPre m0) :
    Eventually (step1Acc (keccakFRd m0) (keccakFWr m0) Host.exe) (Done m0)
      ⟨m0, Kraken.label! Statement.Keccak.keccakFSym⟩ := by
  rw [hp.label entry_label, Nat.add_zero]
  have hA : At k m0 280 entry (Xf 280) (fun _ _ => True) (fixedG m0 280) ⟨m0, Host.addrOf k⟩ :=
    At.entry (wf_entry (n := 280) hpre).toWFRo trivial
  obtain ⟨hRd, hWr⟩ := entry_in (m0 := m0) (n := 280) hA.fixed m0 _
  refine At.walkAcc hp hA runE (by simp [AllOf, Stop.RetOk]) hRd hWr ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 : At k m0 280 (node 0) (Xf 280) (Fact m0 0) _ st' := entry_edge hpre hA hm hpc chkE
  exact Cfg.specAcc (node := node) (X := fun _ => Xf 280) (fact := Fact m0) (μ := fun j _ _ => 24 - j)
    (fun _ _ _ h => node_step hp hpre h) h0

/-- **The scalar `keccak_f` meets its contract, its accesses confined**, placed anywhere in the
program. -/
theorem keccakF_specIn (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) : KeccakFSpecIn :=
  fun _ hpre => ((keccakF_run hp hpre).monoR fun _ ⟨h1, h2, ⟨h3, h4⟩, hdf⟩ =>
    ⟨h1, h2, h3, h4, hdf.trans hpre.1⟩).toIn

/-- **The scalar `keccak_f` meets its contract**, placed anywhere in the program. -/
theorem keccakF_correct (hp : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) :
    Statement.Keccak.KeccakFSpec :=
  fun m hpre => (keccakF_specIn hp m hpre).ofIn.step1

end

end

end ProverAsm.Keccak.X64.Scalar
