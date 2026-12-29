module

public import ProverAsm.Bus.X64.LayoutTables.IterDrop.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild
public import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# The drop glue of `array::IntoIter<Option<Form>, 3>` meets its contract on an empty range

The entry walk's two leaves: the loop over the alive range (directive 21), whose condition (`end ≠ start`) the
precondition contradicts, as the two words hold the same bytes (`load_eq`); and the return, which writes only the
frame, 72 bytes below the return address and so on the scratch stack (`frame_scratch`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.IterDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.LayoutFormIntoIter2

set_option Elab.async false

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 72 []

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 72 := by
  rw [g0, entryG_low (by decide)]
  rfl

theorem g0_5 : g0 m0 5 = reg m0 .rdi := by
  rw [g0, entryG_low (by decide)]
  exact fixedG_reg m0 72 .rdi

/-- **The entry's regions**: the frame with the return address, and the iterator's range. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 72, 80), (reg m0 .rdi, 16)] := by
  show [(g0 m0 17, 80), (g0 m0 5, 16)] = _
  rw [g0_17, g0_5]

omit [Host] in
/-- The stack's bounds. -/
theorem stack_bounds (hpre : IntoIterDropEmptyPre S m0) :
    72 ≤ S ∧ S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.2.1, hpre.1.1, hpre.1.2.1⟩

omit [Host] in
theorem length_wb (a : Nat) : (LeanVM.Protocol.KeccakHash.wordBytes a.toUInt64).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

omit [Host] in
/-- The iterator's 16 bytes are data memory. -/
theorem iter_mapped (hpre : IntoIterDropEmptyPre S m0) : Mapped m0.dmem (reg m0 .rdi) 16 := by
  obtain ⟨-, -, -, a, ⟨-, h0⟩, ⟨-, h8⟩⟩ := hpre
  intro i hi
  rcases Nat.lt_or_ge i 8 with h | h
  · rw [h0 i (by rw [length_wb]; exact h)]
    rfl
  · have := h8 (i - 8) (by rw [length_wb]; omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
    rw [this]
    rfl

/-- **The entry is well formed.** -/
theorem entry_wf (hpre : IntoIterDropEmptyPre S m0) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h72, hS0, hS1⟩ := stack_bounds hpre
  have hmi := iter_mapped hpre
  obtain ⟨⟨-, -, hmapS⟩, -, ⟨hnw, hap⟩, -⟩ := hpre
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  have h72' : (rspOf m0 - BitVec.ofNat 64 72).toNat = (rspOf m0).toNat - 72 := rsp_sub (by omega)
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 72) 80 := fun i hi => by
    have := hmapS (S - 72 + i) (by omega)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 72 + i) =
        rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, rsp_sub hS0, h72', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : S - 72 + i < 2 ^ 64 := by omega
      have : i < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt (by omega : S - 72 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    rwa [he] at this
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + 80 ≤ _; rw [h72']; omega
    | 1, hb => cases hb; exact hnw
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmi
  · have hro' : r ∉ [1] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [h72']; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : IntoIterDropEmptyPre S m0) :
    At2 k m0 72 NoOut NoH entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hpre) (fun w hw => by cases hw) (fun _ _ _ _ _ _ h => h) trivial

/-- **The two words of the range hold the same bytes**: the loads of `end` and `start` agree. -/
theorem load_eq (hpre : IntoIterDropEmptyPre S m0) {d : MachineData} (hd : d.dmem = m0.dmem) :
    (entry.envAt k (g0 m0) d).load 1 8 8 = (entry.envAt k (g0 m0) d).load 1 0 8 := by
  obtain ⟨-, -, -, a, ⟨-, h0⟩, ⟨-, h8⟩⟩ := hpre
  have hb : (entry.envAt k (g0 m0) d).base 1 = reg m0 .rdi := by
    exact Env.base_eq (n := 16) (by rw [entry_regions]; rfl)
  unfold Env.load
  congr 2
  apply List.map_congr_left
  intro i hi
  have hl : i < (LeanVM.Protocol.KeccakHash.wordBytes a.toUInt64).length := by
    rw [length_wb]; simpa using hi
  show (d.dmem.get? _).getD 0 = (d.dmem.get? _).getD 0
  rw [hd, hb]
  have e8 := h8 i hl
  have e0 := h0 i hl
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at e8
  rw [e8, Nat.zero_add, e0]

/-- **The frame is scratch stack**: a byte of the frame's 72 bytes below the return address. -/
theorem frame_scratch (hpre : IntoIterDropEmptyPre S m0) {d : MachineData} {a : BitVec 64}
    (h : InLim (entry.envAt k (g0 m0) d) [(0, 0, 72)] a) : scratch m0 S a := by
  obtain ⟨h72, hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  rw [entry_regions] at hb
  have hb' : b = rspOf m0 - BitVec.ofNat 64 72 := by simp at hb; exact hb.1.symm
  subst hb'
  have h72' : (rspOf m0 - BitVec.ofNat 64 72).toNat = (rspOf m0).toNat - 72 := rsp_sub (by omega)
  simp only at h1 h2
  rw [h72'] at h1 h2
  unfold scratch InRange
  rw [BitVec.toNat_sub, rsp_sub hS0]
  have := a.isLt
  rw [show 2 ^ 64 - ((rspOf m0).toNat - S) + a.toNat = (a.toNat - ((rspOf m0).toNat - S)) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The glue meets its contract on an empty range**, given its code placed. -/
theorem intoIterDropEmpty_spec (hp : Placed code k) : IntoIterDropEmptySpec S := by
  intro m0 hpre
  have hl : Kraken.label! intoIterDropLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hA := entry_at (k := k) hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the loop: `end ≠ start`, which the empty range contradicts
    have h := hc.1
    change (!(CmpOp.apply .eq .W64 ((entry.envAt k (g0 m0) m0).load 1 8 8)
      ((entry.envAt k (g0 m0) m0).load 1 0 8))) = true at h
    rw [load_eq hpre rfl] at h
    simp [CmpOp.apply] at h
  · -- the return
    obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc e1_exit
    have hw : writesWithin wE.S1 [(0, 0, 72)] = true := by
      have := e1_exit
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hs := hm.sameOutside_within hA.wf hw
    exact .done _ ⟨h1, h2, h3, fun a ha => hs a fun h => ha (frame_scratch hpre h), hm.df⟩

#guard_axioms intoIterDropEmpty_spec

end

end

end ProverAsm.Bus.X64.LayoutTables.IterDrop
