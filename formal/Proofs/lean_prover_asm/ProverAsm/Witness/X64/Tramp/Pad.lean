module

public import ProverAsm.Witness.X64.Tramp.PadSlot

/-!
# A task past the inputs (`PadSpec`)

`witness::run`'s trampoline, for a task `t` past the inputs (`.LBB213_81`, directive `749`), copies
the padding block's lanes into block `t` of every slot of the column: for each slot `s`, the `4096`
bytes of the padding lanes from word `512·s` to the column's words from `s·n + 512·t`
(`slot_step`), then returns to the task loop (`.LBB213_3`, directive `34`).

- `Done x m s d`: by the head of slot `s`, slots `0` to `s - 1` copied, memory written only in their
  blocks and in the frame's words the task uses (`WR`);
- `slots_loop`: from the head of slot `s`, the machine reaches the task's end with every slot
  copied, or a stop entry;
- `pad_spec`: `PadSpec k S` from `memcpy`'s contract.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Runtime (WordAt wordOf MemcpySpec AtStop stopEntries)

/-- What a padding task writes besides the column: `memcpy`'s scratch, the return slot and the
frame's words up to `88`; the frame's words `160` to `224`. -/
@[expose] public def WR (x : PadCtx) (p : BitVec 64) : Prop :=
  x.F.toNat - x.S ≤ p.toNat ∧ p.toNat < x.F.toNat + 96 ∨
    x.F.toNat + 168 ≤ p.toNat ∧ p.toNat < x.F.toNat + 240

section
variable [Kraken.Labels]

/-- **By the head of slot `s`**: slots `0` to `s - 1` copied from the padding lanes as they were
at `m`; memory written only in their blocks and in `WR`, kept mapped; RSP, RBP, the direction
flag. -/
public structure Done (x : PadCtx) (m : MachineData) (s : Nat) (d : MachineData) : Prop where
  copied : ∀ s' < s, Copied m.dmem d.dmem (x.D s') (x.P s') 4096
  same : SameOutside m.dmem d.dmem (fun p ↦ (∃ s' < s, InRange (x.D s') 4096 p) ∨ WR x p)
  kept : Kept m.dmem d.dmem
  rsp : rspOf d = x.f
  rbp : reg d .rbp = reg m .rbp
  df : d.df = false

end

public section
variable [Kraken.Labels] {x : PadCtx}

/-- Slot `s`'s block in the column. -/
theorem D_bounds (hx : PadOk x) {s : Nat} (hs : s < x.slots) :
    (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t) ∧
      (x.D s).toNat + 4096 ≤ x.col.toNat + 8 * (x.slots * x.n) := by
  have hsn : s * x.n + x.n ≤ x.slots * x.n := (Nat.succ_mul s x.n) ▸ Nat.mul_le_mul_right x.n hs
  have := hx.tn; have := hx.colN
  have hd : (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t) := by
    unfold PadCtx.D; rw [toNat_add_ofNat_of (by omega)]
  exact ⟨hd, by omega⟩

/-- Blocks of two slots are apart. -/
theorem D_apart (hx : PadOk x) {s s' : Nat} (hs : s < x.slots) (hlt : s' < s) :
    (x.D s').toNat + 4096 ≤ (x.D s).toNat := by
  have h1 := (D_bounds hx hs).1
  have h2 := (D_bounds hx (Nat.lt_trans hlt hs)).1
  have hsn : s' * x.n + x.n ≤ s * x.n := (Nat.succ_mul s' x.n) ▸ Nat.mul_le_mul_right x.n hlt
  have := hx.tn
  omega

/-- A block's bytes miss the stack's. -/
theorem D_stack (hx : PadOk x) {s : Nat} (hs : s < x.slots) {i : Nat} (hi : i < 4096) :
    (x.D s + BitVec.ofNat 64 i).toNat = (x.D s).toNat + i ∧
      ((x.D s).toNat + i < x.F.toNat - x.S ∨ x.F.toNat + 1320 ≤ (x.D s).toNat + i) := by
  obtain ⟨h1, h2⟩ := D_bounds hx hs
  have hcs := hx.colStk; have := hx.colN; have hsk := stk_toNat hx; have hF := F_toNat hx
  have := hx.fS; have := hx.fN
  have hsn : 0 < x.slots * x.n := Nat.mul_pos (by omega) (by have := hx.tn; omega)
  unfold Apart at hcs
  exact ⟨toNat_add_ofNat_of (by omega), by omega⟩

/-- **A slot's step keeps what is done**: after slot `s`, slots `0` to `s` are done. -/
theorem done_step (hx : PadOk x) {m d d' : MachineData} {s : Nat} (hs : s < x.slots)
    (hD : Done x m s d) (hS : SlotStep x s d d') : Done x m (s + 1) d' := by
  have N := slotNums hx hs hS.padOk
  -- Slot `s`'s padding lanes are as they were at `m`.
  have hP : ∀ i < 4096, ¬ ((∃ s' < s, InRange (x.D s') 4096 (x.P s + BitVec.ofNat 64 i)) ∨
      WR x (x.P s + BitVec.ofNat 64 i)) := by
    intro i hi
    have := N.pB; have := N.pN; have hps := hx.padStk N.padPos; have := hx.padN
    have hcp := hx.colPad; have := hx.colN
    have hsk := stk_toNat hx; have hF := F_toNat hx; have := hx.fS
    unfold Apart at hps hcp
    have e : (x.P s + BitVec.ofNat 64 i).toNat = (x.P s).toNat + i := toNat_add_ofNat_of (by omega)
    rintro (⟨s', hs', hin⟩ | hin)
    · obtain ⟨h1, h2⟩ := D_bounds hx (Nat.lt_trans hs' hs)
      rw [inRange_iff (by omega), e] at hin
      omega
    · unfold WR at hin; rw [e] at hin; omega
  -- Earlier slots' blocks miss slot `s`'s writes.
  have hold : ∀ s' < s, ∀ i < 4096,
      ¬ (InRange (x.D s) 4096 (x.D s' + BitVec.ofNat 64 i) ∨ x.Fr (x.D s' + BitVec.ofNat 64 i)) := by
    intro s' hs' i hi
    have ha := D_apart hx hs hs'
    obtain ⟨e, hst⟩ := D_stack hx (Nat.lt_trans hs' hs) hi
    obtain ⟨h1, h2⟩ := D_bounds hx hs
    have := hx.colN
    rintro (hin | hin)
    · rw [inRange_iff (by omega), e] at hin; omega
    · unfold PadCtx.Fr at hin; rw [e] at hin; omega
  refine ⟨fun s' hs' ↦ ?_, (hD.same.trans hS.same).mono fun p hp ↦ ?_, hD.kept.trans hS.kept,
    hS.rsp, hS.rbp.trans hD.rbp, hS.df⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | rfl
    · exact (hD.copied s' hlt).post hS.same (hold s' hlt)
    · exact Copied.pre hD.same hS.copied hP
  · rcases hp with (⟨s', hs', h⟩ | h) | h | h
    · exact .inl ⟨s', Nat.lt_succ_of_lt hs', h⟩
    · exact .inr h
    · exact .inl ⟨s, Nat.lt_succ_self s, h⟩
    · right; unfold PadCtx.Fr at h; unfold WR; omega

end

section
variable [Host] {k : Nat} {x : PadCtx}

/-- **The slot loop**: from the head of slot `s` with slots `0` to `s - 1` done, the machine reaches
the task's end with every slot done, or a stop entry. -/
public theorem slots_loop (hp : Placed code k) (hmc : MemcpySpec x.S) (hx : PadOk x)
    {m : MachineData} : ∀ (j s : Nat) {d : MachineData}, x.slots - s = j + 1 → SlotHead x s d →
      Done x m s d → Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
        (st.pc = Host.addrOf (k + taskEnd) ∧ Done x m x.slots st.data))
        ⟨d, Host.addrOf (k + slotAt)⟩ := by
  intro j
  induction j with
  | zero =>
    intro s d hj h hD
    refine (slot_step hp hmc hx h).mono fun st hst ↦ ?_
    rcases hst with hs | ⟨hS, ⟨hlt, -⟩ | ⟨heq, hpc⟩⟩
    · exact .inl hs
    · omega
    · exact .inr ⟨hpc, heq ▸ done_step hx h.slot hD hS⟩
  | succ j ih =>
    intro s d hj h hD
    refine (slot_step hp hmc hx h).bind fun st hst ↦ ?_
    rcases hst with hs | ⟨hS, ⟨-, hpc, h'⟩ | ⟨heq, -⟩⟩
    · exact .done _ (.inl hs)
    · obtain ⟨d', pc'⟩ := st
      simp only at hpc
      subst hpc
      exact ih (s + 1) (by omega) h' (done_step hx h.slot hD hS)
    · omega

end

end ProverAsm.Witness.X64.Tramp
