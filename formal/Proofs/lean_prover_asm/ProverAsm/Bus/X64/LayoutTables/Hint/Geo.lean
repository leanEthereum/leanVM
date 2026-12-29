module

public import ProverAsm.Bus.X64.LayoutTables.Hint.Walks
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees

/-!
# `keccak_columns`' `size_hint`: the regions

Both functions have the same three regions: the stack, the 24 bytes of the result (RDI), the `n` bytes of the chain
(RSI), read-only (`Geo`). From it: the environment of a cut is well formed (`Geo.wf`), a function is at its entry cut
(`Geo.entry_at`), the writes of a leaf are the stack's or the result's (`Geo.lim`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The regions: `S` bytes of stack, the result, `n` bytes of the chain. -/
structure Geo (S n : Nat) (m : MachineData) : Prop where
  stack : StackOk m S
  res : Mapped m.dmem (reg m .rdi) 24
  resOff : OffStack m S (reg m .rdi) 24
  chain : Mapped m.dmem (reg m .rsi) n
  chainOff : OffStack m S (reg m .rsi) n
  apart : Apart (reg m .rdi) 24 (reg m .rsi) n

/-- The base of a frame of `F` bytes below the return address. -/
abbrev fb (F : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 F

/-- The stack below the frame: a callee's. -/
def OutS (S F : Nat) (m : MachineData) (a : BitVec 64) : Prop := InRange (fb S m) (S - F) a

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- What a function may write: its stack and the result. -/
def Wr (S : Nat) (m : MachineData) (a : BitVec 64) : Prop := scratch m S a ∨ InRange (reg m .rdi) 24 a

/-- `UsizeAt` at every eighth byte: the bytes are data memory. -/
theorem mapped_words {d : DataMem} {a : BitVec 64} {n : Nat} {f : Nat → Nat}
    (h : ∀ i < n, UsizeAt d (off a (8 * i)) (f i)) : Mapped d a (8 * n) := fun j hj => by
  have := bytes_of_usizeAt (h (j / 8) (by omega)) (j % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (j / 8) + j % 8 = j by omega] at this
  rw [this]
  rfl

section
variable {S F n : Nat} {m : MachineData}

theorem Geo.fb_nat (h : Geo S n m) (hF : F ≤ S) : (fb F m).toNat = (rspOf m).toNat - F :=
  rsp_sub (Nat.le_trans hF h.stack.1)

/-- A range of the frame is data memory. -/
theorem Geo.frame_mapped (h : Geo S n m) (hF : F ≤ S) : Mapped m.dmem (fb F m) (F + 8) := fun i hi => by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  have := h.stack.2.2 (S - F + i) (by omega)
  have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + i) = fb F m + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub h1]; omega), rsp_sub h1,
      toNat_add_ofNat _ _ (by rw [h.fb_nat hF]; omega), h.fb_nat hF]
    omega
  rwa [e] at this

/-- A byte of a callee's stack. -/
theorem Geo.out_iff (h : Geo S n m) {a : BitVec 64} :
    OutS S F m a ↔ (rspOf m).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - S + (S - F) := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  unfold OutS
  rw [inRange_iff (by rw [rsp_sub h1]; omega), rsp_sub h1]

/-- A byte of the stack. -/
theorem Geo.scratch_iff (h : Geo S n m) {a : BitVec 64} :
    scratch m S a ↔ (rspOf m).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m).toNat := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub h1]; omega), rsp_sub h1]
  omega

theorem Geo.off_frame (h : Geo S n m) (hF : F ≤ S) {b : BitVec 64} {l : Nat} (hb : OffStack m S b l) :
    Apart b l (fb F m) (F + 8) := by
  have h1 := h.stack.1
  have := hb.2
  unfold Apart at this ⊢
  rw [rsp_sub h1] at this
  rw [h.fb_nat hF]
  omega

theorem Geo.off_out (h : Geo S n m) {b : BitVec 64} {l : Nat} (hb : OffStack m S b l) {i : Nat} (hi : i < l) :
    ¬OutS S F m (b + BitVec.ofNat 64 i) := fun ho => by
  have h1 := h.stack.1
  have h2 := h.out_iff.mp ho
  have h3 : b.toNat + l ≤ 2 ^ 64 := hb.1
  have h4 := hb.2
  unfold Apart at h4
  rw [rsp_sub h1] at h4
  rw [toNat_add_ofNat _ _ (by omega)] at h2
  omega

end

section
variable [Host] {k S F n : Nat} {m : MachineData}

/-- The regions of the entry's environment. -/
theorem entry_regions {F n : Nat} {lw : List Write} {ret : Nat} {d : MachineData} :
    ((Cut2.entry F [(5, 24), (4, n)] [] lw ret [2]).envAt k (entryG m F []) d).regions =
      [(fb F m, F + 8), (reg m .rdi, 24), (reg m .rsi, n)] := by
  show [(entryG m F [] 17, F + 8), (entryG m F [] 5, 24), (entryG m F [] 4, n)] = _
  have h17 : entryG m F [] 17 = fb F m := by rw [entryG_low (by decide)]; rfl
  have h5 : entryG m F [] 5 = reg m .rdi := by rw [entryG_low (by decide)]; exact fixedG_reg m F .rdi
  have h4 : entryG m F [] 4 = reg m .rsi := by rw [entryG_low (by decide)]; exact fixedG_reg m F .rsi
  rw [h17, h5, h4]

/-- **The entry's environment is well formed.** -/
theorem Geo.wf (h : Geo S n m) (hF : F ≤ S) {lw : List Write} {ret : Nat} :
    ((Cut2.entry F [(5, 24), (4, n)] [] lw ret [2]).envAt k (entryG m F []) m).WFRo := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  have hfb := h.fb_nat hF
  have hD := h.off_frame hF h.resOff
  have hN := h.off_frame hF h.chainOff
  have hA := h.apart
  refine ⟨fun r b l hb => ?_, fun r b l hb => ?_, fun r r' b b' l l' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + (F + 8) ≤ _; rw [hfb]; omega
    | 1, hb => cases hb; exact h.resOff.1
    | 2, hb => cases hb; exact h.chainOff.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact h.frame_mapped hF
    | 1, hb => cases hb; exact h.res
    | 2, hb => cases hb; exact h.chain
  · have hro' : r ∉ [2] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hD hN hA
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'

/-- **At the entry**, the chain's known words `lw` numbers. -/
theorem Geo.entry_at (h : Geo S n m) (hF : F ≤ S) {lw : List Write} {ret : Nat}
    (hw : ∀ w ∈ lw, w.r = 2 ∧ w.n = 8 ∧ ∃ v, w.v = .lit v ∧ UsizeAt m.dmem (off (reg m .rsi) w.off) v) :
    At2 k m F (OutS S F m) NoH (Cut2.entry F [(5, 24), (4, n)] [] lw ret [2]) (fun _ d => d = m) (entryG m F [])
      ⟨m, Host.addrOf k⟩ := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  refine At2.entry2 (h.wf hF) (fun w hm i hi => ?_) (fun r b l hr i hi => ?_) rfl
  · obtain ⟨hr, hn, v, hv, hu⟩ := hw w hm
    have hb : ((Cut2.entry F [(5, 24), (4, n)] [] lw ret [2]).envAt k (entryG m F []) m).base w.r = reg m .rsi := by
      apply Env.base_eq (n := n)
      rw [entry_regions, hr]
      rfl
    rw [hb, hv, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact bytes_of_usizeAt hu i (hn ▸ hi)
  · have hr' : ((Cut2.entry F [(5, 24), (4, n)] [] lw ret [2]).envAt k (entryG m F []) m).regions[r]? =
        some (b, l) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr =>
      cases hr
      intro ho
      have := h.out_iff.mp ho
      rw [toNat_add_ofNat _ _ (by rw [h.fb_nat hF]; omega), h.fb_nat hF] at this
      omega
    | 1, hr => cases hr; exact h.off_out h.resOff hi
    | 2, hr => cases hr; exact h.off_out h.chainOff hi

omit [Host] in
/-- **A leaf's writes**, on the frame below the return address or in the result. -/
theorem Geo.lim (h : Geo S n m) (hF : F ≤ S) {env : Env} (h0 : env.regions[0]? = some (fb F m, F + 8))
    (h1 : env.regions[1]? = some (reg m .rdi, 24)) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (ha : InLim env lim a) : Wr S m a := by
  have hs := h.stack.1
  obtain ⟨q, hq, b, sz, hb, h2, h3⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [h4, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [h.fb_nat hF] at h2 h3
    exact .inl (h.scratch_iff.mpr ⟨by omega, by omega⟩)
  · rw [h4, h1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inr ((inRange_iff h.resOff.1).mpr ⟨by omega, by omega⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Hint
