module

public import ProverAsm.Bus.X64.LayoutTables.ESquare.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `E::square`'s entry facts

From `ESquarePre`: the entry cut's regions (the frame, `out`, `x` and the constant at its label,
`entry_regions`) are well formed (`entry_wf`: `out` apart from the frame, `x` and the constant; the
frame from `x` and the constant; `x` and the constant read-only), the constant holds its words
(`entry_words`) and is 16-byte aligned (`entry_bounds`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.ESquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section
variable [Host] {k S : Nat} {m0 : MachineData} {x : E}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 labs

/-- The constant's address. -/
abbrev cst : BitVec 64 := (Kraken.label! ".LCPI1161_0").toBitVec

/-- **The entry's regions**: the frame, 48 bytes below the return address and it, `out`, `x`, the
constant. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 24), (reg m0 .rsi, 24), (cst, 16)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 24), (g0 m0 4, 24), (g0 m0 18, 16)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rsi
  have h18 : g0 m0 18 = cst := by
    unfold g0 entryG
    rw [dite_eq_left ⟨by decide, by decide⟩]
    rfl
  rw [h17, h5, h4, h18]

/-- The constant: its bytes, off the stack, aligned. -/
theorem cst_at (hpre : ESquarePre S x m0) : Statement.TableAt m0 S (".LCPI1161_0", List.replicate 16 0x55) :=
  hpre.2.1 _ (List.mem_singleton.mpr rfl)

/-- A range off the stack is apart from the frame. -/
theorem off_frame (hpre : ESquarePre S x m0) (hS : 48 ≤ S) {b : BitVec 64} {n : Nat}
    (h : OffStack m0 S b n) : Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  rw [rsp_sub (by omega)]
  omega

/-- **The entry is well formed.** -/
theorem entry_wf (hpre : ESquarePre S x m0) (hS : 48 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨-, ⟨hcm, hcnw, hcap⟩, -⟩ := cst_at hpre
  change Mapped m0.dmem cst 16 at hcm
  change NoWrap cst 16 at hcnw
  change Apart cst 16 (Statement.stackOf m0 S) (S + 8) at hcap
  have hFO := off_frame hpre hS hpre.2.2.2.2.1
  have hFX := off_frame hpre hS hpre.2.2.2.2.2.1
  obtain ⟨⟨hS0, hS1, hmapS⟩, -, hx, hmapO, hoO, hoX, hOX, hOT⟩ := hpre
  have hOC := hOT _ (List.mem_singleton.mpr rfl)
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hFC : Apart cst 16 (rspOf m0 - BitVec.ofNat 64 48) 56 := by
    unfold Apart Statement.stackOf at hcap
    unfold Apart
    unfold NoWrap at hcnw
    rw [rsp_sub hS0] at hcap
    rw [hlo]
    omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 48) 56 := fun i hi => by
    have := hmapS (S - 48 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 + i) =
      rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + 56 ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact hoO.1
    | 2, hb => cases hb; exact hoX.1
    | 3, hb => cases hb; exact hcnw
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapO
    | 2, hb => cases hb; exact esAt_mapped hx
    | 3, hb => cases hb; exact hcm
  · have hro' : r ∉ [2, 3] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFO hFX hFC hOX hOC
    simp only [List.length_replicate] at hOC
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'

/-- **The constant's words at the entry.** -/
theorem entry_words (hpre : ESquarePre S x m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hb : (entry.envAt k (g0 m0) m0).base 3 = cst := by
    show (((entry.envAt k (g0 m0) m0).regions[3]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  have hbytes := (cst_at hpre).1
  have hv : ∀ i < 8, byteOf (BitVec.ofNat 64 0x5555555555555555) i = 85 := by decide
  intro w hw i hi
  simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;>
  · simp only at hi ⊢
    rw [hb, hbytes _ (by simp; omega), List.getElem_replicate]
    exact congrArg some (hv i hi).symm

/-- **The constant is 16-byte aligned.** -/
theorem entry_bounds (hpre : ESquarePre S x m0) :
    ∀ q ∈ alignW, (q.1.eval (entry.envAt k (g0 m0) m0)).toNat < q.2 := by
  have hb : (entry.envAt k (g0 m0) m0).base 3 = cst := by
    show (((entry.envAt k (g0 m0) m0).regions[3]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  have hal : cst.toNat % Statement.tableAlign ".LCPI1161_0" = 0 := (cst_at hpre).2.2
  intro q hq
  simp only [alignW, alignFactAt, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((entry.envAt k (g0 m0) m0).base 3 + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  have : Statement.tableAlign ".LCPI1161_0" = 16 := by decide
  rw [this] at hal
  omega

/-- **The frame's bytes below the return address are scratch stack.** -/
theorem frame_scratch (hpre : ESquarePre S x m0) (hS : 48 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {a : BitVec 64}
    (h : InLim env [(0, 0, 48)] a) : scratch m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hS0, -, -⟩ := hpre.1
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratch InRange
  rw [BitVec.toNat_sub, rsp_sub hS0]
  simp only [hlo] at h1 h2
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.ESquare
