/-
  Rv64mc.Proof.Layout.BuildLayoutT.Fr

  What `build_layout`'s parts after the outer loop keep of the state at its exit `M0` (label 315), sealed (`Fr`):
  `Mem`, every word below `NEXT` there (`Kb`), `NEXT` no lower, the frame words below `sp + 0xa0` (`Lo`), none of
  which those parts write. Kept by stores into the frame above `sp + 0xa0` (`Fr.slot`), into blocks allocated since
  `M0` (`Fr.fresh`), and by callees writing only frame words above `sp + 0xa0` (`Fr.call`).

  ## Main definitions

  * `Lo`, `Fr`

  ## Main results

  * `Fr.init`, `Fr.mem`, `Fr.get`, `Fr.lo`, `Fr.slot`, `Fr.fresh`, `Fr.call`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Inv

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)

variable {env : Env}

/-- The frame words below `sp + 0xa0` as in `M0`. -/
def Lo (top : Word) (M0 M : MachineState) : Prop :=
  ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat < top.toNat - 384 → M.getMem a = M0.getMem a

/-- **What the parts after the outer loop keep of its exit `M0`**: `Mem`, `NEXT` at the entry at most `NEXT` at
    `M0`, at most `NEXT` now, every word below `NEXT` at `M0`, the frame words below `sp + 0xa0`. -/
@[irreducible] def Fr (env : Env) (ret top : Word) (regs : Reg → Word) (m M0 M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ (env.next m).toNat ≤ (env.next M0).toNat ∧
    (env.next M0).toNat ≤ (env.next M).toNat ∧ Kb (env.next M0).toNat M0 M ∧ Lo top M0 M

variable {ret top : Word} {regs : Reg → Word} {m M0 M : MachineState}

theorem Fr.init (h : Mem env ret top regs m M0) : Fr env ret top regs m M0 M0 := by
  unfold Fr; exact ⟨h, h.next_le, Nat.le_refl _, Kb.refl _ _, fun _ _ _ => rfl⟩

theorem Fr.mem (h : Fr env ret top regs m M0 M) : Mem env ret top regs m M := by unfold Fr at h; exact h.1

/-- The facts `Fr` seals. -/
theorem Fr.get (h : Fr env ret top regs m M0 M) :
    (env.next m).toNat ≤ (env.next M0).toNat ∧ (env.next M0).toNat ≤ (env.next M).toNat ∧
      Kb (env.next M0).toNat M0 M ∧ Lo top M0 M := by unfold Fr at h; exact h.2

/-- A frame word below `sp + 0xa0` as at `M0`. -/
theorem Fr.lo (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : Fr env ret top regs m M0 M) {c : Word}
    (hc1 : 18446744073709551072 ≤ c.toNat) (hc2 : c.toNat < 18446744073709551232) :
    M.getMem (top + c) = M0.getMem (top + c) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact h.get.2.2.2 _ (by omega) (by omega)

/-- **`Fr` across a store into the frame** above `sp + 0xa0`, below the saved words. -/
theorem Fr.slot (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word}
    (hc1 : 18446744073709551232 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504)
    (h : Fr env ret top regs m M0 M) : Fr env ret top regs m M0 (M.setMem (top + c) v) := by
  unfold Fr at h ⊢
  obtain ⟨hM, h1, h2, hk, hl⟩ := h
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have hn : env.next (M.setMem (top + c) v) = env.next M := next_slot hlim (by omega)
  refine ⟨ms hlim (by omega) hc2 hM, h1, by rw [hn]; exact h2, hk.slot hlim (by have := hM.1.2.1; omega) (by omega),
    fun a ha1 ha2 => ?_⟩
  rw [get_ne (by omega)]; exact hl a ha1 ha2

/-- **`Fr` across a store into a block allocated since `M0`.** -/
theorem Fr.fresh (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {a v : Word} (ha : (env.next M0).toNat ≤ a.toNat)
    (ha' : a.toNat + 8 ≤ (env.next M).toNat) (h : Fr env ret top regs m M0 M) :
    Fr env ret top regs m M0 (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  unfold Fr at h ⊢
  obtain ⟨hM, h1, h2, hk, hl⟩ := h
  have hlay := env.layout
  have hnx := hM.1.2.1
  obtain ⟨hM', hn⟩ := hM.fresh (K := 104) Runtime.SavedT.slots_le (by omega) (by omega) ha'
  refine ⟨⟨hM', h1, by rw [hn]; exact h2, hk.store ha, fun b hb1 hb2 => ?_⟩, hn⟩
  rw [get_ne (by omega)]; exact hl b hb1 hb2

/-- **`Fr` across a callee** from `sp = top - 544` writing of the caller's only frame words above `sp + 0xa0`
    below the saved words; every frame word outside its `out` read as before. -/
theorem Fr.call (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {X : MachineState} {out : Word → Prop}
    (h : Fr env ret top regs m M0 M) (hf : env.Frame (top + 18446744073709551072#64) out M X)
    (hout : ∀ a, out a → top.toNat - 384 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551072#64 ≤ a → ¬ out a → X.getMem a = M.getMem a)
    (hc : X.code = M.code) (hst : env.Static X) :
    Fr env ret top regs m M0 X ∧ ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := by
  unfold Fr at h ⊢
  obtain ⟨hM, h1, h2, hk0, hl⟩ := h
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  obtain ⟨hM', rd⟩ := hM.call_at (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp hf
    (fun a ha => ⟨(Nat.sub_le_sub_left (by decide) _).trans (hout a ha).1, (hout a ha).2⟩) hk hc hst
  have hkb : Kb (env.next M0).toNat M X := Kb.frame hf (by omega) hnx fun a ha => by
    have h3 := (Nat.sub_le_sub_left (show 384 ≤ 544 by decide) top.toNat).trans (hout a ha).1
    omega
  refine ⟨⟨hM', h1, by have := hf.1; omega, hk0.trans hkb (Nat.le_refl _) |>.mono (Nat.le_refl _),
    fun a ha1 ha2 => ?_⟩, rd⟩
  rw [rd a ha1 fun ho => by have := hout a ho; omega]; exact hl a ha1 ha2

end Rv64mc.Proof.Layout.BuildLayoutT
