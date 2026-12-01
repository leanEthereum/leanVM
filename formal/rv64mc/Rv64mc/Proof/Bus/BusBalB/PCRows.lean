/-
  Rv64mc.Proof.Bus.BusBalB.PCRows

  The Model facts behind `PCInv.SideX` and `PCInv.RowsOk`, which `LInvB0` does not carry, shown true of
  `build_layout`'s value: every `pull` and `count` block's `log_rows` is a `push` block's (`busBlocksRust_rows`), so
  at most the `push` depth (`buildLayoutRust_rowsOk`); a `count` block has one coordinate (`count_coords`), what the
  count side's single weight covers.

  ## Main results

  * `count_coords`, `busBlocksRust_rows`, `buildLayoutRust_rowsOk`
-/

import Rv64mc.Proof.Bus.BusBalB.PCInv

namespace Rv64mc.Proof.Bus.BusBalB.PC

open Rv64mc.Model LeanVM.Protocol.Verifier
open Rv64mc.Proof.Layout.LayoutOkB (blockShapesRust LayoutOkI)

/-- **A `count` block has at most one coordinate.** -/
theorem count_coords : ∀ s ∈ blockShapesRust.2.2, s.1.length ≤ 1 := by decide +kernel

theorem tablesRust_push_ne : ∀ t ∈ tablesRust, t.flushes.push ≠ [] := by decide +kernel

/-- **Every `pull` and `count` block's `log_rows` is a `push` block's**, in `busBlocksRust` over `tablesRust`. -/
theorem busBlocksRust_rows (hs : List ℕ) (rows : List (BitVec 64)) :
    ∀ b ∈ (busBlocksRust tablesRust hs rows).2.1 ++ (busBlocksRust tablesRust hs rows).2.2,
      ∃ b' ∈ (busBlocksRust tablesRust hs rows).1, b'.logRows = b.logRows := by
  unfold busBlocksRust
  refine Layout.FormIdxGlue.foldl_inv (fun acc : List BusBlock × List BusBlock × List BusBlock =>
      ∀ b ∈ acc.2.1 ++ acc.2.2, ∃ b' ∈ acc.1, b'.logRows = b.logRows) _ _ ?_ ([], [], []) (by simp)
  rintro acc ⟨⟨t, h⟩, r⟩ hx hP b hb
  have ht : t ∈ tablesRust := (List.of_mem_zip (List.of_mem_zip hx).1).1
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (tablesRust_push_ne t ht)
  have hnew : ∃ b' ∈ acc.1 ++ t.flushes.push.map (fun coordinates =>
      ({ logRows := h, rows := r.toNat, coordinates, owner := t.opcode } : BusBlock)), b'.logRows = h :=
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem hc), rfl⟩
  simp only [List.mem_append, List.mem_map] at hb
  rcases hb with (hb | ⟨cs, -, rfl⟩) | hb | ⟨l, -, rfl⟩
  · obtain ⟨b', hb', e⟩ := hP b (List.mem_append_left _ hb)
    exact ⟨b', List.mem_append_left _ hb', e⟩
  · exact hnew
  · obtain ⟨b', hb', e⟩ := hP b (List.mem_append_right _ hb)
    exact ⟨b', List.mem_append_left _ hb', e⟩
  · exact hnew

/-- **`build_layout`'s value is `RowsOk`**: every `pull` and `count` block's `log_rows` at most the `push` depth. -/
theorem buildLayoutRust_rowsOk {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : RowsOk l := by
  have hok := Layout.LayoutOkB.buildLayoutRust_okI h hrows
  have hpush := (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hok.ok.bounds).push.blocks
  have key : ∀ b ∈ l.pull ++ l.count, ∃ b' ∈ l.push, b'.logRows = b.logRows := by
    unfold buildLayoutRust at h
    cases hs : log2StrictRust (BitVec.ofNat 64 len) with
    | none => rw [hs] at h; cases h
    | some logLength =>
      rw [hs] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨ps, -, rfl⟩ := h
      exact busBlocksRust_rows _ _
  intro b hb
  obtain ⟨b', hb', e⟩ := key b hb
  rw [← e]
  exact hpush b' hb'

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.buildLayoutRust_rowsOk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.buildLayoutRust_rowsOk
