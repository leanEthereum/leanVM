module

public import ProverAsm.Contract.Bus.Balance
import ProverAsm.Model.Layout.LayoutOf

/-!
# `leaf::prove_balance`: the sides' sizes fit `stack_offsets`

On a layout within the protocol's bounds (`LayoutBounded`) each side's blocks have log-sizes at most `30` and
their sizes sum below `2^64` (`kappas_bounded`), as `leaf::layout`'s contract asks.

`LayoutBounded`'s owners' and coordinates' clause holds of every layout the verifier builds (`buildLayout_shape`):
a bus block's owner and tuple come from the fixed table schema, not from the row counts (`busBlocks_shape`), and each
table's opcode is a table and each flush tuple at most `2^busBits` long (`tables_shape`, checked by the kernel).
-/

namespace ProverAsm.Bus.X64.Balance

open LeanVM.Parameters ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open LeanVM.Protocol.Verifier (busBits)

@[expose] public section

/-- Blocks of log-size at most `30` sum to at most `2^30` each. -/
theorem sum_pow_le (bs : List Block) (h : ∀ b ∈ bs, b.kappa ≤ 30) :
    (bs.map fun b ↦ 2 ^ b.kappa).sum ≤ bs.length * 2 ^ 30 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : 2 ^ b.kappa ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (h b List.mem_cons_self)
    have h2 := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Blocks of log-size at most `30`, at most `67` of them, fit `stack_offsets`. -/
theorem fits_of (bs : List Block) (h : ∀ b ∈ bs, b.kappa ≤ 30) (hn : bs.length ≤ 67) :
    (∀ b ∈ bs, b.kappa < 64) ∧ (bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 := by
  refine ⟨fun b hb ↦ by have := h b hb; omega, ?_⟩
  have := sum_pow_le bs h
  have : bs.length * 2 ^ 30 ≤ 67 * 2 ^ 30 := Nat.mul_le_mul_right _ hn
  omega

/-- A side's table blocks: log-size their log-height. -/
theorem table_kappa {bbs : List LeanVM.Protocol.Verifier.BusBlock} (h : ∀ b ∈ bbs, b.logRows ≤ 30) :
    ∀ b ∈ bbs.map tableBlock, b.kappa ≤ 30 := by
  intro b hb
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  exact h b' hb'

/-- **Each side of a bounded layout fits `stack_offsets`.** -/
theorem kappas_bounded {L : LeanVM.Protocol.Verifier.Layout} (h : LayoutBounded L) :
    ∀ bs ∈ [(sidesOf L).1, (sidesOf L).2.1, (sidesOf L).2.2],
      (∀ b ∈ bs, b.kappa < 64) ∧ (bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 := by
  obtain ⟨hm, hb, hr, h1, h2, h3, -⟩ := h
  have hm' : L.logMemory ≤ 30 := hm
  have hb' : L.logBytecode ≤ 30 := hb
  have hr' : ∀ b ∈ L.push ++ L.pull ++ L.count, b.logRows ≤ 30 := hr
  have h1' : L.push.length ≤ 64 := h1
  have h2' : L.pull.length ≤ 64 := h2
  have h3' : L.count.length ≤ 64 := h3
  have hfw : ∀ (fw : List Block), (∀ b ∈ fw, b.kappa ≤ 30) → fw.length = 3 →
      ∀ bbs : List LeanVM.Protocol.Verifier.BusBlock, (∀ b ∈ bbs, b.logRows ≤ 30) → bbs.length ≤ 64 →
      (∀ b ∈ fw ++ bbs.map tableBlock, b.kappa < 64) ∧
        ((fw ++ bbs.map tableBlock).map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 :=
    fun fw hk hl bbs hbb hn ↦ fits_of _ (fun b hb ↦ (List.mem_append.mp hb).elim (hk b) (table_kappa hbb b))
      (by rw [List.length_append, List.length_map, hl]; omega)
  intro bs hbs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl | rfl
  · refine hfw _ ?_ rfl _ (fun b hb' ↦ hr' b (by simp [hb'])) h1'
    simp only [frameworkPush, bytecodeBlock, Block.full, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only <;> omega
  · refine hfw _ ?_ rfl _ (fun b hb' ↦ hr' b (by simp [hb'])) h2'
    simp only [frameworkPull, bytecodeBlock, Block.full, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only <;> omega
  · exact fits_of _ (table_kappa fun b hb' ↦ hr' b (by simp [hb']))
      (by show (L.count.map tableBlock).length ≤ 67; rw [List.length_map]; omega)


/-- **The table schema**: each table's opcode is a table, each flush tuple at most `2^busBits` long. -/
theorem tables_shape : ∀ t ∈ LeanVM.Protocol.Verifier.tables, t.opcode < tableSpans.length ∧
    ∀ c ∈ t.flushes.push ++ t.flushes.pull, c.length ≤ 2 ^ busBits := by
  decide +kernel

/-- **A bus block's owner and tuple** come from the schema, for any heights and row counts. -/
theorem busBlocks_shape (heights rows : List Nat) :
    ∀ b ∈ (LeanVM.Protocol.Verifier.busBlocks heights rows).1 ++
      (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1 ++ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2,
      b.owner < tableSpans.length ∧ b.coordinates.length ≤ 2 ^ busBits := by
  intro b hb
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, _, rfl⟩
  · have hs := tables_shape t (List.of_mem_zip ht).1
    exact ⟨hs.1, hs.2 c (List.mem_append_left _ hc)⟩
  · have hs := tables_shape t (List.of_mem_zip ht).1
    exact ⟨hs.1, hs.2 c (List.mem_append_right _ hc)⟩
  · exact ⟨(tables_shape t (List.of_mem_zip ht).1).1, by simp [busBits]⟩

/-- **`LayoutBounded`'s owners' and coordinates' clause holds of every layout the verifier builds.** -/
theorem buildLayout_shape {bytecode : List K} {logMemory : Nat} {tableRows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout}
    (h : LeanVM.Protocol.Verifier.buildLayout bytecode logMemory tableRows = some L) :
    (∀ b ∈ L.push ++ L.pull ++ L.count, b.owner < tableSpans.length) ∧
      ∀ b ∈ L.push ++ L.pull ++ L.count, b.coordinates.length ≤ 2 ^ busBits := by
  obtain ⟨-, -, -, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  have hs := busBlocks_shape L.tableLogHeights tableRows
  rw [hB] at hs
  exact ⟨fun b hb => (hs b hb).1, fun b hb => (hs b hb).2⟩

end

end ProverAsm.Bus.X64.Balance
