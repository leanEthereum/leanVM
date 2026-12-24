module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's heads, rows 0 to 7

One walk from each cut `cG j`, `j` from 0 to 7, and its check `chk_cGj` (`GOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wG0 := run code jt cuts (cG 0).i (cG 0).S
sym_walk wG1 := run code jt cuts (cG 1).i (cG 1).S
sym_walk wG2 := run code jt cuts (cG 2).i (cG 2).S
sym_walk wG3 := run code jt cuts (cG 3).i (cG 3).S
sym_walk wG4 := run code jt cuts (cG 4).i (cG 4).S
sym_walk wG5 := run code jt cuts (cG 5).i (cG 5).S
sym_walk wG6 := run code jt cuts (cG 6).i (cG 6).S
sym_walk wG7 := run code jt cuts (cG 7).i (cG 7).S

theorem chk_cG0 : ∀ lv, run code jt cuts (cG 0).i (cG 0).S = some lv → GOk 0 lv = true := by
  intro lv h
  rw [wG0] at h
  cases h
  decide +kernel
theorem chk_cG1 : ∀ lv, run code jt cuts (cG 1).i (cG 1).S = some lv → GOk 1 lv = true := by
  intro lv h
  rw [wG1] at h
  cases h
  decide +kernel
theorem chk_cG2 : ∀ lv, run code jt cuts (cG 2).i (cG 2).S = some lv → GOk 2 lv = true := by
  intro lv h
  rw [wG2] at h
  cases h
  decide +kernel
theorem chk_cG3 : ∀ lv, run code jt cuts (cG 3).i (cG 3).S = some lv → GOk 3 lv = true := by
  intro lv h
  rw [wG3] at h
  cases h
  decide +kernel
theorem chk_cG4 : ∀ lv, run code jt cuts (cG 4).i (cG 4).S = some lv → GOk 4 lv = true := by
  intro lv h
  rw [wG4] at h
  cases h
  decide +kernel
theorem chk_cG5 : ∀ lv, run code jt cuts (cG 5).i (cG 5).S = some lv → GOk 5 lv = true := by
  intro lv h
  rw [wG5] at h
  cases h
  decide +kernel
theorem chk_cG6 : ∀ lv, run code jt cuts (cG 6).i (cG 6).S = some lv → GOk 6 lv = true := by
  intro lv h
  rw [wG6] at h
  cases h
  decide +kernel
theorem chk_cG7 : ∀ lv, run code jt cuts (cG 7).i (cG 7).S = some lv → GOk 7 lv = true := by
  intro lv h
  rw [wG7] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
