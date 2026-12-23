module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's loads, rows 0 to 7

One walk from each cut `cL j`, `j` from 0 to 7, and its check `chk_cLj` (`LOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S

theorem chk_cL0 : ∀ lv, run code jt cuts (cL 0).i (cL 0).S = some lv → LOk 0 lv = true := by
  intro lv h
  rw [wL0] at h
  cases h
  decide +kernel
theorem chk_cL1 : ∀ lv, run code jt cuts (cL 1).i (cL 1).S = some lv → LOk 1 lv = true := by
  intro lv h
  rw [wL1] at h
  cases h
  decide +kernel
theorem chk_cL2 : ∀ lv, run code jt cuts (cL 2).i (cL 2).S = some lv → LOk 2 lv = true := by
  intro lv h
  rw [wL2] at h
  cases h
  decide +kernel
theorem chk_cL3 : ∀ lv, run code jt cuts (cL 3).i (cL 3).S = some lv → LOk 3 lv = true := by
  intro lv h
  rw [wL3] at h
  cases h
  decide +kernel
theorem chk_cL4 : ∀ lv, run code jt cuts (cL 4).i (cL 4).S = some lv → LOk 4 lv = true := by
  intro lv h
  rw [wL4] at h
  cases h
  decide +kernel
theorem chk_cL5 : ∀ lv, run code jt cuts (cL 5).i (cL 5).S = some lv → LOk 5 lv = true := by
  intro lv h
  rw [wL5] at h
  cases h
  decide +kernel
theorem chk_cL6 : ∀ lv, run code jt cuts (cL 6).i (cL 6).S = some lv → LOk 6 lv = true := by
  intro lv h
  rw [wL6] at h
  cases h
  decide +kernel
theorem chk_cL7 : ∀ lv, run code jt cuts (cL 7).i (cL 7).S = some lv → LOk 7 lv = true := by
  intro lv h
  rw [wL7] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
