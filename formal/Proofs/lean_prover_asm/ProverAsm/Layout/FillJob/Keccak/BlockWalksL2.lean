module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's loads, rows 16 to 23

One walk from each cut `cL j`, `j` from 16 to 23, and its check `chk_cLj` (`LOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wL16 := run code jt cuts (cL 16).i (cL 16).S
sym_walk wL17 := run code jt cuts (cL 17).i (cL 17).S
sym_walk wL18 := run code jt cuts (cL 18).i (cL 18).S
sym_walk wL19 := run code jt cuts (cL 19).i (cL 19).S
sym_walk wL20 := run code jt cuts (cL 20).i (cL 20).S
sym_walk wL21 := run code jt cuts (cL 21).i (cL 21).S
sym_walk wL22 := run code jt cuts (cL 22).i (cL 22).S
sym_walk wL23 := run code jt cuts (cL 23).i (cL 23).S

theorem chk_cL16 : ∀ lv, run code jt cuts (cL 16).i (cL 16).S = some lv → LOk 16 lv = true := by
  intro lv h
  rw [wL16] at h
  cases h
  decide +kernel
theorem chk_cL17 : ∀ lv, run code jt cuts (cL 17).i (cL 17).S = some lv → LOk 17 lv = true := by
  intro lv h
  rw [wL17] at h
  cases h
  decide +kernel
theorem chk_cL18 : ∀ lv, run code jt cuts (cL 18).i (cL 18).S = some lv → LOk 18 lv = true := by
  intro lv h
  rw [wL18] at h
  cases h
  decide +kernel
theorem chk_cL19 : ∀ lv, run code jt cuts (cL 19).i (cL 19).S = some lv → LOk 19 lv = true := by
  intro lv h
  rw [wL19] at h
  cases h
  decide +kernel
theorem chk_cL20 : ∀ lv, run code jt cuts (cL 20).i (cL 20).S = some lv → LOk 20 lv = true := by
  intro lv h
  rw [wL20] at h
  cases h
  decide +kernel
theorem chk_cL21 : ∀ lv, run code jt cuts (cL 21).i (cL 21).S = some lv → LOk 21 lv = true := by
  intro lv h
  rw [wL21] at h
  cases h
  decide +kernel
theorem chk_cL22 : ∀ lv, run code jt cuts (cL 22).i (cL 22).S = some lv → LOk 22 lv = true := by
  intro lv h
  rw [wL22] at h
  cases h
  decide +kernel
theorem chk_cL23 : ∀ lv, run code jt cuts (cL 23).i (cL 23).S = some lv → LOk 23 lv = true := by
  intro lv h
  rw [wL23] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
