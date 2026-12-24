module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's heads, rows 8 to 15

One walk from each cut `cG j`, `j` from 8 to 15, and its check `chk_cGj` (`GOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wG8 := run code jt cuts (cG 8).i (cG 8).S
sym_walk wG9 := run code jt cuts (cG 9).i (cG 9).S
sym_walk wG10 := run code jt cuts (cG 10).i (cG 10).S
sym_walk wG11 := run code jt cuts (cG 11).i (cG 11).S
sym_walk wG12 := run code jt cuts (cG 12).i (cG 12).S
sym_walk wG13 := run code jt cuts (cG 13).i (cG 13).S
sym_walk wG14 := run code jt cuts (cG 14).i (cG 14).S
sym_walk wG15 := run code jt cuts (cG 15).i (cG 15).S

theorem chk_cG8 : ∀ lv, run code jt cuts (cG 8).i (cG 8).S = some lv → GOk 8 lv = true := by
  intro lv h
  rw [wG8] at h
  cases h
  decide +kernel
theorem chk_cG9 : ∀ lv, run code jt cuts (cG 9).i (cG 9).S = some lv → GOk 9 lv = true := by
  intro lv h
  rw [wG9] at h
  cases h
  decide +kernel
theorem chk_cG10 : ∀ lv, run code jt cuts (cG 10).i (cG 10).S = some lv → GOk 10 lv = true := by
  intro lv h
  rw [wG10] at h
  cases h
  decide +kernel
theorem chk_cG11 : ∀ lv, run code jt cuts (cG 11).i (cG 11).S = some lv → GOk 11 lv = true := by
  intro lv h
  rw [wG11] at h
  cases h
  decide +kernel
theorem chk_cG12 : ∀ lv, run code jt cuts (cG 12).i (cG 12).S = some lv → GOk 12 lv = true := by
  intro lv h
  rw [wG12] at h
  cases h
  decide +kernel
theorem chk_cG13 : ∀ lv, run code jt cuts (cG 13).i (cG 13).S = some lv → GOk 13 lv = true := by
  intro lv h
  rw [wG13] at h
  cases h
  decide +kernel
theorem chk_cG14 : ∀ lv, run code jt cuts (cG 14).i (cG 14).S = some lv → GOk 14 lv = true := by
  intro lv h
  rw [wG14] at h
  cases h
  decide +kernel
theorem chk_cG15 : ∀ lv, run code jt cuts (cG 15).i (cG 15).S = some lv → GOk 15 lv = true := by
  intro lv h
  rw [wG15] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
