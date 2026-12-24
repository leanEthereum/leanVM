module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's heads, rows 24 to 31

One walk from each cut `cG j`, `j` from 24 to 31, and its check `chk_cGj` (`GOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wG24 := run code jt cuts (cG 24).i (cG 24).S
sym_walk wG25 := run code jt cuts (cG 25).i (cG 25).S
sym_walk wG26 := run code jt cuts (cG 26).i (cG 26).S
sym_walk wG27 := run code jt cuts (cG 27).i (cG 27).S
sym_walk wG28 := run code jt cuts (cG 28).i (cG 28).S
sym_walk wG29 := run code jt cuts (cG 29).i (cG 29).S
sym_walk wG30 := run code jt cuts (cG 30).i (cG 30).S
sym_walk wG31 := run code jt cuts (cG 31).i (cG 31).S

theorem chk_cG24 : ∀ lv, run code jt cuts (cG 24).i (cG 24).S = some lv → GOk 24 lv = true := by
  intro lv h
  rw [wG24] at h
  cases h
  decide +kernel
theorem chk_cG25 : ∀ lv, run code jt cuts (cG 25).i (cG 25).S = some lv → GOk 25 lv = true := by
  intro lv h
  rw [wG25] at h
  cases h
  decide +kernel
theorem chk_cG26 : ∀ lv, run code jt cuts (cG 26).i (cG 26).S = some lv → GOk 26 lv = true := by
  intro lv h
  rw [wG26] at h
  cases h
  decide +kernel
theorem chk_cG27 : ∀ lv, run code jt cuts (cG 27).i (cG 27).S = some lv → GOk 27 lv = true := by
  intro lv h
  rw [wG27] at h
  cases h
  decide +kernel
theorem chk_cG28 : ∀ lv, run code jt cuts (cG 28).i (cG 28).S = some lv → GOk 28 lv = true := by
  intro lv h
  rw [wG28] at h
  cases h
  decide +kernel
theorem chk_cG29 : ∀ lv, run code jt cuts (cG 29).i (cG 29).S = some lv → GOk 29 lv = true := by
  intro lv h
  rw [wG29] at h
  cases h
  decide +kernel
theorem chk_cG30 : ∀ lv, run code jt cuts (cG 30).i (cG 30).S = some lv → GOk 30 lv = true := by
  intro lv h
  rw [wG30] at h
  cases h
  decide +kernel
theorem chk_cG31 : ∀ lv, run code jt cuts (cG 31).i (cG 31).S = some lv → GOk 31 lv = true := by
  intro lv h
  rw [wG31] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
