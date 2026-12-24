module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's heads, rows 16 to 23

One walk from each cut `cG j`, `j` from 16 to 23, and its check `chk_cGj` (`GOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wG16 := run code jt cuts (cG 16).i (cG 16).S
sym_walk wG17 := run code jt cuts (cG 17).i (cG 17).S
sym_walk wG18 := run code jt cuts (cG 18).i (cG 18).S
sym_walk wG19 := run code jt cuts (cG 19).i (cG 19).S
sym_walk wG20 := run code jt cuts (cG 20).i (cG 20).S
sym_walk wG21 := run code jt cuts (cG 21).i (cG 21).S
sym_walk wG22 := run code jt cuts (cG 22).i (cG 22).S
sym_walk wG23 := run code jt cuts (cG 23).i (cG 23).S

theorem chk_cG16 : ∀ lv, run code jt cuts (cG 16).i (cG 16).S = some lv → GOk 16 lv = true := by
  intro lv h
  rw [wG16] at h
  cases h
  decide +kernel
theorem chk_cG17 : ∀ lv, run code jt cuts (cG 17).i (cG 17).S = some lv → GOk 17 lv = true := by
  intro lv h
  rw [wG17] at h
  cases h
  decide +kernel
theorem chk_cG18 : ∀ lv, run code jt cuts (cG 18).i (cG 18).S = some lv → GOk 18 lv = true := by
  intro lv h
  rw [wG18] at h
  cases h
  decide +kernel
theorem chk_cG19 : ∀ lv, run code jt cuts (cG 19).i (cG 19).S = some lv → GOk 19 lv = true := by
  intro lv h
  rw [wG19] at h
  cases h
  decide +kernel
theorem chk_cG20 : ∀ lv, run code jt cuts (cG 20).i (cG 20).S = some lv → GOk 20 lv = true := by
  intro lv h
  rw [wG20] at h
  cases h
  decide +kernel
theorem chk_cG21 : ∀ lv, run code jt cuts (cG 21).i (cG 21).S = some lv → GOk 21 lv = true := by
  intro lv h
  rw [wG21] at h
  cases h
  decide +kernel
theorem chk_cG22 : ∀ lv, run code jt cuts (cG 22).i (cG 22).S = some lv → GOk 22 lv = true := by
  intro lv h
  rw [wG22] at h
  cases h
  decide +kernel
theorem chk_cG23 : ∀ lv, run code jt cuts (cG 23).i (cG 23).S = some lv → GOk 23 lv = true := by
  intro lv h
  rw [wG23] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
