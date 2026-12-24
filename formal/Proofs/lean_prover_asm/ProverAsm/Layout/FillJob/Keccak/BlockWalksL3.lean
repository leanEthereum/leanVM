module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's loads, rows 24 to 31

One walk from each cut `cL j`, `j` from 24 to 31, and its check `chk_cLj` (`LOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wL24 := run code jt cuts (cL 24).i (cL 24).S
sym_walk wL25 := run code jt cuts (cL 25).i (cL 25).S
sym_walk wL26 := run code jt cuts (cL 26).i (cL 26).S
sym_walk wL27 := run code jt cuts (cL 27).i (cL 27).S
sym_walk wL28 := run code jt cuts (cL 28).i (cL 28).S
sym_walk wL29 := run code jt cuts (cL 29).i (cL 29).S
sym_walk wL30 := run code jt cuts (cL 30).i (cL 30).S
sym_walk wL31 := run code jt cuts (cL 31).i (cL 31).S

theorem chk_cL24 : ∀ lv, run code jt cuts (cL 24).i (cL 24).S = some lv → LOk 24 lv = true := by
  intro lv h
  rw [wL24] at h
  cases h
  decide +kernel
theorem chk_cL25 : ∀ lv, run code jt cuts (cL 25).i (cL 25).S = some lv → LOk 25 lv = true := by
  intro lv h
  rw [wL25] at h
  cases h
  decide +kernel
theorem chk_cL26 : ∀ lv, run code jt cuts (cL 26).i (cL 26).S = some lv → LOk 26 lv = true := by
  intro lv h
  rw [wL26] at h
  cases h
  decide +kernel
theorem chk_cL27 : ∀ lv, run code jt cuts (cL 27).i (cL 27).S = some lv → LOk 27 lv = true := by
  intro lv h
  rw [wL27] at h
  cases h
  decide +kernel
theorem chk_cL28 : ∀ lv, run code jt cuts (cL 28).i (cL 28).S = some lv → LOk 28 lv = true := by
  intro lv h
  rw [wL28] at h
  cases h
  decide +kernel
theorem chk_cL29 : ∀ lv, run code jt cuts (cL 29).i (cL 29).S = some lv → LOk 29 lv = true := by
  intro lv h
  rw [wL29] at h
  cases h
  decide +kernel
theorem chk_cL30 : ∀ lv, run code jt cuts (cL 30).i (cL 30).S = some lv → LOk 30 lv = true := by
  intro lv h
  rw [wL30] at h
  cases h
  decide +kernel
theorem chk_cL31 : ∀ lv, run code jt cuts (cL 31).i (cL 31).S = some lv → LOk 31 lv = true := by
  intro lv h
  rw [wL31] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
