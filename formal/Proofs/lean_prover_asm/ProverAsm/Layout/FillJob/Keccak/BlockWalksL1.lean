module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the gather's loads, rows 8 to 15

One walk from each cut `cL j`, `j` from 8 to 15, and its check `chk_cLj` (`LOk`, `Keccak.BlockWalks`). Each
check is in the module of its walk, so the kernel reads the walk's states from this module. The rows are in four
modules, so that each module's kernel check stays short.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wL8 := run code jt cuts (cL 8).i (cL 8).S
sym_walk wL9 := run code jt cuts (cL 9).i (cL 9).S
sym_walk wL10 := run code jt cuts (cL 10).i (cL 10).S
sym_walk wL11 := run code jt cuts (cL 11).i (cL 11).S
sym_walk wL12 := run code jt cuts (cL 12).i (cL 12).S
sym_walk wL13 := run code jt cuts (cL 13).i (cL 13).S
sym_walk wL14 := run code jt cuts (cL 14).i (cL 14).S
sym_walk wL15 := run code jt cuts (cL 15).i (cL 15).S

theorem chk_cL8 : ∀ lv, run code jt cuts (cL 8).i (cL 8).S = some lv → LOk 8 lv = true := by
  intro lv h
  rw [wL8] at h
  cases h
  decide +kernel
theorem chk_cL9 : ∀ lv, run code jt cuts (cL 9).i (cL 9).S = some lv → LOk 9 lv = true := by
  intro lv h
  rw [wL9] at h
  cases h
  decide +kernel
theorem chk_cL10 : ∀ lv, run code jt cuts (cL 10).i (cL 10).S = some lv → LOk 10 lv = true := by
  intro lv h
  rw [wL10] at h
  cases h
  decide +kernel
theorem chk_cL11 : ∀ lv, run code jt cuts (cL 11).i (cL 11).S = some lv → LOk 11 lv = true := by
  intro lv h
  rw [wL11] at h
  cases h
  decide +kernel
theorem chk_cL12 : ∀ lv, run code jt cuts (cL 12).i (cL 12).S = some lv → LOk 12 lv = true := by
  intro lv h
  rw [wL12] at h
  cases h
  decide +kernel
theorem chk_cL13 : ∀ lv, run code jt cuts (cL 13).i (cL 13).S = some lv → LOk 13 lv = true := by
  intro lv h
  rw [wL13] at h
  cases h
  decide +kernel
theorem chk_cL14 : ∀ lv, run code jt cuts (cL 14).i (cL 14).S = some lv → LOk 14 lv = true := by
  intro lv h
  rw [wL14] at h
  cases h
  decide +kernel
theorem chk_cL15 : ∀ lv, run code jt cuts (cL 15).i (cL 15).S = some lv → LOk 15 lv = true := by
  intro lv h
  rw [wL15] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
