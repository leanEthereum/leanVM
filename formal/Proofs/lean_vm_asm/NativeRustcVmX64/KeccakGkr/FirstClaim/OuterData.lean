module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Pro
public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterExec
public import NativeRustcVmX64.Rodata

/-! Read-only windows and weight slices in `first_claim`'s outer loop. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm (Region WordsAt EWsAt)
open NativeRustcVm.Transcript (off off_add off_off toNat_off bytesAt_congr Mapped.keeps)
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

@[expose] public section

abbrev winBase (w : Window) : Nat := 64 * w.slot + w.fromBit

def win1 (j : Nat) : Window := (outputWordWindows j).headD default

def win2 (j : Nat) : Window := (outputWordWindows j)[1]?.getD default

/-- Output word `j` has two windows (words `29` to `34`, the value windows that cross a lane). -/
def twoWin (j : Nat) : Bool := (outputWordWindows j).length == 2

def addWin (row : Array EW) (scale : EW) (w : Window) : Array EW :=
  windowPrefix row (winBase w) w.toBit w.len scale

abbrev tableA [Labels] (j : Nat) : BitVec 64 := off outputWindowsRegion.addr (64 * j)
abbrev wordA (m0 : MachineData) (j : Nat) : BitVec 64 := off (reg m0 .r8) (24 * j)

abbrev windowEnv (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) : Env :=
  { frameEnv m0 d 1328 ((argA m0, 16) :: rest) with roRegions := List.range' 1 (rest.length + 1) }

end

public section

theorem windows_shape : ∀ j < 64,
    outputWordWindows j = if twoWin j then [win1 j, win2 j] else [win1 j] := by
  decide +kernel

theorem windows_fit : ∀ j < 64,
    winBase (win1 j) + (win1 j).len ≤ 1600 ∧ (win1 j).toBit + (win1 j).len ≤ 64 ∧ 0 < (win1 j).len ∧
    winBase (win2 j) + (win2 j).len ≤ 1600 ∧ (win2 j).toBit + (win2 j).len ≤ 64 ∧
    (win2 j).fromBit = 0 ∧ (twoWin j = true → 0 < (win2 j).len) := by
  decide +kernel

/-- Every first window starts at bit `0` of its word: the compiler loads no `toBit`. -/
theorem win1_toBit : ∀ j < 64, (win1 j).toBit = 0 := by decide +kernel

/-- The compiler's one-window test, a mask's bit `j` (`oneWindowS`). -/
theorem one_window : ∀ j < 64,
    CmpOp.apply .bit .W64 18350667281681350655#64 (BitVec.ofNat 64 j) = !twoWin j := by
  decide +kernel

theorem weightPrefix_size (words : Array EW) (j : Nat) : (weightPrefix words j).size = 1600 := by
  rw [weightPrefix, wordsPrefix_size, Array.size_replicate]
  rfl

theorem weightPrefix_succ (words : Array EW) {j : Nat} (hj : j < 64) :
    weightPrefix words (j + 1) =
      let p := addWin (weightPrefix words j) (words.getD j 0) (win1 j)
      if twoWin j then addWin p (words.getD j 0) (win2 j) else p := by
  unfold weightPrefix
  rw [wordsPrefix_succ, windows_shape j hj]
  split <;> rfl

private theorem table_get : ∀ j < 64, ∀ i < 8,
    NativeRustcVm.Data.keccakOutputWindows[8 * j + i]?.getD 0 =
      (NativeRustcVm.Data.windowWords (win1 j) ++ NativeRustcVm.Data.windowWords (win2 j))[i]?.getD 0 := by
  decide +kernel

private theorem table_len : NativeRustcVm.Data.keccakOutputWindows.length = 512 := by decide +kernel

variable [Labels] {inst segment words : Array EW} {m0 d : MachineData}

private theorem table_at {m : MachineData} (h : OutputWindowsAt m) {j : Nat} (hj : j < 64) :
    WordsAt m.dmem (tableA j) (NativeRustcVm.Data.windowWords (win1 j) ++
      NativeRustcVm.Data.windowWords (win2 j)) := by
  apply NativeRustcVm.wordsAt_iff.mpr
  intro i hi
  have hi8 : i < 8 := by simpa [NativeRustcVm.Data.windowWords] using hi
  have hidx : 8 * j + i < NativeRustcVm.Data.keccakOutputWindows.length := by rw [table_len]; omega
  have hw := (show WordsAt m.dmem outputWindowsRegion.addr NativeRustcVm.Data.keccakOutputWindows from h).getElem hidx
  have he := table_get j hj i hi8
  simp only [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [he, show 8 * (8 * j + i) = 64 * j + 8 * i by omega] at hw
  simpa only [tableA, off_add] using hw

private theorem tbl_mem : outputWindowsRegion ∈ rsOf m0 inst.size := by simp [rsOf]

private theorem wt_mem : ewsRegion (reg m0 .r8) keccakOutputWords ∈ rsOf m0 inst.size := by simp [rsOf]

private theorem read_apart (h : PreOk inst segment words m0) {r : Region}
    (hr : r ∈ rsOf m0 inst.size) : NativeRustcVm.Apart (fbA m0) 1336 r.addr r.size := by
  have hS := (nums h).r1
  have ha := Areas.stack_read h.areas hr
  unfold NativeRustcVm.Apart at *
  rw [sb_toNat h, stack_eq] at ha
  rw [fbA_toNat h]
  rcases ha with ha | ha <;> omega

private theorem keep_read (h : PreOk inst segment words m0) (hb : Body m0 d) {r : Region}
    (hr : r ∈ rsOf m0 inst.size) {bs : List UInt8} (hlen : bs.length = r.size)
    (hbs : NativeRustcVm.BytesAt m0.dmem r.addr bs) : NativeRustcVm.BytesAt d.dmem r.addr bs := by
  have hwrap := (Areas.ok h.areas (List.mem_append_right _ hr)).2
  have o := Areas.apart_read h.areas (w := ⟨outA m0, 8 + NativeRustcVm.KeccakGkr.claimBytes⟩)
    List.mem_cons_self hr
  have w := Areas.apart_read h.areas (w := ⟨wA m0, NativeRustcVm.KeccakGkr.weightsBytes⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self) hr
  have s := Areas.stack_read h.areas hr
  change (outA m0).toNat + 1152 ≤ r.addr.toNat ∨ r.addr.toNat + r.size ≤ (outA m0).toNat at o
  change (wA m0).toNat + 38400 ≤ r.addr.toNat ∨ r.addr.toNat + r.size ≤ (wA m0).toNat at w
  unfold NativeRustcVm.Apart at s
  rw [sb_toNat h, stack_eq] at s
  exact keep_in h hb.same (by rw [hlen]; exact hwrap) (by rw [hlen]; omega) (by rw [hlen]; omega)
    (by rw [hlen]; rcases s with s | s <;> omega) hbs

/-- The selected window table entry remains available throughout the machine loop. -/
theorem windows_kept (h : PreOk inst segment words m0) (hb : Body m0 d) {j : Nat} (hj : j < 64) :
    WordsAt d.dmem (tableA j) (NativeRustcVm.Data.windowWords (win1 j) ++
      NativeRustcVm.Data.windowWords (win2 j)) :=
  table_at (m := d) (keep_read h hb tbl_mem
    (by change (NativeRustcVm.Data.Item.bytes .keccakOutputWindows).length = 4096; decide +kernel)
    h.windows) hj

/-- The scale of output word `j` remains available throughout the machine loop. -/
theorem word_kept (h : PreOk inst segment words m0) (hb : Body m0 d) {j : Nat} (hj : j < 64) :
    NativeRustcVm.EWAt d.dmem (wordA m0 j) (words.getD j 0) := by
  have hw : EWsAt d.dmem (reg m0 .r8) words.toList :=
    keep_read h hb wt_mem (by rw [ews_len, Array.length_toList, h.opSz]; rfl) h.opAt
  exact ewsAt_getD hw (by rw [h.opSz]; exact hj)

private theorem frame_ro (h : PreOk inst segment words m0) (hb : Body m0 d)
    {rest : List (BitVec 64 × Nat)}
    (hr : ∀ p ∈ rest, NativeRustcVm.Mapped m0.dmem p.1 p.2 ∧ NativeRustcVm.NoWrap p.1 p.2 ∧
      NativeRustcVm.Apart (fbA m0) 1336 p.1 p.2) : (windowEnv m0 d rest).WFRo := by
  have hn := nums h
  have e := argA_toNat h
  have f := fbA_toNat h
  have := hn.r1
  have := hn.r2
  have harg : NativeRustcVm.NoWrap (argA m0) 16 := by
    show (argA m0).toNat + 16 ≤ _; omega
  have hA : NativeRustcVm.Apart (fbA m0) 1336 (argA m0) 16 := Or.inl (by omega)
  have he : ∀ p ∈ ((argA m0, 16) :: rest), NativeRustcVm.Mapped m0.dmem p.1 p.2 ∧
      NativeRustcVm.NoWrap p.1 p.2 ∧ NativeRustcVm.Apart (fbA m0) 1336 p.1 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h.args.1, harg, hA⟩
    · exact hr p hp
  constructor
  · intro r b n hr
    cases r with
    | zero => cases hr; exact frame_noWrap h.st (by rw [stack_eq]; decide)
    | succ r => exact (he _ (List.mem_of_getElem? hr)).2.1
  · intro r b n hr
    apply Mapped.keeps _ hb.frame.kept
    cases r with
    | zero => cases hr; exact frame_mapped h.st (by rw [stack_eq]; decide)
    | succ r => exact (he _ (List.mem_of_getElem? hr)).1
  · intro r r' b b' n n' hro hne hr hr'
    cases r with
    | zero =>
      cases hr
      cases r' with
      | zero => exact (hne rfl).elim
      | succ r' => exact (he _ (List.mem_of_getElem? hr')).2.2
    | succ r =>
      have hrb := (List.getElem?_eq_some_iff.mp hr).1
      change r + 1 < rest.length + 2 at hrb
      exact (hro (List.mem_range'_1.mpr (by omega))).elim

private theorem sub_read (h : PreOk inst segment words m0) {r : Region}
    (hr : r ∈ rsOf m0 inst.size) {o n : Nat} (hn0 : 0 < n) (hon : o + n ≤ r.size) :
    NativeRustcVm.Mapped m0.dmem (off r.addr o) n ∧ NativeRustcVm.NoWrap (off r.addr o) n ∧
      NativeRustcVm.Apart (fbA m0) 1336 (off r.addr o) n := by
  have hok := Areas.ok h.areas (List.mem_append_right _ hr)
  have hn := hok.2
  have e := toNat_off (b := r.addr) (j := o) (by unfold NativeRustcVm.NoWrap at hn; omega)
  exact ⟨mapped_off hok.1 hon, hok.2.sub hon, (read_apart h hr).mono_right
    (by rw [e]; omega) (by rw [e]; omega)⟩

theorem wf_table (h : PreOk inst segment words m0) (hb : Body m0 d) {j : Nat} (hj : j < 64) :
    (windowEnv m0 d [(tableA j, 64)]).WFRo := by
  apply frame_ro h hb
  intro p hp
  rw [List.mem_singleton] at hp
  subst p
  exact sub_read h tbl_mem (by decide : 0 < 64) (by show 64 * j + 64 ≤ 4096; omega)

theorem wf_setup (h : PreOk inst segment words m0) (hb : Body m0 d) {j : Nat} (hj : j < 64) :
    (windowEnv m0 d [(tableA j, 64), (wordA m0 j, 24)]).WFRo := by
  apply frame_ro h hb
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact sub_read h tbl_mem (by decide : 0 < 64) (by show 64 * j + 64 ≤ 4096; omega)
  · exact sub_read h wt_mem (by decide : 0 < 24) (by show 24 * j + 24 ≤ 1536; omega)

/-- A frame-only writing block, with any read-only regions, preserves bytes outside its writes. -/
theorem window_writes {d' : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState} {lo hi : Nat}
    (hwf : (windowEnv m0 d rest).WFRo) (hm : Match (windowEnv m0 d rest) S d')
    (hw : within S lo hi = true) (hle : hi ≤ 1336) :
    NativeRustcVm.SameOutside d.dmem d'.dmem
      (NativeRustcVm.Transcript.Touch (fbA m0) 1336 (fun j ↦ lo ≤ j ∧ j < hi)) := by
  intro q hq
  apply hm.get?_mem0_ro hwf
  rintro ⟨w, hw', b, n, hb, h1, h2⟩
  obtain ⟨hr, hlo, hhi⟩ := within_spec hw w hw'
  rw [hr] at hb
  change some (fbA m0, 1336) = some (b, n) at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have eq : q = off (fbA m0) (q.toNat - (fbA m0).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := q.isLt; omega)]
    omega
  exact hq ⟨_, by omega, ⟨by omega, by omega⟩, eq⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
