module

public import ProverX64V3Clmul.BitFold.TabVal
public meta import ProverX64V3Clmul.BitFold.TabVal
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `BitFold::new`, x86v3clmul: the subset-sum loop

- `zeroed_step`: after `memset`, the loop's first entry, `v = 1`: the weights of chunk `j` become
  region 5, table `j`'s place in the block region 6;
- `tab_step`: an entry `v` of the loop, to the next one, or, after entry 255, `memcpy` of the stack
  table into the block, at `copied` with tables `0` to `j`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wZeroed := run code (jumpTable code) cuts zeroed.i zeroed.S

sym_walk wTab := run code (jumpTable code) cuts tab.i tab.S

/-- Table `j`'s place in the block: `T + 6216 j`. -/
def tabAt : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 23) (.lit 6216))

/-- The loop's entry: `v = 1`, table `j`'s place. -/
def σT0 : List (Nat × Sym) := [(25, tabAt), (40, .lit 1)]

/-- The loop's step: `v + 1`. -/
def σTT : List (Nat × Sym) := [(40, .bin .add .W64 (.var 40) (.lit 1))]

/-- `memcpy`'s range: table `j` in the block. -/
def climC : List (Nat × Nat × Nat) := [(6, 0, 6216)]

/-- A write at most on the first 256 entries of the stack table is `slotSym`'s word there, and none
is on the last three. -/
def tabWriteOk (w : Write) : Bool :=
  decide (w.r ≠ 0 ∨ w.off + w.n ≤ 184 ∨ 6400 ≤ w.off) ||
    (decide (184 ≤ w.off ∧ w.off < 6328 ∧ w.n = 8 ∧ (w.off - 184) % 8 = 0) &&
      w.v == slotSym ((w.off - 184) / 24) ((w.off - 184) % 24 / 8))

/-- The words of the first 256 entries that the writes store, as a bit mask. -/
def tabMask : List Write → Nat
  | [] => 0
  | w :: ws =>
    if w.r = 0 ∧ 184 ≤ w.off ∧ w.off < 6328 ∧ w.n = 8 then
      1 <<< ((w.off - 184) / 8) ||| tabMask ws
    else tabMask ws

/-- The mask of all 768 words. -/
def tabFull : Nat := 2 ^ 768 - 1

/-- A leaf writes `slotSym` on the first 256 entries of the stack table and nothing on the last
three. One pass over the writes: a lookup of each byte would scan them 6216 times. -/
def slotsOk (S : SState) : Bool := S.mem.all tabWriteOk && tabMask S.mem == tabFull

end

theorem testBit_tabFull {a : Nat} (h : a < 768) : tabFull.testBit a = true := by
  rw [tabFull, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact h

theorem tabWriteOk_spec {w : Write} (h : tabWriteOk w = true) :
    (w.r ≠ 0 ∨ w.off + w.n ≤ 184 ∨ 6400 ≤ w.off) ∨
      ((184 ≤ w.off ∧ w.off < 6328 ∧ w.n = 8 ∧ (w.off - 184) % 8 = 0) ∧
        w.v = slotSym ((w.off - 184) / 24) ((w.off - 184) % 24 / 8)) := by
  simpa only [tabWriteOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h

theorem mem_of_tabMask {a : Nat} : ∀ ws : List Write, (tabMask ws).testBit a = true →
    ∃ w ∈ ws, w.r = 0 ∧ 184 ≤ w.off ∧ w.n = 8 ∧ (w.off - 184) / 8 = a
  | [], h => by
    rw [tabMask, Nat.zero_testBit] at h
    cases h
  | w :: ws, h => by
    have tail (h : (tabMask ws).testBit a = true) :
        ∃ w' ∈ w :: ws, w'.r = 0 ∧ 184 ≤ w'.off ∧ w'.n = 8 ∧ (w'.off - 184) / 8 = a := by
      obtain ⟨w', hw, h'⟩ := mem_of_tabMask ws h
      exact ⟨w', List.mem_cons_of_mem _ hw, h'⟩
    rw [tabMask] at h
    split at h
    · rename_i hc
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨w, List.mem_cons_self, hc.1, hc.2.1, hc.2.2.2, by omega⟩
      · exact tail h
    · exact tail h

theorem findWrite_slot {k q i : Nat} (hk : k < 256) (hq : q < 3) (hi : i < 8) :
    ∀ ws : List Write, (∀ w ∈ ws, tabWriteOk w = true) →
      (∃ w ∈ ws, w.r = 0 ∧ w.n = 8 ∧ w.off = 184 + 24 * k + 8 * q) →
      findWrite 0 (184 + 24 * k + 8 * q + i) ws = some (slotSym k q, i)
  | [], _, hex => by
    obtain ⟨_, hw, _⟩ := hex
    cases hw
  | w :: ws, hok, hex => by
    rw [findWrite]
    split
    · rename_i hc
      rcases tabWriteOk_spec (hok w List.mem_cons_self) with h | ⟨h, hv⟩
      · exfalso; omega
      · have ho : w.off = 184 + 24 * k + 8 * q := by omega
        rw [hv, show (w.off - 184) / 24 = k by omega, show (w.off - 184) % 24 / 8 = q by omega,
          show 184 + 24 * k + 8 * q + i - w.off = i by omega]
    · rename_i hc
      refine findWrite_slot hk hq hi ws (fun w' h ↦ hok w' (List.mem_cons_of_mem _ h)) ?_
      obtain ⟨w', hw, hr, hn, ho⟩ := hex
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (hc ⟨hr, by omega, by omega⟩).elim
      · exact ⟨w', hw, hr, hn, ho⟩

theorem findWrite_last {o : Nat} (ho : o < 72) : ∀ ws : List Write,
    (∀ w ∈ ws, tabWriteOk w = true) → findWrite 0 (6328 + o) ws = none
  | [], _ => by rw [findWrite]
  | w :: ws, hok => by
    rw [findWrite]
    split
    · rename_i hc
      rcases tabWriteOk_spec (hok w List.mem_cons_self) with h | ⟨h, -⟩ <;> exfalso <;> omega
    · exact findWrite_last ho ws fun w' h ↦ hok w' (List.mem_cons_of_mem _ h)

public theorem slots_of_ok {S : SState} (h : slotsOk S = true) : ∀ k < 256, ∀ q < 3, ∀ i < 8,
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem = some (slotSym k q, i) := by
  intro k hk q hq i hi
  rw [slotsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, hr, hlo, hn, ha⟩ := mem_of_tabMask (a := 3 * k + q) S.mem (by
    rw [h.2]; exact testBit_tabFull (by omega))
  refine findWrite_slot hk hq hi S.mem h.1 ⟨w, hw, hr, hn, ?_⟩
  rcases tabWriteOk_spec (h.1 w hw) with h' | ⟨h', -⟩ <;> omega

public theorem none_of_ok {S : SState} (h : slotsOk S = true) : ∀ o < 72,
    findWrite 0 (6328 + o) S.mem = none := by
  intro o ho
  rw [slotsOk, Bool.and_eq_true, List.all_eq_true] at h
  exact findWrite_last ho S.mem h.1

public theorem ok_zeroed :
    edgeOkF 18 σT0 zeroed tab 5 wZeroed.S0 [] = true ∧
    (zeroed.dirty ++ []).all (covered σT0 [] zeroed tab) = true ∧ wZeroed.S0.mem = [] := by
  heavy_decide

/-! The loop's two leaves: the stack table's words, then the edges, each its own kernel check. -/

theorem ok_tab_slots0 : slotsOk wTab.S0 = true := by heavy_decide

theorem ok_tab_slots1 : slotsOk wTab.S1 = true := by heavy_decide

theorem ok_tab_next : edgeOkF 18 σTT tab tab 7 wTab.S0 lim0 = true ∧
    (tab.dirty ++ lim0).all (covered σTT [] tab tab) = true ∧ writesWithin wTab.S0 lim0 = true := by
  heavy_decide

theorem ok_tab_copy : callOk2 [] [] [] tab copied 5 wTab.S1 lim0 climC [] = true ∧
    ([(0, 0, 6560)] ++ lim0).all (covered [] [] tab copied) = true ∧
    writesWithin wTab.S1 lim0 = true ∧
    wTab.S1.reg .rsp = some (.ptr 0 0) ∧ wTab.S1.reg .rdi = some tabAt ∧
    wTab.S1.reg .rsi = some (.ptr 0 184) ∧ wTab.S1.reg .rdx = some (.lit 6216) := by
  heavy_decide

public theorem ok_tab :
    edgeOkF 18 σTT tab tab 7 wTab.S0 lim0 = true ∧
    (tab.dirty ++ lim0).all (covered σTT [] tab tab) = true ∧ writesWithin wTab.S0 lim0 = true ∧
    slotsOk wTab.S0 = true ∧ slotsOk wTab.S1 = true ∧
    callOk2 [] [] [] tab copied 5 wTab.S1 lim0 climC [] = true ∧
    ([(0, 0, 6560)] ++ lim0).all (covered [] [] tab copied) = true ∧
    writesWithin wTab.S1 lim0 = true ∧
    wTab.S1.reg .rsp = some (.ptr 0 0) ∧ wTab.S1.reg .rdi = some tabAt ∧
    wTab.S1.reg .rsi = some (.ptr 0 184) ∧ wTab.S1.reg .rdx = some (.lit 6216) := by
  obtain ⟨e0, c0, w0⟩ := ok_tab_next
  exact ⟨e0, c0, w0, ok_tab_slots0, ok_tab_slots1, ok_tab_copy⟩

end ProverX64V3Clmul.BitFold
