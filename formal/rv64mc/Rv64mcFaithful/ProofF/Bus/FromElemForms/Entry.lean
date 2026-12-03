/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Entry

  **`from_elem::<Vec<Form>>`'s entry** (wave B2), labels 0 to 67, 166, 242 or 247: thirteen saves; for `n = 0` to the
  drop (`C166`); else the inlined `allocate_first_fit` of `24 n` bytes into `sp + 0x70` (`AffSpecT.site`, `halt` on
  `Err`, ruled out where there is `Room`), `used` raised; for `n = 1` to the last row (`C247`); else the element's
  length `k`: for `k = 0` to the empty rows' loop (`C242 0`), else to the outer loop's head (`C67 0`).

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option maxHeartbeats 550000 in -- one executor run over the entry, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 0 to 67, 166, 242 or 247.** -/
theorem entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hτ : g.list.hi ≤ τ) (hx1 : regs .x1 = ret) (hst : env.Static m)
    (h166 : ∀ R M, C166 top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (h67 : ∀ B R M, C67 env live τ top ret regs m fs.length B [] 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩)
    (h242 : ∀ B R M, fs.length = 0 → C242 env live τ top ret regs m B 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩)
    (h247 : ∀ B R M, C247 env live τ top ret regs m fs.length B [] R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hx2 := F.x2
  have hlim := F.lim
  have hw := F.win
  obtain ⟨-, -, h10a, h10b, h10c, h11a, h11b, h11c, -, hfa, -, hn24, hk24⟩ := F.pre
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize] at hn24 hk24
  rw [hx2] at h10a h11a
  have hsl := hw.stackLimit_ge
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hD.1
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := live) hτ eA
  have hA' := AllocAtS.intro hA
  have hH := F.hH
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hM0 := Mm.mem0 (ret := ret) hA hτ hx2 (by omega) hst hw
  have h24n := mul24 (w := regs .x12) (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have e240 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := toNat_neg (k := 240) rfl (by omega)
  have nw := fun a => nwA (lv := live) hw hlim a
  obtain ⟨c0, p0, buf, ebs, hc0, hp0, hl0, hle, hclt, hpw, hbuf, hebs, hel, hbs⟩ := id hfa
  have hk64 : fs.length < 2 ^ 64 := by omega
  have hR := And.intro hx1 hx2
  rv_introT hR
  rv_symTH hp stop [134, 332, 484, 494] with [hL] using [ha, hH]
  -- `n = 0`: to the drop
  · exact h166 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩, by rw [hc]; rfl, rfl⟩
  -- `allocate_first_fit`'s size
  · rw [h24n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * (regs .x12).toNat) (by omega)]
    show _ + 8 ≤ _; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    have hn0 : (regs .x12).toNat ≠ 0 := fun h0 => hc_1 (BitVec.eq_of_toNat_eq h0)
    refine F.hstop fr st r' m' ⟨h2, BusLayout.stop_le (galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) e496
        ‹MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›)) ?_⟩ hacc
    rw [h24n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * (regs .x12).toNat) (by omega)]
    unfold fromElemFormsP
    simp only [hn0, ite_false, GenF.Layouts.Vec.byteSize]
    omega
  -- `Ok`: the block
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := fun h0 => hc_1 (BitVec.eq_of_toNat_eq h0)
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64) e496 hc_2
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    rw [h24n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * (regs .x12).toNat) (by omega)] at hN
    have hM1 := (hM0.stk (a := top + 18446744073709551400#64) (v := regs .x11) hx2 (by omega)
      (by rw [toNat_neg (k := 216) rfl (by omega)]; omega) (by rw [toNat_neg (k := 216) rfl (by omega)]; omega)).stk
      (a := top + 18446744073709551384#64) (v := regs .x10) hx2 (by omega)
      (by rw [toNat_neg (k := 232) rfl (by omega)]; omega) (by rw [toNat_neg (k := 232) rfl (by omega)]; omega)
    have hMa := Mm.alloc hM1 hx2 (by omega) (fun b hb => hb) hret1_14 hret1_15 hret1_17 eA hN
    have hMb := hMa.stk (a := top + 18446744073709551392#64) (v := m1.getMem (top + 18446744073709551488#64)) hx2
      (by omega) (by rw [toNat_neg (k := 224) rfl (by omega)]; omega)
      (by rw [toNat_neg (k := 224) rfl (by omega)]; omega)
    have hnA : ∀ c : Word, 2 ^ 64 - 240 ≤ c.toNat → top + c ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo := fun c hc =>
      Tactic.ne_of_toNat (by rw [eA, toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega)
    have e400 : m1.getMem (top + 18446744073709551400#64) = regs .x11 := by
      rw [hret1_14 _ (nw _ (by rw [toNat_neg (k := 216) rfl (by omega)]; omega)
        (by rw [toNat_neg (k := 216) rfl (by omega)]; omega))]
      rv_mem
      rfl
    have e384 : m1.getMem (top + 18446744073709551384#64) = regs .x10 := by
      rw [hret1_14 _ (nw _ (by rw [toNat_neg (k := 232) rfl (by omega)]; omega)
        (by rw [toNat_neg (k := 232) rfl (by omega)]; omega))]
      rv_mem
      rfl
    have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hl0' : m.getMem (regs .x11 + 16#64) = BitVec.ofNat 64 fs.length := hl0
    have hup := fun (y : Word) (h : top.toNat ≤ y.toNat) => hMb.up hx2 (by omega) h
  -- `n = 1`: the element is the only row
  · have hn1 : (regs .x12).toNat = 1 := by rw [hc]; rfl
    refine h247 (m1.getMem (top + 18446744073709551488#64)) _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x9 .., ?_⟩,
      hn0, ?_, ⟨?_, ?_, ?_⟩, ?_, fun j hj => absurd hj (by omega)⟩
    · rw [Tactic.rf_get_x13, hn1]; simp
    · split <;> simp [hn1]
    · rv_mem; exact e384
    · rv_mem; rfl
    · rv_mem; exact e400
    · have hP : fromElemFormsP (regs .x12).toNat fs.length = alignSize (24 * (regs .x12).toNat) := by
        simp [fromElemFormsP, hn1]
      rw [hP, hq]
      simpa [rowsB] using hMb
  -- the element's header, in its window
  · rw [e400, inWindow_iff, e16]; omega
  · rw [e400, e16]; omega
  -- `k = 0`: the empty rows
  · rw [e400, hup _ (by omega), hl0'] at hc
    have hk : fs.length = 0 := by
      have := congrArg BitVec.toNat hc; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this
    have hn2 : 1 < (regs .x12).toNat := by
      have : (regs .x12).toNat ≠ 1 := fun h1 => ‹¬regs .x12 = 1#64› (BitVec.eq_of_toNat_eq h1)
      omega
    refine h242 (m1.getMem (top + 18446744073709551488#64)) _ _ hk ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x9 .., ?_,
      ?_, Tactic.rf_get_x11 ..⟩, hn2, ⟨?_, ?_, ?_⟩, ?_, fun j hj => absurd hj (by omega)⟩
    · rw [Tactic.rf_get_x13]; simp
    · have hqh := hN.hi
      have hal := le_alignSize (24 * (regs .x12).toNat)
      have ht : (BitVec.ofNat 64 (24 * (regs .x12).toNat) + m1.getMem (top + 18446744073709551488#64)).toNat =
          24 * (regs .x12).toNat + q := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hq]; omega
      rw [Tactic.rf_get_x10, h24n]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_neg (k := 24) rfl (by rw [ht]; omega), ht, toNat_add_ofNat (by omega), hq]
      omega
    · rv_mem; exact e384
    · rv_mem; rfl
    · rv_mem; exact e400
    · rw [hq]; exact hMb
  · rw [e400, inWindow_iff, e8]; omega
  · rw [e400, e8]; omega
  -- `k ≠ 0`: to the outer loop
  · rw [e400, hup _ (by omega), hl0'] at hc
    have hk0 : fs.length ≠ 0 := fun h0 => hc (by rw [h0])
    have hn2 : 1 < (regs .x12).toNat := by
      have : (regs .x12).toNat ≠ 1 := fun h1 => ‹¬regs .x12 = 1#64› (BitVec.eq_of_toNat_eq h1)
      omega
    have hp0 := hup (regs .x11 + 8#64) (by omega)
    have h24k := mul24 (w := BitVec.ofNat 64 fs.length) (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at h24k
    refine h67 (m1.getMem (top + 18446744073709551488#64)) _ _ ⟨⟨Tactic.rf_get_x2 .., ?_,
      by rw [Tactic.rf_get_x13]; simp, Tactic.rf_get_x18 .., by rw [Tactic.rf_get_x26, hA8]⟩, by omega, hk0, rfl,
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      fun j hj => absurd hj (by omega)⟩
    · rw [Tactic.rf_get_x8, e400, hup _ (by omega), hl0']
    · rv_mem; exact e384
    · rv_mem; rfl
    · rv_mem; exact e400
    · rv_mem; rw [e400, hup _ (by omega), hl0']
    · rv_mem; rfl
    · rv_mem; rw [e400, hp0]
    · rv_mem; rw [e400, hup _ (by omega), hl0', h24k]
    · rv_mem; rw [e400, hp0, hup _ (by omega), hl0', h24k]
    · simp only [List.map_nil, List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.add_zero]
      rw [hq]
      exact ((((hMb.stkc hx2 hlim 192 rfl (by omega) (by omega)).stkc hx2 hlim 184 rfl (by omega) (by omega)).stkc
        hx2 hlim 160 rfl (by omega) (by omega)).stkc hx2 hlim 200 rfl (by omega) (by omega)).stkc hx2 hlim 208 rfl
        (by omega) (by omega)

end Rv64mc.ProofF.Bus.FromElemForms
