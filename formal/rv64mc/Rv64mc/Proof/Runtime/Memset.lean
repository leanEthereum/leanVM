/-
  Rv64mc.Proof.Runtime.Memset

  `compiler_builtins`' `memset(dst, c, n)` meets `MemsetSpecO` (`Spec/Runtime/MemsetOwned.lean`): it returns `dst`
  with `[dst, dst + n)` holding `c`'s low byte and every other byte kept, writing at most the doublewords of
  `[dst, dst + n)`. The total proof with the bytes (`MemsetBytesT.lean`) replayed as a partial one: the same parts
  and invariants (`MemsetT.Base`, `TailInv`, `DwInv`, `HeadInv`, `MemsetBytesT.Fill`), each part stepped by `rv_sym`
  against `SafeN` in SP1's context, each loop `SafeN.loop`. The destination's stores keep the static data and `NEXT`
  by its being owned (`CopyP.InWinP`), in place of the total proof's windows.

  ## Main results

  * `ok`, `wrapper_ok`: `compiler_builtins`' `memset`, the C wrapper
-/

import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.Proof.Runtime.CopyP
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Runtime.Forward
import Rv64mc.Gen.Tmpl.Memset

namespace Rv64mc.Proof.Runtime.Memset

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime Rv64mc.Proof.Runtime.CopyP
open Rv64mc.Proof.Runtime.MemsetT (Kept Base TailInv DwInv HeadInv)
open Rv64mc.Proof.Runtime.MemsetBytesT (Fill splat extractByte_splat)
open Rv64mc.Proof.Runtime.CopyT (toNat_and_not7 toNat_neg_and7)
open Rv64mc.Gen.CompilerBuiltins.Mem.Memset (Link tmpl)

variable {env : Env}

/-- `x - 1` as a number, for `x ≠ 0`. -/
private theorem toNat_sub_one {x : Word} (h : 0 < x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

set_option hygiene false in
/-- A branch's comparison as numbers. -/
local macro "nat_hc" : tactic => `(tactic| (
  (try simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.zero_mod] at hc);
  (try simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.zero_mod] at hc_1)))

/-- A register file written only at `x12` to `x16` agrees with its start elsewhere. -/
local macro "agree" : tactic => `(tactic| (intro x h12 h13 h14 h15 h16) <;>
  simp only [Lprog.updReg_apply, h12, h13, h14, h15, h16, ↓reduceIte])

/-- **`memset` meets `MemsetSpecO`**, with no stack. -/
theorem ok (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) :
    MemsetSpecO env p i 0 := by
  intro G bud Q ret top rest regs m ⟨⟨hra, hsp⟩, hstk, hst, hnx, ⟨hnw, hown⟩, hal⟩ hk
  have hn := hnw
  unfold SetPre NoWrap at hn
  have hW : (regs .x12).toNat ≠ 0 → InWinP env (regs .x10) (regs .x12).toNat := fun h0 =>
    InWinP.of_owned (hsp ▸ hown.resolve_left h0) hnx (by omega)
  -- the return, with every byte of `[dst, dst + n)` written
  have hRet : ∀ r m', Base env ret top regs m r m' →
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8)
        ((regs .x10).toNat + (regs .x12).toNat) →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 75, ret, top⟩ :: rest, r, m'⟩ := by
    intro r m' ⟨h1, ha, h10, _, hk'⟩ hf
    have hs := hf.setPost hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := id ha
    rv_sym hp with [h1, ha.1]
    all_goals first | exact hk'.1 | exact hk'.2.1 | exact hs.1 | exact hs.2
  -- the bytes after the doublewords: `x13` the next, `x12 = k` left
  have hTail : ∀ k r m', (TailInv env ret top regs m k r m' ∧
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (r .x13).toNat) →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 66, ret, top⟩ :: rest, r, m'⟩ := by
    refine SafeN.loop (I := rvIsa) _ fun k r m' ⟨⟨hb, hk12, hk0, hlo, hend⟩, hf⟩ ih => ?_
    have hw := hW (by omega)
    have hb' := ((hb.upd (d := .x12) (by decide) (r .x12 + 18446744073709551615#64)).upd (d := .x13) (by decide)
      (r .x13 + 1#64)).mem (Kept.setByteP hb.2.2.2.2 hw hlo (by omega) ((r .x11).truncate 8))
    have hf' := hf.byte (v := (r .x11).truncate 8) rfl hlo (by omega) hn (by rw [hb.2.2.2.1])
    have hx := toNat_add_ofNat (a := r .x13) (k := 1) (by unfold InWinP at hw; omega)
    have h1 := toNat_sub_one (x := r .x12) (by omega)
    rv_sym hp stop [75]
    all_goals nat_hc
    · refine ih (k - 1) _ _ (by omega) ⟨⟨hb', ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try tomega
      tnorm
      rw [show (r .x13 + 1#64).toNat = (r .x13).toNat + 1 from hx]
      exact hf'
    · refine hRet _ _ hb' ?_
      rw [show (regs .x10).toNat + (regs .x12).toNat = (r .x13).toNat + 1 by
        omega]
      exact hf'
  -- after the doublewords: `x13` their end, `x12 % 8` bytes after it
  have hSec3 : ∀ r m', Base env ret top regs m r m' → (regs .x10).toNat ≤ (r .x13).toNat →
      (r .x13).toNat + (r .x12).toNat % 8 = (regs .x10).toNat + (regs .x12).toNat →
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (r .x13).toNat →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 52, ret, top⟩ :: rest, r, m'⟩ := by
    intro r m' hb hlo hend hf
    have h7 := Proof.Runtime.Alloc.and7 (r .x12)
    have hx : (r .x13 + (r .x12 &&& 7#64)).toNat = (r .x13).toNat + (r .x12).toNat % 8 := by
      rw [BitVec.toNat_add, h7]
      omega
    have hb' := (hb.upd (d := .x12) (by decide) (r .x12 &&& 7#64)).upd (d := .x14) (by decide)
      (r .x13 + (r .x12 &&& 7#64))
    rv_sym hp stop [66, 75]
    all_goals nat_hc
    · exact hTail ((r .x12).toNat % 8) _ _ ⟨⟨hb', by tnorm; exact h7, by omega, by tnorm; exact hlo, by tomega⟩,
        by tnorm; exact hf⟩
    · refine hRet _ _ hb' ?_
      rw [show (regs .x10).toNat + (regs .x12).toNat = (r .x13).toNat by omega]
      exact hf
  -- the doublewords
  have hDw : ∀ k r m', (DwInv env ret top regs m k r m' ∧ r .x15 = splat (regs .x11) ∧
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (r .x14).toNat) →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 46, ret, top⟩ :: rest, r, m'⟩ := by
    refine SafeN.loop (I := rvIsa) _
      fun k r m' ⟨⟨hb, hal8, hlo, hend, hk0, hk8, hend3⟩, hs, hf⟩ ih => ?_
    have hw := hW (by omega)
    have hx : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by unfold InWinP at hw; omega)
    have hb' := (hb.upd (d := .x14) (by decide) (r .x14 + 8#64)).mem
      (Kept.setMemP hb.2.2.2.2 (v := r .x15) hw hal8 hlo (by omega))
    have hf' := hf.dword (v := r .x15) rfl hal8 hlo (by omega) hn (fun k hk => by rw [hs]; exact extractByte_splat _ hk)
    rv_sym hp stop [52]
    all_goals nat_hc
    · refine ih (k - 8) _ _ (by omega) ⟨⟨hb', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals first | tomega | (tnorm; rw [hx]; exact hf')
    · refine hSec3 _ _ hb' (by tomega) (by tomega) ?_
      tnorm
      rw [show (r .x13).toNat = (r .x14).toNat + 8 by omega]
      exact hf'
  -- from the first doubleword boundary `x14 = dst + x13`
  have hSec2 : ∀ r m', Base env ret top regs m r m' → (r .x14).toNat % 8 = 0 →
      (r .x14).toNat = (regs .x10).toNat + (r .x13).toNat → (r .x13).toNat ≤ 7 →
      (r .x12).toNat = (regs .x12).toNat → 16 ≤ (regs .x12).toNat →
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (r .x14).toNat →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 24, ret, top⟩ :: rest, r, m'⟩ := by
    intro r m' hb hal8 h14 h13 h12 h16 hf
    have hs : (r .x12 - r .x13).toNat = (regs .x12).toNat - (r .x13).toNat := by
      rw [BitVec.toNat_sub]
      omega
    have ha := toNat_and_not7 (r .x12 - r .x13)
    have he : (r .x14 + (r .x12 - r .x13 &&& 18446744073709551608#64)).toNat =
        (r .x14).toNat + ((regs .x12).toNat - (r .x13).toNat - ((regs .x12).toNat - (r .x13).toNat) % 8) := by
      rw [BitVec.toNat_add, ha, hs]
      omega
    rv_sym hp stop [46, 52]
    all_goals nat_hc
    · refine hSec3 _ _ (Base.of_agree hb (by agree)) (by tomega) (by tomega) ?_
      tnorm
      rw [show (r .x14 + (r .x12 - r .x13 &&& 18446744073709551608#64)).toNat = (r .x14).toNat by omega]
      exact hf
    · refine hDw ((regs .x12).toNat - (r .x13).toNat - ((regs .x12).toNat - (r .x13).toNat) % 8) _ _
        ⟨⟨Base.of_agree hb (by agree), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals first | tomega | (tnorm; rw [hb.2.2.2.1]; rfl)
  -- the bytes before the first doubleword boundary
  have hHead : ∀ k r m', (HeadInv env ret top regs m k r m' ∧
      Fill m m' (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (r .x16).toNat) →
      rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 16, ret, top⟩ :: rest, r, m'⟩ := by
    refine SafeN.loop (I := rvIsa) _
      fun k r m' ⟨⟨hb, hk15, hk0, hlo, hend, h14, hal8, h13, h12, h16⟩, hf⟩ ih => ?_
    have hw := hW (by omega)
    have h1 := toNat_sub_one (x := r .x15) (by omega)
    have hx := toNat_add_ofNat (a := r .x16) (k := 1) (by unfold InWinP at hw; omega)
    have hb' := ((hb.upd (d := .x15) (by decide) (r .x15 + 18446744073709551615#64)).upd (d := .x16) (by decide)
      (r .x16 + 1#64)).mem (Kept.setByteP hb.2.2.2.2 hw hlo (by omega) ((r .x11).truncate 8))
    have hf' := hf.byte (v := (r .x11).truncate 8) rfl hlo (by omega) hn (by rw [hb.2.2.2.1])
    rv_sym hp stop [24]
    all_goals nat_hc
    · refine ih (k - 1) _ _ (by omega) ⟨⟨hb', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try tomega
      tnorm; rw [hx]; exact hf'
    · refine hSec2 _ _ hb' (by tomega) (by tomega) (by tomega) (by tomega) h16 ?_
      tnorm
      rw [show (r .x14).toNat = (r .x16).toNat + 1 by
        omega]
      exact hf'
  -- the entry
  have hb0 : Base env ret top regs m regs m := ⟨hra, AbiRegs.refl hsp, rfl, rfl, Env.Frame.refl hnx, hst, rfl⟩
  have h16 : (16#64 : Word).toNat = 16 := rfl
  have hn16 := hn
  rv_sym hp stop [16, 24, 66, 75]
  all_goals nat_hc
  -- fewer than 16 bytes: none
  · refine hRet _ _ (Base.of_agree hb0 (by agree)) ?_
    have hx : (regs .x10 + regs .x12).toNat = (regs .x10).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add]; omega
    rw [show (regs .x10).toNat + (regs .x12).toNat = (regs .x10).toNat by omega]
    exact Fill.refl
  -- fewer than 16 bytes: one byte at a time
  · have hx : (regs .x10 + regs .x12).toNat = (regs .x10).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add]; omega
    exact hTail (regs .x12).toNat _ _ ⟨⟨Base.of_agree hb0 (by agree), by tomega, by omega, by tomega, by tomega⟩,
      by tnorm; exact Fill.refl⟩
  -- at least 16, `dst` aligned: the doublewords
  · have h13 := toNat_neg_and7 (regs .x10)
    have hx : (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat =
        (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 := by
      rw [BitVec.toNat_add, h13]; omega
    refine hSec2 _ _ (Base.of_agree hb0 (by agree)) (by tomega) (by tomega) (by tomega) (by tomega) (by omega) ?_
    tnorm
    rw [show (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat = (regs .x10).toNat by omega]
    exact Fill.refl
  -- at least 16: the bytes to a doubleword boundary first
  · have h13 := toNat_neg_and7 (regs .x10)
    have hx : (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat =
        (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 := by
      rw [BitVec.toNat_add, h13]; omega
    exact hHead ((8 - (regs .x10).toNat % 8) % 8) _ _ ⟨⟨Base.of_agree hb0 (by agree), by tomega, by omega,
      by tomega, by tomega, by tomega, by tomega, by tomega, by tomega, by omega⟩, by tnorm; exact Fill.refl⟩

/-- **The C wrapper `memset` meets `MemsetSpecO`**, a tail call of `compiler_builtins`' (`tail_ok`). -/
theorem wrapper_ok {p : Lprog (Op Reg) Reg} {i need : Nat} (L : Rv64mc.Gen.Memset.Link)
    (hp : p[i]? = some (Rv64mc.Gen.Memset.tmpl L)) (hL : L.WF p) (h : MemsetSpecO env p L.memset.idx need) :
    MemsetSpecO env p i need :=
  tail_ok hp rfl hL.memset hL.s0 h (fun _ _ h => by simpa [SetPre, updReg_apply] using h)
    (fun _ _ _ _ h => by simpa [SetPost, updReg_apply] using h)
    (fun _ _ _ h => by simpa [CopyOut, updReg_apply] using h)

end Rv64mc.Proof.Runtime.Memset

/-- info: 'Rv64mc.Proof.Runtime.Memset.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.Memset.ok

/-- info: 'Rv64mc.Proof.Runtime.Memset.wrapper_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.Memset.wrapper_ok
