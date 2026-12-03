/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Common

  What the parts of `linear_transpose::<E>`'s proof share. The frame (entry `sp` = `top`) is the legacy image's:
  `g` (1600 `E`s at `top - 30792`, `gO`), the column sums (320 `E`s at `top - 5192`, `cO`), `allocate_first_fit`'s
  result at `top - 72` (`rsO`), six saved registers at `top - 8` down to `top - 48` (`offs6`), `sp = top - 30816`
  (`spO`). The legacy proof's Env-free lemmas (`Proof/Keccak/LinearTranspose.lean`: `gF`, `colsF`, `outE`, the
  divisions by `mulhu`) are imported, not copied.

  **Before the allocation** every part keeps `KS`: the saved slots, a frame writing only the stack below `top`, the
  static data and the code map.

  ## Main definitions

  * `spO`, `gO`, `cO`, `rsO`, `offs6`, `vals6`, `StkW`, `KS`, `RegsB`, `piA`, `rhoA`

  ## Main results

  * `KS.set`, `KS.call`: a store or a callee's frame below the slots keeps `KS`
  * `pi_load`, `rho_load`, `magic_load`: the tables' words from `LtDataAt`
  * `w_load`: an element of `w`, from its slice and a frame on the stack only
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Defs
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.Proof.Keccak.LinearTranspose
import Rv64mc.Proof.Runtime.SavedT

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.Proof.Runtime.SavedT (Saved SlotsIn)
open Rv64mc.Proof.Keccak.LinearTranspose (gF shl_ofNat pi_lt rho_lt sext32)
open Rv64mc (inWindow_iff)

/-- `sp` in the body: `top - 30816`. A notation, so that terms carry the literal the executor computes. -/
scoped notation "spO" => (18446744073709520800#64 : Word)
/-- `g`: `top - 30792`. -/
scoped notation "gO" => (18446744073709520824#64 : Word)
/-- The column sums: `top - 5192`. -/
scoped notation "cO" => (18446744073709546424#64 : Word)
/-- `allocate_first_fit`'s result: `top - 72`. -/
scoped notation "rsO" => (18446744073709551544#64 : Word)

/-- The saved registers' slots, `top - 8` (`ra`) down to `top - 48` (`s4`). -/
abbrev offs6 : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64]

/-- The values the slots hold: the return address and the entry's `s0` to `s4`. -/
abbrev vals6 (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20]

/-- The callee's own stack below `top`. -/
def StkW (env : EnvH) (top a : Word) : Prop := env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat

/-- **What the parts before the allocation keep since the entry `m`**: the slots, a frame on the stack below `top`,
the static data, the code map. -/
def KS (env : EnvH) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Saved top offs6 (vals6 ret regs) M ∧ FrameW (StkW env top) m M ∧ env.Static M ∧ M.code = m.code

theorem slots6 : SlotsIn 48 offs6 := by
  simp only [SlotsIn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BitVec.toNat_ofNat]
  omega

/-- **A store below the slots keeps `KS`.** -/
theorem KS.set {env : EnvH} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {x v : Word}
    (h : KS env ret top regs m M) (h48 : 48 ≤ top.toNat) (hlo : env.stackLimit.toNat ≤ x.toNat)
    (hhi : x.toNat + 48 < top.toNat) : KS env ret top regs m (M.setMem x v) := by
  obtain ⟨hs, hf, hst, hc⟩ := h
  have hlay := env.layout
  refine ⟨Saved.keep h48 (fun a h1 _ => MachineState.getMem_setMem_ne fun e => by rw [e] at h1; omega) slots6 hs,
    hf.setMem ⟨hlo, by omega⟩, env.static_frame M _ (fun a h1 h2 => MachineState.getMem_setMem_ne fun e => by
      rw [e] at h2; omega) hst, by rw [MachineState.code_setMem]; exact hc⟩

/-- **A callee's frame below the slots keeps `KS`.** -/
theorem KS.call {env : EnvH} {ret top : Word} {regs : Reg → Word} {m M M' : MachineState} {W : Word → Prop}
    (h : KS env ret top regs m M) (h48 : 48 ≤ top.toNat) (hf : FrameW W M M')
    (hW : ∀ a, W a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 48 < top.toNat) (hst : env.Static M')
    (hc : M'.code = M.code) : KS env ret top regs m M' := by
  obtain ⟨hs, hf0, -, hc0⟩ := h
  refine ⟨Saved.keep h48 (fun a h1 _ => hf a fun hw => by have := hW a hw; omega) slots6 hs,
    hf0.trans hf fun a hw => ⟨(hW a hw).1, by have := (hW a hw).2; omega⟩, hst, hc.trans hc0⟩

/-- The registers every part of the body keeps: `sp`, the slot, `s0` the result's slot, `s3 = 25`, `s4` the address
of `g`, `s5` to `s11` the entry's. -/
def RegsB (top : Word) (regs R : Reg → Word) : Prop :=
  R .x2 = top + spO ∧ R .x8 = regs .x10 ∧ R .x18 = top + rsO ∧ R .x19 = 25#64 ∧ R .x20 = top + gO ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- `KECCAK_PI`'s address at the link. -/
abbrev piA (L : Link) : Word := L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo
/-- `KECCAK_RHO`'s address at the link. -/
abbrev rhoA (L : Link) : Word := L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo

/-! ## The tables -/

theorem pi_words : ∀ k, k < 25 → GenF.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words.getD k 0 <<< 6 =
    BitVec.ofNat 64 (64 * Model.keccakPiRust.getD k 0) := by decide +kernel

/-- **`KECCAK_PI[lane]`**, as the code reads it and shifts it to a lane's first position. -/
theorem pi_load {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    {M : MachineState} (hs : env.Static M)
    {k : Nat} (hk : k < 25) :
    M.getMem (piA L + BitVec.ofNat 64 k <<< 3) <<< 6 = BitVec.ofNat 64 (64 * Model.keccakPiRust.getD k 0) := by
  have hl : k < GenF.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words.length := by
    simp [GenF.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words]; omega
  rw [shl_ofNat, show 2 ^ 3 * k = 8 * k by omega, piA, hL.d_c200_f4afdee4,
    env.static_data M hs _ (hD.1 k hl), ← List.getD_eq_getElem _ 0 hl]
  exact pi_words k hk

theorem rho_words : ∀ k, k < 25 → UnOp.eval (UnOp.sext .b4) (BitVec.zeroExtend 64 (extractWord32
    (GenF.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words.getD (k / 2) 0) (k % 2))) =
    BitVec.ofNat 64 (Model.keccakRhoRust.getD k 0) := by decide +kernel

/-- **`KECCAK_RHO[lane]`**, as the code reads it: a signed `u32` load from an 8-aligned table. -/
theorem rho_load {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    (hra : L.d_c100_179d68cc.addr.toNat % 8 = 0 ∧ L.d_c100_179d68cc.addr.toNat < 2 ^ 63) {M : MachineState}
    (hs : env.Static M) {k : Nat} (hk : k < 25) :
    UnOp.eval (UnOp.sext .b4) (BitVec.zeroExtend 64 (M.getWord32 (rhoA L + BitVec.ofNat 64 k <<< 2))) =
      BitVec.ofNat 64 (Model.keccakRhoRust.getD k 0) := by
  have hl : k / 2 < GenF.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words.length := by
    simp [GenF.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words]; omega
  have hlt := L.d_c100_179d68cc.addr.isLt
  have ha : (rhoA L + BitVec.ofNat 64 k <<< 2).toNat = L.d_c100_179d68cc.addr.toNat + 4 * k := by
    rw [rhoA, hL.d_c100_179d68cc, shl_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hal : alignToDword (rhoA L + BitVec.ofNat 64 k <<< 2) =
      L.d_c100_179d68cc.addr + BitVec.ofNat 64 (8 * (k / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [Rv64mc.toNat_alignToDword, ha, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hbo : byteOffset (rhoA L + BitVec.ofNat 64 k <<< 2) / 4 = k % 2 := by
    rw [Rv64mc.byteOffset_eq_toNat_mod, ha]; omega
  unfold MachineState.getWord32
  rw [hal, hbo, env.static_data M hs _ (hD.2.1 _ hl), ← List.getD_eq_getElem _ 0 hl]
  exact rho_words k hk

/-- `toNat` of a word sum as numbers, for `omega` (no wrap needed: `omega` reads the `%`). -/
macro "bvn" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
  BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]; omega))

/-- **The tables' addresses at the link**: 8-aligned and low, as the image's are. -/
def LtAddr (L : Link) : Prop :=
  L.d_c200_f4afdee4.addr.toNat % 8 = 0 ∧ L.d_c200_f4afdee4.addr.toNat < 2 ^ 63 ∧
    L.d_c100_179d68cc.addr.toNat % 8 = 0 ∧ L.d_c100_179d68cc.addr.toNat < 2 ^ 63

/-- `KECCAK_PI[lane]`'s load: in a window and aligned. -/
theorem pi_win {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    (hA : LtAddr L) {top : Word} {M : MachineState} (hW : WindowsH env top M) {k : Nat} (hk : k < 25) :
    inWindow (piA L + BitVec.ofNat 64 k <<< 3) 8 = true ∧ (piA L + BitVec.ofNat 64 k <<< 3).toNat % 8 = 0 := by
  have hl : k < GenF.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words.length := by
    simp [GenF.Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words]; omega
  have e : piA L + BitVec.ofNat 64 k <<< 3 = L.d_c200_f4afdee4.addr + BitVec.ofNat 64 (8 * k) := by
    rw [piA, hL.d_c200_f4afdee4, shl_ofNat, show 2 ^ 3 * k = 8 * k by omega]
  rw [e]
  refine ⟨hW.data (hD.1 k hl), ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hA.1; have := hA.2.1; omega

/-- `KECCAK_RHO[lane]`'s load: in a window (its doubleword's) and 4-aligned. -/
theorem rho_win {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    (hA : LtAddr L) {top : Word} {M : MachineState} (hW : WindowsH env top M) {k : Nat} (hk : k < 25) :
    inWindow (rhoA L + BitVec.ofNat 64 k <<< 2) 4 = true ∧ (rhoA L + BitVec.ofNat 64 k <<< 2).toNat % 4 = 0 := by
  have hl : k / 2 < GenF.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words.length := by
    simp [GenF.Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words]; omega
  obtain ⟨-, -, h8, h63⟩ := hA
  have ha : (rhoA L + BitVec.ofNat 64 k <<< 2).toNat = L.d_c100_179d68cc.addr.toNat + 4 * k := by
    rw [rhoA, hL.d_c100_179d68cc, shl_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw := inWindow_iff.1 (hW.data (hD.2.1 _ hl))
  simp only at hw
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (k / 2)) (by omega)] at hw
  refine ⟨inWindow_iff.2 ?_, by rw [ha]; omega⟩
  rw [ha]
  rw [Nat.mod_eq_of_lt (by omega)] at hw
  omega

/-- The multiplier of the division by `5`, at the link. -/
theorem magic_load {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    {M : MachineState} (hs : env.Static M) :
    M.getMem (L.d_c8_e5d50e4a.hi + L.d_c8_e5d50e4a.lo) = 0x3333333333333334#64 := by
  have := env.static_data M hs _ (hD.2.2 0 (by decide))
  rw [hL.d_c8_e5d50e4a]
  simpa [GenF.Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words] using this

theorem magic_win {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} (hL : L.WF p) (hD : LtDataAt env L)
    {top : Word} {M : MachineState} (hW : WindowsH env top M) :
    inWindow (L.d_c8_e5d50e4a.hi + L.d_c8_e5d50e4a.lo) 8 = true := by
  have := hW.data (hD.2.2 0 (by decide))
  rw [hL.d_c8_e5d50e4a]
  simpa using this

/-! ## The weights `w` -/

/-- **An element of `w`**, at the entry's slice, through a frame on the stack below `top`: its limbs, its two words'
windows and alignment. -/
theorem w_load {env : EnvH} {top w len : Word} {ws : List E} {m M : MachineState}
    (hsl : ESliceH env top w len ws m) (hF : FrameW (StkW env top) m M) {j : Nat} (hj : j < ws.length) :
    M.getMem (w + BitVec.ofNat 64 (16 * j)) = (Model.limbs ws[j]).1 ∧
      M.getMem (w + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ws[j]).2 ∧
      inWindow (w + BitVec.ofNat 64 (16 * j)) 8 = true ∧ (w + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 ∧
      inWindow (w + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true ∧
      (w + BitVec.ofNat 64 (16 * j) + 8#64).toNat % 8 = 0 := by
  obtain ⟨-, hE, hwin⟩ := hsl
  replace hE : EListAt m w (ws.map Model.limbs) := hE
  have hne : ws ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨h8, hwin, hout⟩ := hwin.resolve_left hne
  simp only [GenF.Layouts.E.byteSize] at hwin hout
  rw [inWindow_iff] at hwin
  have e0 : (w + BitVec.ofNat 64 (16 * j)).toNat = w.toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (w + BitVec.ofNat 64 (16 * j) + 8#64).toNat = w.toNat + 16 * j + 8 := by
    rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
  have hk := hE.2 j (by simpa using hj)
  simp only [EAt, List.getElem_map] at hk
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at hk
  have a0 : w + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 = w + BitVec.ofNat 64 (16 * j) := by bvn
  rw [a0] at hk
  have hlim := env.stackLimit.isLt
  refine ⟨by rw [hF _ fun h => by unfold StkW at h; rw [e0] at h; omega]; exact hk.1,
    by rw [hF _ fun h => by unfold StkW at h; rw [e8] at h; omega]; exact hk.2,
    inWindow_iff.2 (by rw [e0]; omega), by rw [e0]; omega, inWindow_iff.2 (by rw [e8]; omega),
    by rw [e8]; omega⟩

/-! ## The frame's arrays -/

/-- `top` plus a negative literal offset, as a number (the literal's `toNat` by `rfl`, never by `simp`). -/
theorem toNat_off {top c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k := toNat_neg hc hk

theorem toNat_g {top : Word} (h : 30816 ≤ top.toNat) {k : Nat} (hk : k ≤ 1600) :
    (top + gO + BitVec.ofNat 64 (16 * k)).toNat = top.toNat - 30792 + 16 * k ∧
      (top + gO + BitVec.ofNat 64 (16 * k) + 8#64).toNat = top.toNat - 30792 + 16 * k + 8 := by
  have e := toNat_off (top := top) (c := gO) (k := 30792) rfl (by omega)
  have := top.isLt
  have e1 : (top + gO + BitVec.ofNat 64 (16 * k)).toNat = top.toNat - 30792 + 16 * k := by
    rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
  refine ⟨e1, ?_⟩
  rw [BitVec.toNat_add, e1]; simp only [BitVec.toNat_ofNat]; omega

theorem toNat_c {top : Word} (h : 30816 ≤ top.toNat) {k : Nat} (hk : k ≤ 320) :
    (top + cO + BitVec.ofNat 64 (16 * k)).toNat = top.toNat - 5192 + 16 * k ∧
      (top + cO + BitVec.ofNat 64 (16 * k) + 8#64).toNat = top.toNat - 5192 + 16 * k + 8 := by
  have e := toNat_off (top := top) (c := cO) (k := 5192) rfl (by omega)
  have := top.isLt
  have e1 : (top + cO + BitVec.ofNat 64 (16 * k)).toNat = top.toNat - 5192 + 16 * k := by
    rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
  refine ⟨e1, ?_⟩
  rw [BitVec.toNat_add, e1]; simp only [BitVec.toNat_ofNat]; omega

/-- Two offsets from one base, added. -/
theorem ofs_eq (T : Word) {a c b d : Nat} (h : a + c = b + d) :
    T + BitVec.ofNat 64 a + BitVec.ofNat 64 c = T + BitVec.ofNat 64 b + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, h]

/-- Two offsets from one base that agree, as numbers. -/
theorem ofs_inj {T : Word} {a c b d : Nat}
    (h : T + BitVec.ofNat 64 a + BitVec.ofNat 64 c = T + BitVec.ofNat 64 b + BitVec.ofNat 64 d)
    (ha : a + c < 2 ^ 64) (hb : b + d < 2 ^ 64) : a + c = b + d := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at h
  have := congrArg BitVec.toNat ((BitVec.add_right_inj T).1 h)
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The next lane's end, as the code computes it from the lane. -/
theorem lane_end (T : Word) (lane : Nat) :
    BitVec.ofNat 64 lane <<< 10 + T + 1032#64 = T + BitVec.ofNat 64 (16 * (64 * (lane + 1))) + 8#64 := by
  bvn

/-- **A doubleword of the frame**: in a window, hitting no code, at the memory `M` whose code map is the entry's. -/
theorem stk_ok {env : EnvH} {top : Word} {m M : MachineState} (hW : WindowsH env top m) (hc : M.code = m.code)
    {a : Word} (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ top.toNat) :
    inWindow a 8 = true ∧ RiscvZkvm.Rv64.noCodeAt M a 8 = true := by
  have h1 := hW.stackLimit_ge
  have h2 := hW.top_le
  have hw : inWindow a 8 = true := inWindow_iff.2 (.inr ⟨by omega, by omega⟩)
  exact ⟨hw, (hW.after hc).noCodeAt hw (by decide)⟩

end Rv64mc.ProofF.Keccak.LinearTranspose
