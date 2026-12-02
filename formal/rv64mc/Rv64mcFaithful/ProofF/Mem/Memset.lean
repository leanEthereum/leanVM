/-
  Rv64mcFaithful.ProofF.Mem.Memset

  **`memset` of the faithful image meets `MemsetGH`** (`Mem/Defs.lean`), and so `MemsetH`. The template is
  `compiler_builtins`' `memset` inlined into the C symbol (38 instructions): below 16 bytes a byte loop (label 33);
  from 16 on, the bytes up to the destination's first 8-byte boundary (label 8), its doublewords (label 23), each
  `c`'s low byte eight times (`pat`, built by a `mulhu`), then the bytes after them (label 33 again). The legacy
  proof of the same loops over another splat (`Proof/Runtime/MemsetBytesT.lean`) gives the byte bookkeeping `Fill`,
  reused: each loop's invariant (`TailInv`, `DwInv`, `HeadInv`) carries the bytes written so far, the frame over
  the write set (`Wr`), the static data and the code (`Base`); each is `Total.loop` with the bytes left as the
  measure, stepped by `rv_symTH`, the destination's numbers from `DstOk` (`Dst`).

  ## Main definitions

  * `pat`, `Wr`, `Base`, `Dst`, `TailInv`, `DwInv`, `HeadInv`

  ## Main results

  * `extractByte_pat`: each byte of the stored doubleword is `c`'s low byte
  * `total`, `memset_image`, `memsetH_image`
-/

import Rv64mcFaithful.ProofF.Mem.Defs
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Mem.Memset

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.BytecodeNew (DstOk)
open Rv64mc.GenF.Memset (Link tmpl)
open Rv64mc.Proof.Runtime.MemsetBytesT (Fill)

/-- The doubleword the code stores: `c`'s low byte spread by `mulhu` and a shift. -/
def pat (c : Word) : Word :=
  BinOp.mulhu.eval (c <<< 56) 4311810304#64 <<< 32 ||| BinOp.mulhu.eval (c <<< 56) 4311810304#64

/-- The stored doubleword's bytes, for each byte value. -/
theorem pat_bytes_lit : ∀ j : Fin 256, ∀ k : Fin 8,
    extractByte (pat (BitVec.ofNat 64 j)) k = BitVec.ofNat 8 j := by
  decide +kernel

theorem extractByte_pat (c : Word) {k : Nat} (hk : k < 8) : extractByte (pat c) k = c.truncate 8 := by
  have h1 : c <<< 56 = BitVec.ofNat 64 (c.toNat % 256) <<< 56 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2 : c.truncate 8 = BitVec.ofNat 8 (c.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have := pat_bytes_lit ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩ ⟨k, hk⟩
  simp only [pat] at this ⊢
  rw [h1, h2]
  exact this

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The write set: the stack below the entry `sp`, the doublewords from `dst` rounded down to `dst + n`. -/
def Wr (env : EnvH) (regs : Reg → Word) (a : Word) : Prop :=
  StackW env (regs .x2)
    (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a

/-- What every loop keeps: the registers the contract keeps, `c` in `x11`, the frame, the static data, the code. -/
def Base (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AbiRegs top regs R ∧ R .x1 = ret ∧ R .x11 = regs .x11 ∧ FrameW (Wr env regs) m M ∧ env.Static M ∧
    M.code = m.code

/-- The destination's bytes in a window apart from the static data, as numbers, where there are some. -/
def Dst (env : EnvH) (regs : Reg → Word) : Prop :=
  0 < (regs .x12).toNat ∧ (regs .x10).toNat + (regs .x12).toNat < 2 ^ 64 ∧
    ((env.staticHi.toNat ≤ (regs .x10).toNat / 8 * 8 ∧ (regs .x2).toNat ≤ (regs .x10).toNat / 8 * 8) ∨
      (regs .x10).toNat + (regs .x12).toNat ≤ env.staticLo.toNat)

variable {regs : Reg → Word} {m M : MachineState}

/-- `DstOk`'s numbers, where there are bytes. -/
theorem dst_of {top : Word} {m : MachineState} (hw : WindowsH env top m)
    (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat) (h : DstOk env (regs .x2) (regs .x10) (regs .x12).toNat)
    (hn : 0 < (regs .x12).toNat) : Dst env regs := by
  have hW := hw.winFacts
  unfold WinFacts at hW
  have := env.layout
  rcases h with h | h | h
  · omega
  · refine ⟨hn, by omega, .inl ⟨?_, h.1⟩⟩
    have := env.alloc_ok
    omega
  · exact ⟨hn, by omega, .inr (by omega)⟩

/-- A byte store inside the destination keeps the frame and the static data. -/
theorem byte_ok (hd : Dst env regs) (hF : FrameW (Wr env regs) m M) (hS : env.Static M) {x : Word}
    (h1 : (regs .x10).toNat ≤ x.toNat) (h2 : x.toNat < (regs .x10).toNat + (regs .x12).toNat) (c : BitVec 8) :
    FrameW (Wr env regs) m (M.setByte x c) ∧ env.Static (M.setByte x c) := by
  have ha := toNat_alignToDword' x
  refine ⟨hF.setByte (.inr ⟨by omega, by omega⟩), EnvH.static_setByte hS ?_⟩
  unfold Dst at hd
  omega

/-- An aligned doubleword store inside the destination keeps the frame and the static data. -/
theorem dword_ok (hd : Dst env regs) (hF : FrameW (Wr env regs) m M) (hS : env.Static M) {x : Word}
    (h1 : (regs .x10).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ (regs .x10).toNat + (regs .x12).toNat) (v : Word) :
    FrameW (Wr env regs) m (M.setMem x v) ∧ env.Static (M.setMem x v) := by
  refine ⟨hF.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setMem hS ?_⟩
  unfold Dst at hd
  omega

/-- `Fill` to the end is the post's bytes. -/
theorem post_of {c : BitVec 8} (hd : Dst env regs)
    (h : Fill m M (regs .x10).toNat (regs .x12).toNat c ((regs .x10).toNat + (regs .x12).toNat)) :
    (∀ k, k < (regs .x12).toNat → M.getByte (regs .x10 + BitVec.ofNat 64 k) = c) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → M.getByte a = m.getByte a := by
  have := h.setPost hd.2.1
  exact ⟨this.1, fun a ha _ => this.2 a (by unfold InRange; omega)⟩

/-- `k - 1` as the code computes it. -/
theorem pred_toNat {k : Nat} (h0 : 0 < k) (h : k < 2 ^ 64) :
    (BitVec.ofNat 64 k + 18446744073709551615#64).toNat = k - 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The byte loop (label 33) with `k` bytes left from `x13`. -/
def TailInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Base env ret top regs m R M ∧ R .x12 = BitVec.ofNat 64 k ∧ 0 < k ∧ (regs .x10).toNat ≤ (R .x13).toNat ∧
    (R .x13).toNat + k = (regs .x10).toNat + (regs .x12).toNat ∧
    Fill m M (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (R .x13).toNat

/-- The doubleword loop (label 23) with `k` bytes of doublewords left from `x14` to `x13`, the pattern in `x15`. -/
def DwInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Base env ret top regs m R M ∧ (R .x14).toNat % 8 = 0 ∧ (regs .x10).toNat ≤ (R .x14).toNat ∧
    (R .x14).toNat + k = (R .x13).toNat ∧ k % 8 = 0 ∧ 0 < k ∧
    (R .x13).toNat + (R .x12).toNat % 8 = (regs .x10).toNat + (regs .x12).toNat ∧ R .x15 = pat (regs .x11) ∧
    Fill m M (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (R .x14).toNat

/-- The doubleword loop's entry, from the first doubleword boundary `x14` with `x12` bytes left and `x13` the
doublewords' end. -/
theorem dwInv_of {ret top : Word} {R : Reg → Word} (hd : Dst env regs) (hB : Base env ret top regs m R M)
    (hal : (R .x14).toNat % 8 = 0) (hlo : (regs .x10).toNat ≤ (R .x14).toNat)
    (hn : (R .x14).toNat + (R .x12).toNat = (regs .x10).toNat + (regs .x12).toNat) (h8 : 8 ≤ (R .x12).toNat)
    (h13 : R .x13 = R .x14 + (R .x12 &&& 18446744073709551608#64)) (h15 : R .x15 = pat (regs .x11))
    (hf : Fill m M (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (R .x14).toNat) :
    DwInv env ret top regs m ((R .x12).toNat - (R .x12).toNat % 8) R M := by
  have ha := Proof.Runtime.CopyT.toNat_and_not7 (R .x12)
  have he : (R .x13).toNat = (R .x14).toNat + ((R .x12).toNat - (R .x12).toNat % 8) := by
    rw [h13, BitVec.toNat_add, ha]; have := hd.2.1; omega
  exact ⟨hB, hal, hlo, by omega, by omega, by omega, by omega, h15, hf⟩

/-- The head loop (label 8) with `k` bytes left from `x16` to the first doubleword boundary `x14 = dst + x13`. -/
def HeadInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Base env ret top regs m R M ∧ R .x15 = BitVec.ofNat 64 k ∧ 0 < k ∧ (regs .x10).toNat ≤ (R .x16).toNat ∧
    (R .x16).toNat + k = (R .x14).toNat ∧ (R .x14).toNat = (regs .x10).toNat + (R .x13).toNat ∧
    (R .x14).toNat % 8 = 0 ∧ (R .x13).toNat ≤ 7 ∧ R .x12 = regs .x12 ∧ 16 ≤ (regs .x12).toNat ∧
    Fill m M (regs .x10).toNat (regs .x12).toNat ((regs .x11).truncate 8) (R .x16).toNat

/-- The calling convention's registers, kept. -/
local macro "abi" : tactic => `(tactic| (unfold AbiRegs; and_intros <;> first | rfl | assumption))

set_option maxHeartbeats 420000 in -- the four loops and the entry, each one executor run, in one declaration
/-- **`memset` meets `MemsetGH`**, with no stack. -/
theorem total (hp : p[i]? = some (tmpl L)) (need : Nat) : MemsetGH env p i need := by
  intro Q ret top rest regs m hpre hstop hk
  rv_introT hpre
  have hTail : ∀ k R M, TailInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
    refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
    have hI' := hI
    obtain ⟨⟨-, -, -, hF, hS, -⟩, -, hk0, hlo, hend, hf⟩ := hI'
    have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by omega)
    have hok := byte_ok hd hF hS hlo (by omega) ((regs .x11).truncate 8)
    have hf' := hf.byte (x := R .x13) (v := (regs .x11).truncate 8) rfl hlo (by omega) hd.2.1 rfl
    have hk1 := pred_toNat hk0 (by have := hd.2.1; omega)
    have hx : (R .x13 + 1#64).toNat = (R .x13).toNat + 1 := toNat_add_ofNat (by have := hd.2.1; omega)
    clear hf hF hS
    rv_introT hI
    rv_symTH hp
    · refine ih (k - 1) _ _ (by omega) ⟨⟨by abi, rfl, rfl, hok.1, hok.2, hI_18⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · show BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k - 1)
        apply BitVec.eq_of_toNat_eq; rw [hk1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · by_contra h0; apply hc; apply BitVec.eq_of_toNat_eq; rw [hk1]; simp; omega
      · show _ ≤ (R .x13 + 1#64).toNat; omega
      · show (R .x13 + 1#64).toNat + _ = _; omega
      · show Fill _ _ _ _ _ (R .x13 + 1#64).toNat; rw [hx]; exact hf'
    · exact hok.1
    all_goals
      have he : k = 1 := by have := congrArg BitVec.toNat hc; rw [hk1] at this; simp at this; omega
      subst he
      have hpost := post_of hd (by rw [← hend]; exact hf')
    · exact hpost.1
    · exact hpost.2
  have hDw : ∀ k R M, DwInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
    refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
    have hI' := hI
    obtain ⟨⟨-, -, -, hF, hS, -⟩, hal, hlo, hend, hk8, hk0, hend3, hpat, hf⟩ := hI'
    have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by omega)
    have hok := dword_ok hd hF hS hlo (by omega) (pat (regs .x11))
    have hf' := hf.dword (x := R .x14) (v := pat (regs .x11)) rfl hal hlo (by omega) hd.2.1
      (fun k hk => extractByte_pat _ hk)
    have hx : (R .x14 + 8#64).toNat = (R .x14).toNat + 8 := toNat_add_ofNat (by have := hd.2.1; omega)
    have h7 := Proof.Runtime.Alloc.and7 (R .x12)
    have hy : (R .x13 + (R .x12 &&& 7#64)).toNat = (R .x13).toNat + (R .x12).toNat % 8 := by
      rw [BitVec.toNat_add, h7]; have := hd.2.1; omega
    clear hf hF hS
    rv_introT hI
    rv_symTH hp
    · have h1 := BitVec.lt_def.1 hc
      rw [hx] at h1
      refine ih (k - 8) _ _ (by omega) ⟨⟨by abi, rfl, rfl, hok.1, hok.2, hI_18⟩,
        ?_, ?_, ?_, by omega, by omega, ?_, rfl, ?_⟩
      · change (R .x14 + 8#64).toNat % 8 = 0; omega
      · change _ ≤ (R .x14 + 8#64).toNat; omega
      · change (R .x14 + 8#64).toNat + (k - 8) = (R .x13).toNat; omega
      · change (R .x13).toNat + (R .x12).toNat % 8 = _; omega
      · change Fill _ _ _ _ _ (R .x14 + 8#64).toNat; rw [hx]; exact hf'
    · have h1 := BitVec.le_def.1 hc_1
      have h2 := BitVec.lt_def.1 hc
      rw [hx] at h1
      rw [hy] at h2
      refine hTail ((R .x12).toNat % 8) _ _ ⟨⟨by abi, rfl, rfl, hok.1, hok.2, hI_18⟩,
        ?_, by omega, ?_, ?_, ?_⟩
      · change R .x12 &&& 7#64 = _
        apply BitVec.eq_of_toNat_eq; rw [h7, BitVec.toNat_ofNat]; omega
      · change _ ≤ (R .x13).toNat; omega
      · change (R .x13).toNat + _ = _; omega
      · change Fill _ _ _ _ _ (R .x13).toNat
        rw [show (R .x13).toNat = (R .x14).toNat + 8 by omega]; exact hf'
    · exact hok.1
    all_goals
      have h1 := BitVec.le_def.1 hc_1
      have h2 := BitVec.le_def.1 hc
      rw [hx] at h1
      rw [hy] at h2
      have he : (regs .x10).toNat + (regs .x12).toNat = (R .x14).toNat + 8 := by omega
      have hpost := post_of hd (by rw [he]; exact hf')
    · exact hpost.1
    · exact hpost.2
  have hHead : ∀ k R M, HeadInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 16, ret, top⟩ :: rest, R, M⟩ := by
    refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
    have hI' := hI
    obtain ⟨hB, -, hk0, hlo, hend, h14, hal, h13, h12, h16, hf⟩ := hI'
    obtain ⟨-, -, -, hF, hS, -⟩ := hB
    have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by omega)
    have hok := byte_ok hd hF hS hlo (by omega) ((regs .x11).truncate 8)
    have hf' := hf.byte (x := R .x16) (v := (regs .x11).truncate 8) rfl hlo (by omega) hd.2.1 rfl
    have hk1 := pred_toNat hk0 (by have := hd.2.1; omega)
    have hx : (R .x16 + 1#64).toNat = (R .x16).toNat + 1 := toNat_add_ofNat (by have := hd.2.1; omega)
    have hs : (regs .x12 - R .x13).toNat = (regs .x12).toNat - (R .x13).toNat := by
      rw [BitVec.toNat_sub]; omega
    have ha := Proof.Runtime.CopyT.toNat_and_not7 (regs .x12 - R .x13)
    have hy : (R .x14 + (regs .x12 - R .x13 &&& 18446744073709551608#64)).toNat =
        (R .x14).toNat + ((regs .x12).toNat - (R .x13).toNat - ((regs .x12).toNat - (R .x13).toNat) % 8) := by
      rw [BitVec.toNat_add, ha, hs]; have := hd.2.1; omega
    clear hf hF hS
    rv_introT hI
    rv_symTH hp
    · refine ih (k - 1) _ _ (by omega) ⟨⟨by abi, rfl, rfl, hok.1, hok.2, hI_18⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, h16, ?_⟩
      · change BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k - 1)
        apply BitVec.eq_of_toNat_eq; rw [hk1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · by_contra h0; apply hc; apply BitVec.eq_of_toNat_eq; rw [hk1]; simp; omega
      · change _ ≤ (R .x16 + 1#64).toNat; omega
      · change (R .x16 + 1#64).toNat + _ = (R .x14).toNat; omega
      · change (R .x14).toNat = _ + (R .x13).toNat; omega
      · change (R .x14).toNat % 8 = 0; omega
      · change (R .x13).toNat ≤ 7; omega
      · change Fill _ _ _ _ _ (R .x16 + 1#64).toNat; rw [hx]; exact hf'
    iterate 4
      · exfalso; have := BitVec.le_def.1 hc_2; rw [hy] at this; omega
    · have he : k = 1 := by have := congrArg BitVec.toNat hc_1; rw [hk1] at this; simp at this; omega
      subst he
      refine hDw _ _ _ (dwInv_of hd ⟨by abi, rfl, rfl, hok.1, hok.2, hI_18⟩
        ?_ ?_ ?_ ?_ rfl rfl ?_)
      · change (R .x14).toNat % 8 = 0; omega
      · change _ ≤ (R .x14).toNat; omega
      · change (R .x14).toNat + (regs .x12 - R .x13).toNat = _; rw [hs]; omega
      · change 8 ≤ (regs .x12 - R .x13).toNat; rw [hs]; omega
      · change Fill _ _ _ _ _ (R .x14).toNat; rw [show (R .x14).toNat = (R .x16).toNat + 1 by omega]; exact hf'
  by_cases hn16 : (regs .x12).toNat < 16
  -- below 16 bytes: the byte loop from `dst`, or nothing
  · rv_symTH hp
    · exact fun _ _ => rfl
    · intro k hk
      have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by omega)
      have := BitVec.le_def.1 hc
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hd.2.1] at this
      omega
    · exact fun _ _ _ => rfl
    · have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by
        have := BitVec.lt_def.1 hc; rw [BitVec.toNat_add] at this; omega)
      refine hTail (regs .x12).toNat _ _
        ⟨⟨by abi, rfl, rfl, FrameW.refl _ _, hpre_4, rfl⟩, ?_, hd.1, le_refl _, rfl, Fill.refl⟩
      change regs .x12 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    all_goals exfalso; have := BitVec.le_def.1 hc_1; simp at this; omega
  -- at least 16: the bytes to a doubleword boundary, the doublewords, the bytes after them
  · have hd := dst_of hpre_7 (by rw [hpre_2]; omega) hpre_5 (by omega)
    have h13 := Proof.Runtime.CopyT.toNat_neg_and7 (regs .x10)
    have hx : (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat =
        (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 := by
      rw [BitVec.toNat_add, h13]; have := hd.2.1; omega
    have hs : (regs .x12 - (0#64 - regs .x10 &&& 7#64)).toNat =
        (regs .x12).toNat - (8 - (regs .x10).toNat % 8) % 8 := by
      rw [BitVec.toNat_sub, h13]; omega
    have ha := Proof.Runtime.CopyT.toNat_and_not7 (regs .x12 - (0#64 - regs .x10 &&& 7#64))
    rw [hs] at ha
    have hy : (regs .x10 + (0#64 - regs .x10 &&& 7#64) +
        (regs .x12 - (0#64 - regs .x10 &&& 7#64) &&& 18446744073709551608#64)).toNat =
        (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 + ((regs .x12).toNat - (8 - (regs .x10).toNat % 8) % 8
          - ((regs .x12).toNat - (8 - (regs .x10).toNat % 8) % 8) % 8) := by
      rw [BitVec.toNat_add, ha, hx]; have := hd.2.1; omega
    have h7 := Proof.Runtime.Alloc.and7 (regs .x12 - (0#64 - regs .x10 &&& 7#64))
    rw [hs] at h7
    have hz : (regs .x10 + (0#64 - regs .x10 &&& 7#64) +
        (regs .x12 - (0#64 - regs .x10 &&& 7#64) &&& 18446744073709551608#64) +
        (regs .x12 - (0#64 - regs .x10 &&& 7#64) &&& 7#64)).toNat = (regs .x10).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add, hy, h7]; have := hd.2.1; omega
    rv_symTH hp
    all_goals try (exfalso; have := BitVec.lt_def.1 hc_1; simp at this; omega)
    all_goals try (exfalso; have := BitVec.le_def.1 hc_3; rw [hy, hx] at this; omega)
    · apply hDw
      refine dwInv_of hd ⟨by abi, rfl, rfl, FrameW.refl _ _, hpre_4, rfl⟩ ?_ ?_ ?_ ?_ rfl rfl ?_
      · change (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat % 8 = 0; rw [hx]; omega
      · change _ ≤ (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat; rw [hx]; omega
      · change (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat + (regs .x12 - (0#64 - regs .x10 &&& 7#64)).toNat = _
        rw [hx, hs]; omega
      · change 8 ≤ (regs .x12 - (0#64 - regs .x10 &&& 7#64)).toNat; rw [hs]; omega
      · change Fill _ _ _ _ _ (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat
        have := BitVec.le_def.1 hc_2; rw [hx] at this
        rw [hx, show (8 - (regs .x10).toNat % 8) % 8 = 0 by omega, Nat.add_zero]; exact Fill.refl
    · have := BitVec.lt_def.1 hc; rw [hx] at this
      refine hHead ((8 - (regs .x10).toNat % 8) % 8) _ _ ⟨⟨by abi, rfl, rfl, FrameW.refl _ _, hpre_4, rfl⟩,
        ?_, by omega, ?_, ?_, ?_, ?_, ?_, rfl, by omega, ?_⟩
      · change (0#64 - regs .x10 &&& 7#64) = _
        apply BitVec.eq_of_toNat_eq; rw [h13, BitVec.toNat_ofNat]; omega
      · exact le_refl _
      · change (regs .x10).toNat + _ = (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat; rw [hx]
      · change (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat = _ + (0#64 - regs .x10 &&& 7#64).toNat
        rw [hx, h13]
      · change (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat % 8 = 0; rw [hx]; omega
      · change (0#64 - regs .x10 &&& 7#64).toNat ≤ 7; rw [h13]; omega
      · exact Fill.refl

/-- **`memset` of the faithful image meets `MemsetGH`**, at every stack. -/
theorem memset_image (env : EnvH) (need : Nat) : MemsetGH env (liftProg GenF.fns) GenF.Idx.Memset need :=
  total GenF.Memset.tmpl_eq need

/-- **`memset` of the faithful image meets the pilot's `MemsetH`**, on a heap whose end is 8-aligned. -/
theorem memsetH_image (env : EnvH) (htop : env.alloc.top % 8 = 0) (need : Nat) :
    BytecodeNew.MemsetH env (liftProg GenF.fns) GenF.Idx.Memset need :=
  memsetH_of_G htop (memset_image env need)

end Rv64mc.ProofF.Mem.Memset

/-- info: 'Rv64mc.ProofF.Mem.Memset.memset_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.Memset.memset_image

/-- info: 'Rv64mc.ProofF.Mem.Memset.memsetH_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.Memset.memsetH_image
