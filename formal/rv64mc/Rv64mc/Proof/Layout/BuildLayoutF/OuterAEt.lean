/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterAEt

  `extend_trusted`'s functional contract sealed at table `k`'s calls (`et_sealedF`: `EtPreF`, the total `EtPre` and
  `VP` with the blocks `bp` so far, to `EtPostF`, `SF` and `VP` with the call's blocks added), and what the run
  before each call needs: the height and the rows read from the heights' buffer and the rows' slice (`hts_at`,
  `rows_at`), `SF` and `VP` across the stores into the frame (`svp_slot`, `vp_two`), and `EtPreF` over the
  iterator's five stores (`etpreF_of`).

  ## Main definitions

  * `EtPreF`, `EtPostF`

  ## Main results

  * `et_sealedF`, `hts_at`, `rows_at`, `svp_slot`, `vp_two`, `etpreF_of`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterAExt

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SF EtPre hP hQ hC)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.SpecExtendFormT (keepF)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-- `extend_trusted`'s arguments and values at table `k`'s call `q`, the blocks `bp` so far, sealed. -/
@[irreducible] def EtPreF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (q : Bool)
    (bp : List BusBlock × List BusBlock × List BusBlock) (r : Reg → Word) (M : MachineState) : Prop :=
  EtPre env top ret regs m MT B hc hp hl k (tgt q top) (src q B k) r M ∧ VP env top regs bc rows MT B hp hl k M bp

/-- After table `k`'s call `q`, sealed: `SF`, and `VP` with the call's blocks added. -/
@[irreducible] def EtPostF (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (k : Nat) (q : Bool)
    (bp : List BusBlock × List BusBlock × List BusBlock) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  SF env top ret regs m MT B hc hp hl m' ∧ VP env top regs bc rows MT B hp hl k m' (addB q bp (blksK rows k q))

/-- **`extend_trusted`'s functional contract at table `k`'s call `q`**, from `EtPreF` to `EtPostF`. -/
theorem et_sealedF {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat} {q : Bool}
    {bp : List BusBlock × List BusBlock × List BusBlock} (hext : ExtendTrustedF.SpecF env p j needE)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needE (EtPreF env top ret regs m MT B hc hp hl bc rows k q bp)
      (EtPostF env top ret regs m MT B hc hp hl bc rows k q bp) ExtendTrustedT.OutT AbortStop := by
  have ht : tgt q top = hP top ∨ tgt q top = hQ top := by cases q <;> [exact .inl rfl; exact .inr rfl]
  have hv : src q B k = B + BitVec.ofNat 64 (80 * k + 24) ∨ src q B k = B + BitVec.ofNat 64 (80 * k + 24) + 24#64 := by
    cases q <;> [exact .inl rfl; exact .inr rfl]
  refine Isa.TContract.mono (hext (fsK q k)) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EtPreF at hcp
    obtain ⟨hE, hV⟩ := hcp
    unfold EtPre at hE
    obtain ⟨r2, r10, r11, hS, -, hk, -, -, i0, i8, i16, i24, i32⟩ := hE
    exact ⟨BuildLayoutT.et_pre hlim htop h16 hS hk ht hv rfl r10 r11 i0 i8 i16 i24 i32 r2,
      ExtendTrustedF.extraF_intro (extra_of hlim hS hk (hV.1.2.2.2.2.1 k hk) r2 r10 r11 i0 i8 i16 i24 i32)⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold EtPreF at hcp
    obtain ⟨hE, hV⟩ := hcp
    unfold EtPre at hE
    obtain ⟨r2, r10, r11, hS, hnm, hk, -, -, i0, i8, i16, i24, i32⟩ := hE
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold EtPostF
    rw [← hpre.1.1.2] at hf
    have hEx := extra_of hlim hS hk (hV.1.2.2.2.2.1 k hk) r2 r10 r11 i0 i8 i16 i24 i32
    exact ⟨BuildLayoutT.et_post hlim htop hS hnm ht r2 r10 hf hc' hst hP'.1,
      xf_post hlim hS r2 r10 r11 i16 i24 i32 hf hP' hEx.1 hV⟩

/-! ## The run before the calls -/

/-- `8 k` as the code computes it. -/
theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Table `k`'s height**, read from the heights' buffer, frozen at `tables`' return. -/
theorem hts_at {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {bp : List BusBlock × List BusBlock × List BusBlock} {k : Nat}
    (hS : SF env top ret regs m MT B hc hp hl M) (hX : XF env top regs bc rows MT B hp hl M bp)
    (hk : k < hl.toNat) :
    M.getMem (hp + BitVec.ofNat 64 k <<< 3) = BitVec.ofNat 64 ((hsOf rows).getD k 0) := by
  obtain ⟨-, hl', hH, hb, -⟩ := hX
  have hTk := hS.2.2.2.2.1.2.2.2.2.2
  have hN := (env.next MT).isLt
  have hb' : hp.toNat + 8 * hl.toNat ≤ (env.next MT).toNat := hb.resolve_left (by omega)
  rw [shl3, hTk _ (by rw [toNat_add_ofNat (by omega)]; omega), hH.2 k (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < (hsOf rows).length by omega)]

/-- **Table `k`'s announced rows**, read from the rows' slice, kept since the entry. -/
theorem rows_at {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {bp : List BusBlock × List BusBlock × List BusBlock} {k : Nat}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h2 : regs .x2 = top) (hpre : PreF env bc rows regs m)
    (hS : SF env top ret regs m MT B hc hp hl M) (hX : XF env top regs bc rows MT B hp hl M bp)
    (hk : k < hl.toNat) :
    M.getMem (regs .x13 + BitVec.ofNat 64 k <<< 3) = rows.getD k 0#64 := by
  obtain ⟨⟨-, -, -, -, ⟨-, hW⟩, hLv⟩, hfr⟩ := hpre.2
  have hW1 := hW.1
  have hl' := hX.2.1
  have hkr : k < rows.length := by have := hsOf_length rows; omega
  have hlay := env.layout
  have hF := hS.1.1
  have hnx := hF.1
  have hnM := hF.2.1
  unfold Env.Live at hLv
  unfold Spec.Transcript.InFrame at hfr
  rw [h2] at hfr
  have e : (regs .x13 + BitVec.ofNat 64 (8 * k)).toNat = (regs .x13).toNat + 8 * k := toNat_add_ofNat (by omega)
  have hkeep : M.getMem (regs .x13 + BitVec.ofNat 64 (8 * k)) = m.getMem (regs .x13 + BitVec.ofNat 64 (8 * k)) :=
    keepF hF (by omega) (.inl (by omega)) fun ho => by unfold BuildLayoutT.OutT InRange at ho; omega
  rw [shl3, hkeep, hW.2 k hkr]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr]

/-- **`SF` and `VP` across a store into the frame** above `sp + 0xa0`, off the two captured words. -/
theorem svp_slot {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat} {bp : List BusBlock × List BusBlock × List BusBlock}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word} (hc1 : 18446744073709551232 ≤ c.toNat)
    (hc2 : c.toNat ≤ 18446744073709551504) (hc3 : c.toNat ≠ 18446744073709551488)
    (hc4 : c.toNat ≠ 18446744073709551400)
    (h : SF env top ret regs m MT B hc hp hl M ∧ VP env top regs bc rows MT B hp hl k M bp) :
    SF env top ret regs m MT B hc hp hl (M.setMem (top + c) v) ∧
      VP env top regs bc rows MT B hp hl k (M.setMem (top + c) v) bp := by
  obtain ⟨hS, hX, hkl, s1, s2⟩ := h
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
  refine ⟨BuildLayoutT.SF.slot hlim hc1 hc2 hS, XF.slot hlim hc1 hS hX, hkl, ?_, ?_⟩
  · rw [get_ne (by rw [e, q1]; omega)]; exact s1
  · rw [get_ne (by rw [e, q2]; omega)]; exact s2

/-- **`SF` and `VP` after the two captured words' stores** (labels 223, 224). -/
theorem vp_two {ret top : Word} {regs : Reg → Word} {m MT M : MachineState} {B hc hp hl : Word}
    {bc : BytecodeRust} {rows : List (BitVec 64)} {k : Nat} {bp : List BusBlock × List BusBlock × List BusBlock}
    {x y : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hS : SF env top ret regs m MT B hc hp hl M)
    (hX : XF env top regs bc rows MT B hp hl M bp) (hkl : k < (hsOf rows).length)
    (hx : x = BitVec.ofNat 64 ((hsOf rows).getD k 0)) (hy : y = rows.getD k 0#64) :
    SF env top ret regs m MT B hc hp hl
        ((M.setMem (top + 18446744073709551488#64) x).setMem (top + 18446744073709551400#64) y) ∧
      VP env top regs bc rows MT B hp hl k
        ((M.setMem (top + 18446744073709551488#64) x).setMem (top + 18446744073709551400#64) y) bp := by
  have hS1 := BuildLayoutT.SF.slot hlim (c := 18446744073709551488#64) (v := x) (by decide) (by decide) hS
  refine ⟨BuildLayoutT.SF.slot hlim (by decide) (by decide) hS1,
    XF.slot hlim (by decide) hS1 (XF.slot hlim (by decide) hS hX), hkl, ?_, ?_⟩
  · have q1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
    have q2 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    rw [get_ne (by rw [q1, q2]; omega), MachineState.getMem_setMem_eq, hx]
  · rw [MachineState.getMem_setMem_eq, hy]

set_option hygiene false in
/-- `SF` and `VP` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "svps" : tactic =>
  `(tactic| repeat (refine svp_slot hlim (by decide) (by decide) (by decide) (by decide) ?_))

/-- **`EtPreF` at table `k`'s call `q`**: the iterator's five words stored at `sp + 0xd8` over a memory `M2` with
    `SF` and `VP`, the slice read from the table `a` at offset `o` (`push`: `32`, `pull`: `56`). -/
theorem etpreF_of {M2 MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl a : Word} {bc : BytecodeRust} {rows : List (BitVec 64)} {k o o8 : Nat} {q : Bool}
    {bp : List BusBlock × List BusBlock × List BusBlock} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000)
    (hSV : SF env top ret regs m MT B hc hp hl M2 ∧ VP env top regs bc rows MT B hp hl k M2 bp)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat) (hk : k < 6) (ha : a = B + BitVec.ofNat 64 (80 * k))
    (hq : (q = false ∧ o = 32) ∨ (q = true ∧ o = 56)) (ho8 : o8 = o + 8)
    (r2 : r .x2 = top + 18446744073709551072#64) (r10 : r .x10 = tgt q top)
    (r11 : r .x11 = top + 18446744073709551288#64) :
    EtPreF env top ret regs m MT B hc hp hl bc rows k q bp r
      (((((M2.setMem (top + 18446744073709551288#64) (M2.getMem (a + BitVec.ofNat 64 o))).setMem
        (top + 18446744073709551296#64) (M2.getMem (a + BitVec.ofNat 64 o) +
          (M2.getMem (a + BitVec.ofNat 64 o8) <<< 4 + M2.getMem (a + BitVec.ofNat 64 o8) <<< 3))).setMem
        (top + 18446744073709551304#64) (top + 18446744073709551488#64)).setMem
        (top + 18446744073709551312#64) (top + 18446744073709551400#64)).setMem
        (top + 18446744073709551320#64) a) := by
  unfold EtPreF
  refine ⟨BuildLayoutT.etpre_of hlim htop hSV.1 hnm hk ha ?_ ho8 r2 r10 r11, ?_⟩
  · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
  · suffices h : SF env top ret regs m MT B hc hp hl
        (((((M2.setMem (top + 18446744073709551288#64) (M2.getMem (a + BitVec.ofNat 64 o))).setMem
          (top + 18446744073709551296#64) (M2.getMem (a + BitVec.ofNat 64 o) +
            (M2.getMem (a + BitVec.ofNat 64 o8) <<< 4 + M2.getMem (a + BitVec.ofNat 64 o8) <<< 3))).setMem
          (top + 18446744073709551304#64) (top + 18446744073709551488#64)).setMem
          (top + 18446744073709551312#64) (top + 18446744073709551400#64)).setMem
          (top + 18446744073709551320#64) a) ∧
        VP env top regs bc rows MT B hp hl k
        (((((M2.setMem (top + 18446744073709551288#64) (M2.getMem (a + BitVec.ofNat 64 o))).setMem
          (top + 18446744073709551296#64) (M2.getMem (a + BitVec.ofNat 64 o) +
            (M2.getMem (a + BitVec.ofNat 64 o8) <<< 4 + M2.getMem (a + BitVec.ofNat 64 o8) <<< 3))).setMem
          (top + 18446744073709551304#64) (top + 18446744073709551488#64)).setMem
          (top + 18446744073709551312#64) (top + 18446744073709551400#64)).setMem
          (top + 18446744073709551320#64) a) bp from h.2
    svps
    exact hSV

end Rv64mc.Proof.Layout.BuildLayoutF
