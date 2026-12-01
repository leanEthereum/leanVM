/-
  Rv64mc.Proof.Bus.BusBalT.SideB8

  `add_scaled` into one of the forms (template labels 727 to 741): `forms[owner][k] += beta-weighted constant form`
  through `AddScaledFreshT`. Its precondition from `BusFormsT` and `FSep` (`self` a piece below `Nc`, apart from its
  buffer by `FSep`'s fourth conjunct) and the constant form (`other`, at or above `Nc`); after it, `DMem` again
  (`dmem_add`: `fsep_add`, `totOk_keep`, `since_add`, `BaseM` by `base_call`, what it writes being pieces, at or
  above `NEXT` at `LInv`'s snapshot and so at the entry), with the constant form kept (its heap at or above `Nc`).

  ## Main definitions

  * `FS`, `GMem`

  ## Main results

  * `dmem_add`, `fs_at`, `own_k`, `pre740`, `gmem_740`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB7

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The `Form` `s0` of the forms' `Vec<Form>` `o` in `M`. -/
abbrev FS (top : Word) (M : MachineState) (o s0 : Nat) : Word :=
  vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`DMem` across `add_scaled` into the `Form` `s0` of the `Vec<Form>` `o`**: it writes that `Form`'s header and
    buffer, pieces at or above `NEXT` at `LInv`'s snapshot. -/
theorem dmem_add {out' : Word → Prop} {k o s0 : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : DMem env ret top regs m k M1 t1 t2 t3 M) (ho : o < (vecLen M (FH top)).toNat)
    (hs : s0 < (vecLen M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * o))).toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hst : env.Static X)
    (hout : ∀ a, out' a → InRange (FS top M o s0) 24 a ∨
      InRange (vecPtr M (FS top M o s0)) (40 * (vecCap M (FS top M o s0)).toNat) a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hF' : FormT env X (FS top M o s0)) (hkf : KeptOrFresh env M X (FS top M o s0))
    (hg : Layout.AddScaledFreshT.Ghost env M (FS top M o s0) X) :
    DMem env ret top regs m k M1 t1 t2 t3 X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  simp only [FS, FH] at ho hs hout hF' hkf hg ⊢
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hFS, hBF, hTO⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hnX := hf.2.1
  have hf1 := hf.1
  have hNx := (env.next M).isLt
  have hBo : (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat +
      24 * (vecLen M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat ≤
        (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf (hBF.2 o ho).1).1 with h0 | ⟨-, h0, -⟩
    · omega
    · unfold Env.Live at h0; omega
  have eF : (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) +
      BitVec.ofNat 64 (24 * s0)).toNat =
      (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat + 24 * s0 :=
    toNat_add_ofNat (by omega)
  have hpc : ∀ a, out' a → (env.next M0).toNat ≤ a.toNat ∧ a.toNat < (env.next M).toNat := fun a ha => by
    rcases hout a ha with h | h
    · unfold InRange at h
      exact hFS.1 a (.inr (.inl ⟨o, ho, ⟨by omega, by omega⟩⟩))
    · exact hFS.1 a (.inr (.inr ⟨o, s0, ho, hs, .inl h⟩))
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hup : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a := fun a ha =>
    hk a (Tactic.le_of_toNat (by omega)) fun h => by have := hpc a h; omega
  obtain ⟨b, kk⟩ := base_call hC.tO hB hlim hf hc hst (fun a h => .inr (.inl ⟨by have := hpc a h; omega,
    by have := hpc a h; omega⟩)) hk (sponge_up hB hC.hT hup)
  have no : ∀ a : Word, (top.toNat - 1152 ≤ a.toNat ∨ a.toNat < (env.next M0).toNat) → ¬ out' a :=
    fun a ha h => by have := hpc a h; omega
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → FR a b M X := fun ha x h1 _ =>
    kk x (.inr (by omega)) (no x (.inl (by omega)))
  have kF : BKeep top M X := ⟨fr (by omega), fr (by omega), fr (by omega), fr (by omega)⟩
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  obtain ⟨hFS', hBF', hpp⟩ := fsep_add hFS hBF (by have := hS0.1; omega) ho hs hf1
    (fun c hc h1 h2 => kk c (.inl hc) fun h => (hout c h).elim h1 h2) hF' hkf hg
  have hT' := totOk_keep hTO hf1 (fun c h1 h2 => kk c (.inr (by omega)) (no c (.inl (by omega))))
    (kk _ (.inr (by omega)) (no _ (.inl (by omega)))) fun b hb => (hpp b hb).imp id fun h => h.1
  have ep := (forms_hdr kF hlim).1
  have el := (forms_hdr kF hlim).2
  refine ⟨⟨b, hI, hK.trans kF, by omega, hT1.mono hf1, hT2.mono hf1, hT3.mono hf1, M0, hm0,
    since_add hS0 hf1 (fun c hc => kk c (.inl (by have := hS0.1; omega)) (no c (.inr hc))), hCl,
    hFc.trans (fr (by omega)), ?_⟩, kk⟩
  rw [ep, el]
  exact ⟨hFS', hBF', hT'⟩

/-- **The owner's `Form` `k`** under `XMem` bounded by `W`: its header in the owner's `Vec<Form>` buffer, its 24
    bytes and its buffer below `W`, apart from each other. -/
theorem fs_at {k j W : Nat} {M1 M : MachineState} {t1 t2 t3 : Word}
    (h : XMem env ret top regs m k M1 t1 t2 t3 W M)
    (ho : (OWm top k M1 j m).toNat < (vecLen M (FH top)).toNat)
    (hkl : k < (vecLen M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat))).toNat) :
    (env.next m).toNat ≤ (FS top M (OWm top k M1 j m).toNat k).toNat ∧
      (FS top M (OWm top k M1 j m).toNat k).toNat + 24 ≤ W ∧
      ((vecCap M (FS top M (OWm top k M1 j m).toNat k)).toNat = 0 ∨
        (vecPtr M (FS top M (OWm top k M1 j m).toNat k)).toNat +
          40 * (vecCap M (FS top M (OWm top k M1 j m).toNat k)).toNat ≤ W ∧
        Layout.PairT.Apart (FS top M (OWm top k M1 j m).toNat k) 24 (vecPtr M (FS top M (OWm top k M1 j m).toNat k))
          (40 * (vecCap M (FS top M (OWm top k M1 j m).toNat k)).toNat)) := by
  obtain ⟨-, -, -, -, -, -, -, M0, -, -, -, -, -, ⟨hFS, hBF, -⟩, hb⟩ := h
  simp only [FS, FH] at ho hkl hb hFS hBF ⊢
  generalize (OWm top k M1 j m).toNat = o at ho hkl ⊢
  have hNx := (env.next M).isLt
  have hBo : (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat +
      24 * (vecLen M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat ≤
        (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf (hBF.2 o ho).1).1 with h0 | ⟨-, h0, -⟩
    · omega
    · unfold Env.Live at h0; omega
  generalize hq : vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) = q at hBo hkl ⊢
  have hel : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + 24 * (vecLen M (vecPtr M
      (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat →
      FPiece M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat b :=
    fun b h1 h2 => .inr (.inl ⟨o, ho, by rw [hq]; exact ⟨h1, h2⟩⟩)
  have e0 : (q + BitVec.ofNat 64 (24 * k)).toNat = q.toNat + 24 * k := toNat_add_ofNat (by omega)
  have e23 : (q + BitVec.ofNat 64 (24 * k + 23)).toNat = q.toNat + 24 * k + 23 := toNat_add_ofNat (by omega)
  have b0 := hb _ (hel (q + BitVec.ofNat 64 (24 * k)) (by omega) (by omega))
  have b23 := hb _ (hel (q + BitVec.ofNat 64 (24 * k + 23)) (by omega) (by omega))
  rw [e0] at b0
  rw [e23] at b23
  refine ⟨by omega, by omega, ?_⟩
  by_cases hc0 : (vecCap M (q + BitVec.ofNat 64 (24 * k))).toNat = 0
  · exact .inl hc0
  right
  have hfo : ∀ b, InRange (vecPtr M (q + BitVec.ofNat 64 (24 * k)))
      (40 * (vecCap M (q + BitVec.ofNat 64 (24 * k))).toNat) b →
      FPiece M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat b ∧
        ¬ (q.toNat ≤ b.toNat ∧ b.toNat < q.toNat + 24 * (vecLen M (vecPtr M (top + 18446744073709551128#64) +
          BitVec.ofNat 64 (24 * o))).toNat) := fun b hin => by
    have hff : FormFoot M (q + BitVec.ofNat 64 (24 * k)) b := .inl hin
    rw [← hq] at hff
    refine ⟨.inr (.inr ⟨o, k, ho, hkl, hff⟩), fun hh => ?_⟩
    have := ((hFS.2.2.2.1 o k b ho hkl hff).2 o ho)
    rw [hq] at this
    exact this hh
  have hFT := (hBF.2 o ho).2 k hkl
  rw [hq] at hFT
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hFT.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at h3
  rcases h3 with h3 | ⟨-, h3, -⟩
  · exact absurd h3 hc0
  unfold Env.Live at h3
  generalize vecPtr M (q + BitVec.ofNat 64 (24 * k)) = pb at hfo h3 ⊢
  generalize (vecCap M (q + BitVec.ofNat 64 (24 * k))).toNat = cb at hfo h3 hc0 ⊢
  have eL : (pb + BitVec.ofNat 64 (40 * cb - 1)).toNat = pb.toNat + (40 * cb - 1) := toNat_add_ofNat (by omega)
  have bL := hb _ (hfo (pb + BitVec.ofNat 64 (40 * cb - 1)) ⟨by omega, by omega⟩).1
  rw [eL] at bL
  refine ⟨by omega, ?_⟩
  unfold Layout.PairT.Apart
  by_contra hn
  by_cases hle : pb.toNat ≤ q.toNat + 24 * k
  · exact (hfo (q + BitVec.ofNat 64 (24 * k)) ⟨by omega, by omega⟩).2 ⟨by omega, by omega⟩
  · exact (hfo pb ⟨Nat.le_refl _, by omega⟩).2 ⟨by omega, by omega⟩

/-- The owner below the forms' count and `k` below its `Vec<Form>`'s length, read in `M`. -/
theorem own_k {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M) :
    (OWm top k M1 j m).toNat < (vecLen M (FH top)).toNat ∧
      k < (vecLen M (vecPtr M (FH top) + BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat))).toNat := by
  have ep := (forms_hdr hM.1.2.2.1 hlim).1
  have el := (forms_hdr hM.1.2.2.1 hlim).2
  simp only [FH] at ep el ⊢
  rw [ep, el, Runtime.VecHdrT.vecLen_eq]
  exact ⟨hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **`add_scaled`'s precondition at label 740**: `self` the owner's `Form` `k`, `other` the constant form's
    terms. -/
theorem pre740 {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    {R : Reg → Word} (h2 : R .x2 = top + 18446744073709550464#64)
    (h10 : R .x10 = FS top M (OWm top k M1 j m).toNat k) (h11 : R .x11 = vecPtr M (CC top))
    (h12 : R .x12 = vecLen M (CC top)) : Layout.AddScaledT.PreT env R M := by
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho hkl
  have hcb := cc_buf hM
  have hNc := hM.2.2.2.2.2.2.2.1
  have hFC := hM.2.2.2.2.2.2.2.2.1
  have hlc := (Layout.FormReprT.vecT_buf hFC.1).2.1
  obtain ⟨-, -, -, -, -, -, -, M0, -, -, -, -, -, ⟨-, hBF, -⟩, -⟩ := hM.1
  unfold Layout.AddScaledT.PreT
  rw [h2, h10, h11, h12]
  refine ⟨(hBF.2 _ ho).2 k hkl, ⟨.inl (by omega), by omega⟩, (Layout.FormReprT.vecT_buf hFC.1).1, hFC.2,
    g3.imp id fun h => h.2, ?_⟩
  by_cases hL : (vecLen M (CC top)).toNat = 0
  · exact .inl hL
  · rcases hcb with h0 | h0
    · omega
    · exact .inr ⟨.inr (by omega), g3.imp id fun h => .inr (by omega)⟩

/-- **The block's memory after label 740**: `BMem`, and the constant form a `Form`. -/
def GMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (M : MachineState) : Prop :=
  BMem env ret top regs m k M1 t1 t2 t3 cnt j M ∧ FormT env M (CC top)

/-- **After `add_scaled` into the owner's `Form` `k`**: `GMem`, the constant form's header kept. -/
theorem gmem_740 {out' : Word → Prop} {k j Nc : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hC : Ctx env top regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hst : env.Static X)
    (hout : ∀ a, out' a → InRange (FS top M (OWm top k M1 j m).toNat k) 24 a ∨
      InRange (vecPtr M (FS top M (OWm top k M1 j m).toNat k))
        (40 * (vecCap M (FS top M (OWm top k M1 j m).toNat k)).toNat) a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hF' : FormT env X (FS top M (OWm top k M1 j m).toNat k))
    (hkf : KeptOrFresh env M X (FS top M (OWm top k M1 j m).toNat k))
    (hg : Layout.AddScaledFreshT.Ghost env M (FS top M (OWm top k M1 j m).toNat k) X) :
    GMem env ret top regs m k M1 t1 t2 t3 cnt j X ∧ vecPtr X (CC top) = vecPtr M (CC top) ∧
      vecLen X (CC top) = vecLen M (CC top) := by
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨ho, hkl⟩ := own_k hlim hM
  obtain ⟨-, g2, g3⟩ := fs_at hM.1 ho hkl
  have hcb := cc_buf hM
  obtain ⟨hX, hS, hL, hj, hc1, hc2, hn0, hNc, hFC, -, -, -, -⟩ := hM
  have hnM := hX.1.1.1.2.1
  have hlc := (Layout.FormReprT.vecT_buf hFC.1).2.1
  have hpc : ∀ a, out' a → a.toNat < Nc := fun a h => by
    rcases hout a h with h | h <;> unfold InRange at h
    · omega
    · rcases g3 with h0 | h0
      · omega
      · omega
  obtain ⟨hD, kk⟩ := dmem_add hC hlim (xmem_dmem hX).1 ho hkl hf hc hst hout hk hF' hkf hg
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have kx : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → X.getMem x = M.getMem x :=
    fun x h1 => kk x (.inr h1) fun h => by have := hpc x h; omega
  have frd : FRD top M X := by
    constructor
    · intro x h1 _
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
    · intro x h1 _
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
  have hh : ∀ b : Word, (CC top).toNat ≤ b.toNat → b.toNat < (CC top).toNat + 24 → X.getMem b = M.getMem b :=
    fun b h1 _ => kx b (by omega)
  obtain ⟨ep, el, -⟩ := hdr3 (by omega) hh
  refine ⟨⟨⟨hD, slT_keep (by omega) frd hS, slL_keep (by omega) frd hL, hj, hc1, hc2⟩,
    hFC.keep hf.1 hh fun b h1 h2 => kk b (.inl (by
      rcases hFC.foot with h0 | ⟨-, h0, -⟩
      · omega
      · omega)) fun h => by
        have := hpc b h
        rcases hcb with h0 | h0
        · omega
        · omega⟩, ep, el⟩

end Rv64mc.Proof.Bus.BusBalT
