/-
  Rv64mc.Proof.Bus.BusBalBC.ADefs

  What part A of `verify_bus_balance`'s fourth no-abort proof carries besides the old part A's invariants: the first
  `n` claims in the claims' buffer (`ClP`: column `j`, point length `clLog`, `KeepJ` by `keepJ_ClP`), the claim
  closure's result in its temporary at `sp + 0x2c8` (`ClT`); a claim's words copied byte by byte (`word_copy`,
  `claimV_copy`); and `try_map`'s and the claim closure's calls sealed with their results' column and point length
  words (`tm_sealedC`, `cc_sealedC`).

  ## Main definitions

  * `ClP`, `ClT`, `TmPostC`, `CcPostC`

  ## Main results

  * `clLog_ne3`, `clLog_3`, `keepJ_ClP`, `word_copy`, `claimV_copy`, `claimsT_buf`, `clP_grown`, `clT_of`, `clT_keep`,
    `tm_sealedC`, `cc_sealedC`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PAWrC

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalT (Ctx FR ClaimsT slot_post frs TmPre TmPost CcPre CcPost)

/-! ## The claims written so far -/

/-- **The first `n` claims** in the claims' buffer (header `sp + 0x1f8`): at most the length, the buffer's `48 n`
    bytes not wrapping, claim `j` of column `j` and point length `clLog` of the entry's `Layout` at `la`. -/
def ClP (m : MachineState) (la top : Word) (n : Nat) (M : MachineState) : Prop :=
  n ≤ (vecLen M (clH top)).toNat ∧ (vecPtr M (clH top)).toNat + 48 * n < 2 ^ 64 ∧
    ∀ j, j < n → ClaimV M (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j)) j (clLog m la j)

/-- **Claim `j` in the closure's temporary** at `sp + 0x2c8`. -/
def ClT (m : MachineState) (la top : Word) (j : Nat) (M : MachineState) : Prop :=
  ClaimV M (top + 18446744073709551176#64) j (clLog m la j)

theorem clLog_ne3 {m : MachineState} {la : Word} {j : Nat} (hj : j ≠ 3) :
    clLog m la j = m.getMem (la + 152#64) := by
  unfold clLog
  split
  · exact absurd ‹j = 3› hj
  · rfl

theorem clLog_3 {m : MachineState} {la : Word} : clLog m la 3 = m.getMem (la + 160#64) := rfl

/-- **`ClP` reads only the claims' words.** -/
theorem keepJ_ClP {m : MachineState} {la top : Word} {n : Nat} (ht : 1152 ≤ top.toNat) :
    KeepJ top (ClP m la top n) := by
  intro M M' ⟨hl, hb, hc⟩ hk
  have e : ∀ c, c < 24 → (clH top + BitVec.ofNat 64 c).toNat = (clH top).toNat + c := fun c hc => by
    rw [toNat_add_ofNat (by rw [clH_toNat ht]; omega)]
  have hh : ∀ c, c < 24 → M'.getMem (clH top + BitVec.ofNat 64 c) = M.getMem (clH top + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (.inl ⟨by rw [e c hc]; omega, by rw [e c hc]; omega⟩)
  have hp : vecPtr M' (clH top) = vecPtr M (clH top) := hh 8 (by omega)
  have hn : vecLen M' (clH top) = vecLen M (clH top) := hh 16 (by omega)
  refine ⟨by rw [hn]; exact hl, by rw [hp]; exact hb, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hc j hj
  have hb' : ∀ d, d < 48 → (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d).toNat =
      (vecPtr M (clH top)).toNat + 48 * j + d := fun d hd => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ d, d < 48 → M'.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) =
      M.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) := fun d hd =>
    hk _ (.inr ⟨by rw [hb' d hd]; omega, by rw [hb' d hd]; omega⟩)
  unfold ClaimV
  rw [hp]
  exact ⟨(hw 24 (by omega)).trans h1, (hw 16 (by omega)).trans h2⟩

/-! ## Words copied byte by byte -/

/-- **An aligned word copied** with `n` bytes from `s` to `d`. -/
theorem word_copy {X Y : MachineState} {d s : Word} {n o : Nat}
    (hb : ∀ k, k < n → Y.getByte (d + BitVec.ofNat 64 k) = X.getByte (s + BitVec.ofNat 64 k))
    (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (ho : o + 8 ≤ n) (ho8 : o % 8 = 0)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64) :
    Y.getMem (d + BitVec.ofNat 64 o) = X.getMem (s + BitVec.ofNat 64 o) := by
  have e1 : ∀ a : Word, ∀ k, a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (o + k) :=
    fun a k => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [e1 d k, e1 s k]; exact hb _ (by omega)

/-- **A claim's words copied** with `n` bytes from `s` to `d`, claim `i` within them. -/
theorem claimV_copy {X Y : MachineState} {d s v : Word} {n i j : Nat}
    (hb : ∀ k, k < n → Y.getByte (d + BitVec.ofNat 64 k) = X.getByte (s + BitVec.ofNat 64 k))
    (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (hi : 48 * i + 48 ≤ n)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64)
    (h : ClaimV X (s + BitVec.ofNat 64 (48 * i)) j v) : ClaimV Y (d + BitVec.ofNat 64 (48 * i)) j v := by
  have e : ∀ a : Word, ∀ c, a + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (48 * i + c) :=
    fun a c => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [e d 24, word_copy hb hd hs (by omega) (by omega) hdn hsn, ← e s 24]; exact h1
  · rw [e d 16, word_copy hb hd hs (by omega) (by omega) hdn hsn, ← e s 16]; exact h2

/-- **A nonempty claims' buffer** aligned and below `NEXT`. -/
theorem claimsT_buf {env : Env} {X : MachineState} {a : Word} (h : ClaimsT env X a) (hn : (vecLen X a).toNat ≠ 0) :
    (vecPtr X a).toNat % 8 = 0 ∧ (vecPtr X a).toNat + 48 * (vecLen X a).toNat ≤ (env.next X).toNat := by
  obtain ⟨⟨-, ⟨-, -, hb, -⟩, hle⟩, -⟩ := h
  have ec : X.getMem (rvCapAt a) = vecCap X a := by
    rw [Runtime.VecHdrT.vecCap_eq]; simp only [rvCapAt, Layouts.RawVecInner.cap]
    exact congrArg _ (BitVec.add_zero _)
  have ep : X.getMem (rvPtrAt a) = vecPtr X a := rfl
  rw [ec, ep] at hb
  rcases hb with hc | ⟨-, hL, hal⟩
  · omega
  · unfold Env.Live at hL
    have := Nat.mul_le_mul_left 48 hle
    exact ⟨hal, by omega⟩

/-- **`ClP` across a grow** of the claims' buffer, its bytes copied, the length kept. -/
theorem clP_grown {env : Env} {m X Y : MachineState} {la top : Word} {n need : Nat} (h : ClP m la top n X)
    (hcap : n ≤ (X.getMem (rvCapAt (clH top))).toNat) (hG : Grown env X Y (clH top) need 48)
    (hd : (vecPtr Y (clH top)).toNat % 8 = 0) (hs : (vecPtr X (clH top)).toNat % 8 = 0)
    (hdn : (vecPtr Y (clH top)).toNat + 48 * n < 2 ^ 64) (hlen : vecLen Y (clH top) = vecLen X (clH top)) :
    ClP m la top n Y := by
  obtain ⟨hl, hb, hc⟩ := h
  obtain ⟨-, -, hG⟩ := hG
  rw [Runtime.GrowAmortized.rvPtrAt_eq] at hG
  have hby : ∀ k, k < 48 * n → Y.getByte (vecPtr Y (clH top) + BitVec.ofNat 64 k) =
      X.getByte (vecPtr X (clH top) + BitVec.ofNat 64 k) := fun k hk => by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hG k (by have := Nat.mul_le_mul_right 48 hcap; omega)
  refine ⟨by rw [hlen]; exact hl, hdn, fun j hj => ?_⟩
  exact claimV_copy hby hd hs (by omega) (by omega) (by omega) (hc j hj)

theorem clT_of {m M : MachineState} {la top : Word} {j : Nat}
    (h1 : M.getMem (top + 18446744073709551176#64 + 24#64) = BitVec.ofNat 64 j)
    (h2 : M.getMem (top + 18446744073709551176#64 + 16#64) = clLog m la j) : ClT m la top j M := ⟨h1, h2⟩

/-- **`ClT` kept** by the temporary's words. -/
theorem clT_keep {m X Y : MachineState} {la top : Word} {j : Nat} (h : ClT m la top j X) (ht : 1152 ≤ top.toNat)
    (hf : FR (top.toNat - 424) (top.toNat - 408) X Y) : ClT m la top j Y := by
  obtain ⟨h1, h2⟩ := h
  have e0 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by
    have := top.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e : ∀ c, c < 32 → (top + 18446744073709551176#64 + BitVec.ofNat 64 c).toNat = top.toNat - 440 + c :=
    fun c hc => by rw [toNat_add_ofNat (by rw [e0]; omega), e0]
  exact ⟨(hf _ (by rw [e 24 (by omega)]; omega) (by rw [e 24 (by omega)]; omega)).trans h1,
    (hf _ (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega)).trans h2⟩

/-! ## The calls writing claims, with their words -/

/-- After `try_map` with no abort, sealed: `TmPostB`, and both claims' column `j` and point length the closure's
    point's length word `L`. -/
@[irreducible] def TmPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TmPostB env ret top regs m r M' r' m' ∧ ∃ L, M'.getMem (r .x11 + 16#64) = L ∧
    ∀ j, j < 2 → ClaimV m' (r .x10 + BitVec.ofNat 64 (48 * j)) j L

/-- **`try_map`'s contract with no abort at its call, with the claims' words**, from `TmPreB` to `TmPostC`. -/
theorem tm_sealedC {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {p : Lprog (Op Reg) Reg}
    {j needT : Nat} (htm : TmW env p j needT) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needT (TmPreB env ret top regs m) (TmPostC env ret top regs m)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) := by
  have hO := hC.tO
  refine Isa.TContract.mono htm (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TmPreB at hcp
    obtain ⟨htp, h1, hfit⟩ := hcp
    unfold TmPre at htp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, ca⟩, hb, ⟨v1, v2, -⟩, hv, hB⟩ := htp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 96) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) c1 (by omega)
    obtain ⟨-, hoV, -, -⟩ := frs hO hB hlim htop (a := M'.getMem (r .x11 + 24#64)) (n := 24) v1 (by omega)
    refine ⟨?_, h1, hfit⟩
    unfold TryMapT.PreT TryMapT.ClosureT
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, ca, hoC, hb, hv, hoV⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TmPreB at hcp
    obtain ⟨htp, -, -⟩ := hcp
    unfold TmPre at htp
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := htp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TmPostC TmPostB TmPost
    obtain ⟨hPT, hN⟩ := hP
    unfold TryMapT.PostT TryMapT.ClaimT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 96) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      unfold InRange at h; have := hS.1; have := hS.2.1; simp only [Layouts.ColumnClaim.byteSize] at h; omega
    refine ⟨⟨⟨b, k1, k2, hPT.1.1, hPT.2.1⟩, hk, hN, ht⟩, _, rfl, fun j hj => ?_⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have e0 : r .x10 + BitVec.ofNat 64 (48 * 0) = r .x10 := by simp
      rw [e0]; exact ⟨hPT.1.2.2.2, hPT.1.2.1⟩
    · exact ⟨hPT.2.2.2.2, hPT.2.2.1⟩

/-- After the claim closure with no abort, sealed: `CcPostB`, and the result's column the closure's `x11` and point
    length its `x13`. -/
@[irreducible] def CcPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPostB env ret top regs m r M' r' m' ∧ m'.getMem (r .x10 + 24#64) = r .x11 ∧ m'.getMem (r .x10 + 16#64) = r .x13

/-- **The claim closure's contract with no abort at its calls, with its result's words**, from `CcPreB` to
    `CcPostC`. -/
theorem cc_sealedC {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {p : Lprog (Op Reg) Reg}
    {j needC : Nat} (hcc : CcW env p j needC) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CcPreB env ret top regs m) (CcPostC env ret top regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) := by
  have hO := hC.tO
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreB at hcp
    obtain ⟨hcp', hfit⟩ := hcp
    unfold CcPre at hcp'
    obtain ⟨e2, ⟨l1, l2, al⟩, hb, hB⟩ := hcp'
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 48) l1 (by omega)
    refine ⟨?_, hfit⟩
    unfold ColumnClaimT.ClaimPreT
    rw [e2]
    exact ⟨hoS, hwS, al, hb⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreB at hcp
    obtain ⟨hcp', -⟩ := hcp
    unfold CcPre at hcp'
    obtain ⟨e2, hS, -, hB⟩ := hcp'
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostC CcPostB CcPost
    obtain ⟨hPT, hN⟩ := hP
    unfold ColumnClaimT.ClaimPostT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 48) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      unfold InRange at h; have := hS.1; have := hS.2.1; simp only [Layouts.ColumnClaim.byteSize] at h; omega
    exact ⟨⟨⟨b, k1, k2, hPT.1⟩, hk, hN, ht⟩, hPT.2.2.2.1, hPT.2.1⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.tm_sealedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.tm_sealedC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.cc_sealedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.cc_sealedC
