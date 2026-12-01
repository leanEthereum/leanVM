/-
  Rv64mc.Proof.Bus.BusBalT.SideE5

  The push's memory (template labels 836 to 838): the `k`-th total's two words at the totals' buffer `+ 16 k` (room
  for it: `EPInv`), the length `k + 1` at `sp + 0x290`. The buffer lies at or above `NEXT` at `LInv`'s snapshot,
  which is at or above `NEXT` at the entry, so the stores are inside the function's frame (`base_fresh`); it is apart
  from every piece of the forms (`TotOk`) and above every word the claims read (`XOk`). After them `LInv (k + 1)`'s
  parts hold (`push_mem`), and the claims `ClaimsT` at the current memory, which `OInv` states.

  ## Main definitions

  * `StP`

  ## Main results

  * `push_mem`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE4

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The push's stores: the two words at `u`, the length at `sp + 0x290`. -/
abbrev StP (top : Word) (X : MachineState) (u a b v : Word) : MachineState :=
  ((X.setMem u a).setMem (u + 8#64) b).setMem (top + 18446744073709551120#64) v

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **After the push**: `BaseM`, `LFrame`, the claims, the forms and the totals (`k + 1` pushed) at `LInv`'s
    snapshot, the claims `ClaimsT` at the current memory, the size bound at `sp + 0x20`, the values' length kept
    since the iteration's start. -/
theorem push_mem {k j : Nat} {M1 M : MachineState} {t1 t2 t3 u a b : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) (hS : SlT top k M1 M t1 t2) (hX : XOk env top m j M1 M)
    (hk : k < (vecCap M (top + 18446744073709551104#64)).toNat)
    (hu : u = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4) :
    BaseM env ret top regs m (StP top M u a b (BitVec.ofNat 64 (k + 1))) ∧
      LFrame env top regs m (StP top M u a b (BitVec.ofNat 64 (k + 1))) ∧
      (∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧
        Since env m M0 (StP top M u a b (BitVec.ofNat 64 (k + 1))) ∧
        ClaimsT env M0 (top + 18446744073709550968#64) ∧
        FR (top.toNat - 648) (top.toNat - 624) M0 (StP top M u a b (BitVec.ofNat 64 (k + 1))) ∧
        Pieces env top (env.next M0) (StP top M u a b (BitVec.ofNat 64 (k + 1)))
          (vecPtr (StP top M u a b (BitVec.ofNat 64 (k + 1))) (top + 18446744073709551128#64))
          (vecLen (StP top M u a b (BitVec.ofNat 64 (k + 1))) (top + 18446744073709551128#64)).toNat (k + 1)) ∧
      ClaimsT env (StP top M u a b (BitVec.ofNat 64 (k + 1))) (top + 18446744073709550968#64) ∧
      (StP top M u a b (BitVec.ofNat 64 (k + 1))).getMem (top + 18446744073709550496#64) = 9223372036854775800#64 ∧
      (StP top M u a b (BitVec.ofNat 64 (k + 1))).getMem (top + 18446744073709550624#64) =
        M1.getMem (top + 18446744073709550624#64) := by
  obtain ⟨hB, ⟨R1, hI⟩, hK, hn, -, -, -, M0, hm0, hS0, hCl, hFc, hP⟩ := hD
  obtain ⟨-, ⟨M0', n0', k0', c0', f0', p0'⟩, -⟩ := hX
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hO := hC.tO
  have hT := hP.2.2
  have hV := hT.1
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := id hV
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  have hc0 : (vecCap M (top + 18446744073709551104#64)).toNat ≠ 0 := by omega
  obtain ⟨hp1, hpl, hp8⟩ := h3.resolve_left hc0
  unfold Env.Live at hpl
  have hW0 := (hT.2.2.2.resolve_left hc0).1
  have p0 := p0'.resolve_left hc0
  have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  set P := vecPtr M (top + 18446744073709551104#64) with hPdef
  have eu : u.toNat = P.toNat + 16 * k := by rw [hu, BitVec.toNat_add, hs]; omega
  have eu8 : (u + 8#64).toNat = u.toNat + 8 := toNat_add_ofNat (by omega)
  have e290 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
  -- the stores
  obtain ⟨b1, n1⟩ := base_fresh hO hB hlim (a := u) (v := a) (by have := hS0.1; omega) (by omega)
  obtain ⟨b2, n2⟩ := base_fresh hO b1 hlim (a := u + 8#64) (v := b) (by rw [eu8]; have := hS0.1; omega)
    (by rw [n1, eu8]; omega)
  obtain ⟨b3, n3⟩ := base_slot hO b2 hlim (a := top + 18446744073709551120#64)
    (v := BitVec.ofNat 64 (k + 1)) (by omega) (by omega)
  set Y := StP top M u a b (BitVec.ofNat 64 (k + 1)) with hY
  have hNY : env.next Y = env.next M := by rw [hY, StP, n3, n2, n1]
  have rY : ∀ x : Word, (x.toNat < u.toNat ∨ u.toNat + 16 ≤ x.toNat) → x.toNat ≠ top.toNat - 496 →
      Y.getMem x = M.getMem x := fun x h1 h2 => by
    rw [hY, StP, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hhs : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
  have fr : ∀ {lo hi : Nat}, top.toNat - 1152 ≤ lo → (hi ≤ top.toNat - 496 ∨ top.toNat - 488 ≤ lo) →
      FR lo hi M Y := fun h1 h2 x hx1 hx2 => rY x (.inr (by omega)) (by omega)
  have kF : BKeep top M Y := ⟨fr (by omega) (.inl (by omega)), fr (by omega) (.inl (by omega)),
    fr (by omega) (.inl (by omega)), fr (by omega) (.inr (by omega))⟩
  have hlow : ∀ x : Word, x.toNat < P.toNat → Y.getMem x = M.getMem x := fun x hx =>
    rY x (.inl (by omega)) (by omega)
  -- the pieces after the push
  have hkeep : ∀ c : Word, FPiece M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat c → Y.getMem c = M.getMem c := fun c hc => by
    have hlt := (hP.1.1 c hc).2
    refine rY c ?_ (by omega)
    by_contra hin
    exact tot_np hT hc0 (b := c) (by unfold InRange; rw [← hPdef]; omega) hc
  have eT16 : top + 18446744073709551104#64 + 16#64 = top + 18446744073709551120#64 := by
    rw [BitVec.add_assoc]; rfl
  have hP' := pieces_push hP hk (by rw [hNY]) hkeep (rY _ (by tn) (by tn))
    (rY _ (by rw [toNat_add_ofNat (by tn)]; tn) (by rw [toNat_add_ofNat (by tn)]; tn))
    (by rw [eT16, hY, StP, MachineState.getMem_setMem_eq]) (rY _ (by tn) (by tn))
  rw [← (forms_hdr kF hlim).1, ← (forms_hdr kF hlim).2] at hP'
  have hlim' : env.stackLimit.toNat + 1152 ≤ top.toNat := hlim
  have hn1 : (env.next M1).toNat ≤ (env.next Y).toNat := by rw [hNY]; exact hn
  refine ⟨b3, lframe_keep (linv_lframe hI) (hK.trans kF) hn1 hlim', ⟨M0, hm0,
    since_add hS0 (by rw [hNY]) (fun c hc => hlow c (by omega)), hCl,
    hFc.trans (fr (by omega) (.inl (by omega))), hP'⟩, ?_, ?_, (hK.trans kF).1 _ (by tn) (by tn)⟩
  · refine claimsT_keep c0' (by rw [hNY]; omega) (fun x h1 h2 => ?_) (fun x hx => (hlow x (by omega)).trans
      (k0' x hx))
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    rw [fr (lo := top.toNat - 648) (hi := top.toNat - 624) (by omega) (.inl (by omega)) x (by omega) (by omega)]
    exact f0' x (by omega) (by omega)
  · rw [rY _ (by tn) (by tn)]; exact hS.2.2.2.2.2.2.1

end Rv64mc.Proof.Bus.BusBalT
