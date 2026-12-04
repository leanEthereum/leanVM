/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.InnerClose

  **The end of one plain step** (`InnerGoal`), as facts the executor's run leaves: the loop's temporaries
  `sp + 0x130 .. 0x190` changed (`Sc`), then element `j`'s two limbs stored at `a2 - 8`, `a2` and the index `2 (j + 1)`
  at `0x1d8` (`stI`). `inner_back` gives the loop's head at `j + 1` (`InAt`), `inner_lt` the latch (`LtAt`) after the
  last step.

  ## Main definitions

  * `Sc`, `newAt`, `stI`

  ## Main results

  * `stepAt_set`, `inner_post`, `inner_back`, `inner_lt`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Tab

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Heap (allocAt_keep' hole_free)

/-- **The loop's temporaries**: `sp + 0x130 .. sp + 0x190`. -/
def Sc (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x130 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x190

/-- **Element `j` after step `j`** of pass `k`: `cur[2j] + (cur[2j] + cur[2j + 1]) · point[k]`. -/
def newAt (mle pt : List E) (k j : Nat) : E :=
  (stepAt mle pt k j).getD (2 * j) 0 +
    ((stepAt mle pt k j).getD (2 * j) 0 + (stepAt mle pt k j).getD (2 * j + 1) 0) * pt.getD k 0

/-- **The step's last stores** from `M1`: element `j`'s limbs at `a - 8`, `a`, the index at `0x1d8`. -/
def stI (X : Ctx) (M1 : MachineState) (a w0 w1 w2 : Word) : MachineState :=
  ((M1.setMem (a + 18446744073709551608#64) w0).setMem a w1).setMem (X.sp + 472#64) w2

theorem stepAt_set (mle pt : List E) (k j : Nat) :
    stepAt mle pt k (j + 1) = (stepAt mle pt k j).set j (newAt mle pt k j) := by
  rw [stepAt_succ, Model.mleStep, Model.Scaler.mul_new]; rfl

variable {X : Ctx} {bO : Hole} {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat}
  {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link} {nN nM need : Nat} {ret : Word}

/-- **What one step keeps**: the pass at `j + 1`, the tag, the pieces, the bounds, the index, the allocator. -/
theorem inner_post (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {k j : Nat}
    {r R : Reg → Word} {M M1 : MachineState} (hI : InAt X bO k j r M) (hF : FrameW (Sc X) M M1)
    (hc : M1.code = M.code) (R2 : R .x2 = X.sp) {w0 w1 w2 : Word}
    (hw0 : w0 = (Model.limbs (newAt X.mle X.pt k j)).1) (hw1 : w1 = (Model.limbs (newAt X.mle X.pt k j)).2)
    (hw2 : w2 = BitVec.ofNat 64 (2 * (j + 1))) :
    Pass X bO k (stepAt X.mle X.pt k (j + 1)) R (stI X M1 (r .x12) w0 w1 w2) ∧
      (stI X M1 (r .x12) w0 w1 w2).getMem (X.at_ 0x50) = BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.tag ∧
      Pieces X (stI X M1 (r .x12) w0 w1 w2) (X.pt.getD k 0) ∧
      (stI X M1 (r .x12) w0 w1 w2).getMem (X.at_ 0x120) = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
      (stI X M1 (r .x12) w0 w1 w2).getMem (X.at_ 0x128) = BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) ∧
      (stI X M1 (r .x12) w0 w1 w2).getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (2 * (j + 1)) ∧
      Hp X (stI X M1 (r .x12) w0 w1 w2) (bO :: X.live) X.D := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hP, h256, hj, h50, hPc, h120, h128, -, h1d8, -, h12, hH⟩ := hI
  obtain ⟨h, hA, hhi⟩ := hH
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hlay := X.env.layout
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  rw [← he] at hroom
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have hel := hP.2.2.2.2.2.2.2.2.2
  have hk := hP.2.2.2.2.2.1
  have hSz := hP.2.2.1
  have hOb := hP.2.2.2.2.1
  have hbk := allocAt_block hA List.mem_cons_self
  have ht64 : X.env.alloc.top < 2 ^ 64 := by omega
  have hpw := pw_toNat hOb ht64
  have o6 := hOb.2.2.2.2.2
  simp only [GenF.Layouts.E.byteSize] at o6
  have hph := pow_half (n := X.n) hk
  have hle : 2 ^ (X.n - k) ≤ X.t := by rw [hSz.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlen0 : (stepAt X.mle X.pt k j).length = 2 ^ (X.n - k) := by
    rw [stepAt_length, curAt_length hSz hk.le]
  have hlen : ((stepAt X.mle X.pt k j).map Model.limbs).length = 2 ^ (X.n - k) := by rw [List.length_map, hlen0]
  have b1 : (r .x12).toNat = bO.addr + 16 * j + 8 := by
    rw [h12]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  have b0 : (r .x12 + 18446744073709551608#64).toNat = bO.addr + 16 * j := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) (by decide) (by omega), b1]; omega
  have e472 := fr_toNat (X := X) htop (o := 472) (by norm_num)
  -- what the whole step writes
  have hW : FrameW (fun a => Sc X a ∨ (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.t) ∨
      (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0)) M (stI X M1 (r .x12) w0 w1 w2) := by
    intro a ha
    have hne : ∀ w : Word, (bO.addr ≤ w.toNat ∧ w.toNat < bO.addr + 16 * X.t) → a ≠ w :=
      fun w hw e => ha (.inr (.inl (e ▸ hw)))
    unfold stI
    rw [MachineState.getMem_setMem_ne (fun e => ha (.inr (.inr (by rw [e, e472, hs]; omega)))),
      MachineState.getMem_setMem_ne (hne _ (by rw [b1]; omega)),
      MachineState.getMem_setMem_ne (hne _ (by rw [b0]; omega))]
    exact hF a fun h => ha (.inl h)
  have hWr : ∀ a, (Sc X a ∨ (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.t) ∨
      (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0)) → X.Wr a := by
    rintro a (ha | ha | ha)
    · unfold Ctx.Wr HeapW MayWriteH
      rw [hE.x2]
      unfold Sc at ha
      exact .inl ⟨by omega, by omega⟩
    · exact pw_wr hE hsl (rg_pw hOb hA List.mem_cons_self (fun c hc => List.mem_cons_of_mem _ hc) a
        (.inr (.inl ha)))
    · exact pw_wr hE hsl (.inr (.inl ha))
  have kA : ∀ o, (o < 0x130 ∨ (0x190 ≤ o ∧ o < 0x1d8) ∨ 0x1e0 ≤ o) → o < 0x260 →
      (stI X M1 (r .x12) w0 w1 w2).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho ho' =>
    hW _ fun h => by
      simp only [Sc] at h
      rw [at_toNat htop ho'] at h
      omega
  have hst : X.env.Static (stI X M1 (r .x12) w0 w1 w2) :=
    EnvH.static_frameW hS hW fun a ha => by simp only [Sc] at ha; omega
  have hcI : (stI X M1 (r .x12) w0 w1 w2).code = X.m.code := by
    unfold stI; simp only [MachineState.code_setMem]; exact hc.trans hcode
  -- the copy
  have e1 := elist_keep hel fun a h1 h2 => hF a fun hS => by
    unfold Sc at hS; rw [hlen, hpw] at h2; rw [hpw] at h1; omega
  have e2 := elist_set (idx := j) (Model.limbs (newAt X.mle X.pt k j)) e1 (by rw [hlen]; omega)
    (by rw [b0, hpw]) (by rw [b1, hpw])
  have e3 : EListAtH (stI X M1 (r .x12) w0 w1 w2) (pw bO) ((stepAt X.mle X.pt k (j + 1)).map Model.limbs) := by
    subst hw0 hw1
    rw [stepAt_set, List.map_set]
    refine elist_keep e2 fun a h1 h2 => ?_
    rw [List.length_set, hlen, hpw] at h2
    unfold stI
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e472]; omega))
  obtain ⟨hFr, hIn, -, hFix, -, -, h40, h48, h58, -⟩ := hP
  refine ⟨⟨Fr.keep hFr hW hWr (fun o h1 h3 => kA o (by omega) h3) R2 hst hcI, In.keep hE hIn hW hWr, hSz,
    Fix.keep hFix fun o ho => kA o (by omega) (by omega), hOb, hk, (kA _ (by omega) (by omega)).trans h40,
    (kA _ (by omega) (by omega)).trans h48, (kA _ (by omega) (by omega)).trans h58, e3⟩,
    (kA _ (by omega) (by omega)).trans h50, ?_, (kA _ (by omega) (by omega)).trans h120,
    (kA _ (by omega) (by omega)).trans h128, ?_, h, allocAt_keep' hA hW fun a ha => ⟨?_, fun g hg hm => ?_⟩, hhi⟩
  · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22,
      q23⟩ := hPc
    exact ⟨(kA _ (by omega) (by omega)).trans q0, (kA _ (by omega) (by omega)).trans q1,
      (kA _ (by omega) (by omega)).trans q2, (kA _ (by omega) (by omega)).trans q3,
      (kA _ (by omega) (by omega)).trans q4, (kA _ (by omega) (by omega)).trans q5,
      (kA _ (by omega) (by omega)).trans q6, (kA _ (by omega) (by omega)).trans q7,
      (kA _ (by omega) (by omega)).trans q8, (kA _ (by omega) (by omega)).trans q9,
      (kA _ (by omega) (by omega)).trans q10, (kA _ (by omega) (by omega)).trans q11,
      (kA _ (by omega) (by omega)).trans q12, (kA _ (by omega) (by omega)).trans q13,
      (kA _ (by omega) (by omega)).trans q14, (kA _ (by omega) (by omega)).trans q15,
      (kA _ (by omega) (by omega)).trans q16, (kA _ (by omega) (by omega)).trans q17,
      (kA _ (by omega) (by omega)).trans q18, (kA _ (by omega) (by omega)).trans q19,
      (kA _ (by omega) (by omega)).trans q20, (kA _ (by omega) (by omega)).trans q21,
      (kA _ (by omega) (by omega)).trans q22, (kA _ (by omega) (by omega)).trans q23⟩
  · unfold stI; exact MachineState.getMem_setMem_eq.trans hw2
  · simp only [Sc] at ha; omega
  · obtain ⟨hb1, hb2, hb3⟩ := hole_free hA.1 hg hm
    rcases ha with ha | ⟨r1', r2'⟩ | ha
    · unfold Sc at ha; omega
    · have hsz : 16 * X.t ≤ bO.size := by rw [hOb.1]; exact le_alignSize _
      exact hb3 bO List.mem_cons_self ⟨r1', by simp only [Hole.stop]; omega⟩
    · omega

/-- **The loop's head at `j + 1`**: the branch at label 945 taken. -/
theorem inner_back (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {k j : Nat}
    {r R : Reg → Word} {M M1 : MachineState} (hI : InAt X bO k j r M) (hF : FrameW (Sc X) M M1)
    (hc : M1.code = M.code) (R2 : R .x2 = X.sp) (R11 : R .x11 = r .x11 + 32#64) (R12 : R .x12 = r .x12 + 16#64)
    (R20 : R .x20 = BitVec.ofNat 64 (2 ^ (X.n - k))) {w0 w1 w2 : Word}
    (hw0 : w0 = (Model.limbs (newAt X.mle X.pt k j)).1) (hw1 : w1 = (Model.limbs (newAt X.mle X.pt k j)).2)
    (hw2 : w2 = BitVec.ofNat 64 (2 * (j + 1)))
    (hne : ¬ BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) = BitVec.ofNat 64 (2 * (j + 1))) :
    InAt X bO k (j + 1) R (stI X M1 (r .x12) w0 w1 w2) := by
  obtain ⟨hP, h50, hPc, h120, h128, h1d8, hH⟩ := inner_post he F hE hI hF hc R2 hw0 hw1 hw2
  obtain ⟨-, h256, hj, -, -, -, -, -, -, h11, h12, -⟩ := hI
  have hk := hP.2.2.2.2.2.1
  have hn := hP.2.2.1.1
  have hP2 : 2 ^ (X.n - k - 1) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hj1 : j + 1 < 2 ^ (X.n - k - 1) := by
    rcases Nat.lt_or_ge (j + 1) (2 ^ (X.n - k - 1)) with h | h
    · exact h
    · exact absurd (congrArg (BitVec.ofNat 64) (show 2 * 2 ^ (X.n - k - 1) = 2 * (j + 1) by omega)) hne
  refine ⟨hP, h256, hj1, h50, hPc, h120, h128, R20, h1d8, ?_, ?_, hH⟩
  · rw [R11, h11, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [R12, h12, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2

/-- **The latch** after the last step: the branch at label 945 not taken. -/
theorem inner_lt (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {k j : Nat}
    {r R : Reg → Word} {M M1 : MachineState} (hI : InAt X bO k j r M) (hF : FrameW (Sc X) M M1)
    (hc : M1.code = M.code) (R2 : R .x2 = X.sp) {w0 w1 w2 : Word}
    (hw0 : w0 = (Model.limbs (newAt X.mle X.pt k j)).1) (hw1 : w1 = (Model.limbs (newAt X.mle X.pt k j)).2)
    (hw2 : w2 = BitVec.ofNat 64 (2 * (j + 1)))
    (heq : BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) = BitVec.ofNat 64 (2 * (j + 1))) :
    LtAt X bO k R (stI X M1 (r .x12) w0 w1 w2) := by
  obtain ⟨hP, -, -, -, -, -, hH⟩ := inner_post he F hE hI hF hc R2 hw0 hw1 hw2
  have hj := hI.2.2.1
  have hk := hP.2.2.2.2.2.1
  have hS' := hP.2.2.1
  have hn := hS'.1
  have hP2 : 2 ^ (X.n - k - 1) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hj1 : j + 1 = 2 ^ (X.n - k - 1) := by
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  have hcl : (curAt X.mle X.pt k).length / 2 = 2 ^ (X.n - k - 1) := by
    have := curAt_length hS' (le_of_lt hk)
    have := pow_half hk
    omega
  have hcur : curAt X.mle X.pt (k + 1) = (stepAt X.mle X.pt k (j + 1)).take (j + 1) := by
    rw [curAt_succ _ _ hk, hcl, hj1]
  have hel' := elist_take hP.2.2.2.2.2.2.2.2.2 (j + 1)
  rw [← List.map_take, ← hcur] at hel'
  exact pass_lt hP hel' hH

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
