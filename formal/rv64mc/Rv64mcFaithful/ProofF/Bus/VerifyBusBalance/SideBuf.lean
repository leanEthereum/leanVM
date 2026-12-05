/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideBuf

  **Part B36's frees** (wave B2), labels 3278 to 3312: the block's form dropped, each monomial's buffer and then the
  terms' buffer freed (each skipped at capacity `0`); to label 2886 with nothing left of the form to free.

  ## Main results

  * `shl_sum`: the terms' byte count `40 n` as the code computes it
  * `Vx.b36_buf`: the terms' buffer freed, labels 3299 to 3312
  * `Vx.b36_drop`: the form dropped, labels 3278 to 3312
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideDrop

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.VerifyBusBalance.Bf (Core)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- `n << 5 + n << 3`, the terms' byte count. -/
theorem shl_sum {n : Nat} (hn : 40 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 5 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (40 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n < 2 ^ 64 := by omega
  have h5 : n * 2 ^ 5 < 2 ^ 64 := by omega
  have h3 : n * 2 ^ 3 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 16384 in
/-- **Labels 3299 to 3312**: from `Core` with the terms' buffer `buf` (capacity `capF` at `sp + 0x520`, pointer in
`x23`) alone left to free; the buffer freed, to label 2886 with nothing left to free, the frame words and `PR`
kept. -/
theorem Vx.b36_buf (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {Xb : Nat} {a c : Word × Word} {pr : E} {M1 : MachineState} {P : Word} {capF : Nat} {buf : List Hole}
    (hB : BufH P (40 * capF) buf) (hPc : P.toNat + 40 * capF < 2 ^ 64)
    (h520 : M1.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 capF)
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hc1 : caps.length ≤ fj.length)
    (hc2 : ∀ i (hi : i < caps.length) (hi' : i < fj.length), caps[i].length ≤ fj[i].length)
    (hk : ∀ live' regs' M', Core env l bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1
        k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      PR a c pr regs' → Run p i Q ret top rest m0 5772 regs' M')
    (hC : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt buf B tb fp0 fp1 k ts S fj caps Xb)
    (fw : ∀ c, c < 0x5d0 → m.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c))
    (r23 : regs .x23 = P) (hPR : PR a c pr regs) :
    Run p i Q ret top rest m0 6598 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have hae := V.hae
  have hw : WindowsH env top m := V.win.after hcd
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have hcF : capF < 2 ^ 64 := by omega
  have e520 : spOf R0 + 0x520#64 = top + 18446744073709551440#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have m520 : m.getMem (top + 18446744073709551440#64) = BitVec.ofNat 64 capF := by
    rw [← e520, fw 0x520 (by decide), h520]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 ∧
      regs .x23 = P :=
    ⟨hC.fr.sp.trans V.sp_eq, hC.sd.alloc.1.trans hAW, hC.sd.alloc.2.trans hAW8, r23⟩
  by_cases hz : capF = 0
  · subst hz
    have hb0 : buf = [] := BufH.zero (by simpa using hB)
    subst hb0
    rv_introT hR
    rv_symTH hp stop [5772] with [hL]
    · exact hk _ _ _ (core_regs hC ((Tactic.rf_get_x2 ..).trans hR_1.symm) ((Tactic.rf_get_x26 ..).trans hR_2.symm)
        ((Tactic.rf_get_x27 ..).trans hR_3.symm)) fw (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x20 ..)) hcd
    · exact absurd m520 hc
  · have hbq : buf = [⟨P.toNat, alignSize (40 * capF)⟩] := by
      rcases hB with ⟨h', -⟩ | ⟨-, x, hx, hx1, hx2⟩
      · omega
      · cases x; simp only at hx1 hx2; rw [hx, hx1, hx2]
    subst hbq
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hC.budget
    have hb : (⟨P.toNat, alignSize (40 * capF)⟩ : Hole) ∈ live :=
      hC.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    have hsz : ((BitVec.ofNat 64 capF <<< 5) + (BitVec.ofNat 64 capF <<< 3)).toNat = 40 * capF := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcF]
      omega
    have hne : BitVec.ofNat 64 capF ≠ 0#64 := fun e => hz (by
      have := congrArg BitVec.toNat e; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcF] at this)
    rv_introT hR
    rv_symTH hp stop [5772] with [hL, hnD] using [hgD]
    · exact absurd (m520.symm.trans hc) hne
    · exact V.static hC.fr.frame
    · rw [m520, hsz]
    · rfl
    have hf1 : FrameW (StepW env (live.erase ⟨P.toNat, alignSize (40 * capF)⟩) (spOf R0)) m m1 := by
      rw [V.sp_eq]; exact hret1_14
    exact hk _ _ _ (Vx.core_free V hC hA hτg hτ hd hf1 hAW.symm hret1_18 hk3 htv hsl hc1 hc2
      (by simp only [Tactic.rf_get_x2, V.sp_eq])
      (by simp only [Tactic.rf_get_x26, hR_2]) (by simp only [Tactic.rf_get_x27, hR_3]))
      (fun c hc => (Vx.free_kf V hf1 hAW.symm hc).trans (fw c hc))
      (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..))
      (MachineState.code_setMem.trans (hret1_19.trans hcd))


set_option maxRecDepth 16384 in
/-- **Labels 3278 to 3312**: from `Core` over the block's form `f` at `sp + 0x520` (its blocks `bfb` all left to
free), its length in `x10` and its buffer in `x23`; the monomials' buffers freed (`Vx.b36_loop`), then the terms'
(`Vx.b36_buf`), to label 2886 with nothing left to free, the frame words and `PR` kept. -/
theorem Vx.b36_drop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {Xb : Nat} {a c : Word × Word} {pr : E} {f : Form}
    (hF : Layout.FormEval.FormAtH m (spOf R0 + 0x520#64) f bfb)
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hc1 : caps.length ≤ fj.length)
    (hc2 : ∀ i (hi : i < caps.length) (hi' : i < fj.length), caps[i].length ≤ fj[i].length)
    (hk : ∀ live' regs' M', Core env l bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1
        k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      PR a c pr regs' → Run p i Q ret top rest m0 5772 regs' M')
    (hC : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj caps Xb)
    (r10 : regs .x10 = m.getMem (spOf R0 + 0x530#64)) (r23 : regs .x23 = m.getMem (spOf R0 + 0x528#64))
    (hPR : PR a c pr regs) :
    Run p i Q ret top rest m0 6556 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  unfold Layout.FormEval.FormAtH VecAtH at hF
  obtain ⟨cap, P, buf, ebs, hcap, hptr, hlen, hle, -, hPc, hB, hel, hT, rfl⟩ := hF
  have a0 : spOf R0 + 0x520#64 + BitVec.ofNat 64 GenF.Layouts.Form.terms + BitVec.ofNat 64 GenF.Layouts.Vec.cap =
      spOf R0 + 0x520#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have a8 : spOf R0 + 0x520#64 + BitVec.ofNat 64 GenF.Layouts.Form.terms + BitVec.ofNat 64 GenF.Layouts.Vec.ptr =
      spOf R0 + 0x528#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have a16 : spOf R0 + 0x520#64 + BitVec.ofNat 64 GenF.Layouts.Form.terms + BitVec.ofNat 64 GenF.Layouts.Vec.len =
      spOf R0 + 0x530#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [a0] at hcap
  rw [a8] at hptr
  rw [a16] at hlen
  have hPc' : P.toNat + 40 * cap < 2 ^ 64 := hPc
  have hcap' : ebs.length ≤ cap := by rw [hel]; exact hle
  have hn40 : 40 * ebs.length < 2 ^ 64 := by omega
  have hT' : ∀ q (hq : q < ebs.length), ∃ cq w, m.getMem (P + BitVec.ofNat 64 (40 * q)) = BitVec.ofNat 64 cq ∧
      m.getMem (P + BitVec.ofNat 64 (40 * q) + 8#64) = w ∧ cq < 2 ^ 64 ∧ w.toNat + 8 * cq < 2 ^ 64 ∧
      BufH w (8 * cq) ebs[q] := fun q hq => term_hdr (hT q (by omega) hq)
  have hbuf : ∀ live' regs' M', Core env l bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt buf B tb
      fp0 fp1 k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      regs' .x23 = P → PR a c pr regs' → Run p i Q ret top rest m0 6598 regs' M' :=
    fun _ _ _ hC' fw' r23' hPR' => Vx.b36_buf V hDe hnD hB hPc hcap hk3 htv hsl hc1 hc2 hk hC' fw' r23' hPR'
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 ∧
      regs .x10 = BitVec.ofNat 64 ebs.length ∧ regs .x23 = P :=
    ⟨hC.fr.sp.trans V.sp_eq, hC.sd.alloc.1.trans hAW, hC.sd.alloc.2.trans hAW8, by rw [r10, hlen, hel],
      r23.trans hptr⟩
  rw [show buf ++ ebs.flatten = buf ++ (ebs.drop 0).flatten by rw [List.drop_zero]] at hC
  rv_introT hR
  rv_symTH hp stop [6574, 6598] with [hL]
  · have h0 : ebs.length = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    obtain rfl := List.eq_nil_of_length_eq_zero h0
    simp only [List.drop_nil, List.flatten_nil, List.append_nil] at hC
    exact hbuf _ _ _ (core_regs hC ((Tactic.rf_get_x2 ..).trans hR_1.symm) ((Tactic.rf_get_x26 ..).trans hR_2.symm)
      ((Tactic.rf_get_x27 ..).trans hR_3.symm)) (fun _ _ => rfl)
      (Tactic.rf_get_x23 ..)
      (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..)) hcd
  · have hn0 : 0 < ebs.length := Nat.pos_of_ne_zero fun h0 => hc (by rw [h0])
    exact Vx.b36_loop V hDe hnD hT' hB hcap' hPc' hk3 htv hsl hc1 hc2 hbuf ebs.length 0 _ _ _ (Nat.sub_zero _) hn0
      (core_regs hC ((Tactic.rf_get_x2 ..).trans hR_1.symm) ((Tactic.rf_get_x26 ..).trans hR_2.symm)
        ((Tactic.rf_get_x27 ..).trans hR_3.symm))
      (fun _ _ => rfl) (fun _ _ _ => rfl) ((Tactic.rf_get_x9 ..).trans (by rw [Nat.mul_zero, BitVec.add_zero]))
      ((Tactic.rf_get_x19 ..).trans (by rw [shl_sum hn40]))
      (Tactic.rf_get_x23 ..)
      (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..)) hcd

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
