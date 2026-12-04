/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Exit

  **`bytecode`'s exit** (labels 362 to 389): the concatenation's buffer freed (its capacity `n + 1`, read at
  `sp + 16`), the registers restored, the return; the contract's postcondition and frame from `SC` and the heap's state
  with nothing left to free; `tail`, from `SC` at pc 520 to the method's post.

  ## Main results

  * `SC.split`, `frameC`, `postC`, `bufFree`, `exitC`, `tail`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.PostConcat

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen formOk)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {q : Nat} {cp : Word} {cbs sbs : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **`SC`'s blocks against the entry's**: once the drops' blocks are freed, the blocks in use are the new buffers
and the entry's unowned ones, distinct; the latter survive the drops. -/
theorem SC.split (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) :
    ∃ bufs bs, FlushesAtH M (R0 .x10)
      (Model.FlushesRust.bytecode f 0 (R0 .x11).toNat (R0 .x12).toNat operands) bs ∧ bs.Perm (bufs ++ ebs) ∧
      (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧ lv.Nodup ∧
      (∀ c, c ∈ lv.diff (ownC M top q cp operands.length) ↔ c ∈ bufs ∨ c ∈ live.diff own) ∧
      (bufs ++ live.diff own).Nodup ∧
      ∀ b ∈ live, b ∉ own → b ∈ lv ∧ b ∉ ownC M top q cp operands.length := by
  obtain ⟨bufs, bs, hF, hbs, hbo, hlv, hp⟩ := hS.blk
  have hn := hp.nodup_iff.1 hlv
  obtain ⟨-, hn2, hd1⟩ := List.nodup_append.1 hn
  obtain ⟨-, -, hd2⟩ := List.nodup_append.1 hn2
  have hmem : ∀ c, c ∈ lv ↔ c ∈ bufs ∨ c ∈ ownC M top q cp operands.length ∨ c ∈ live.diff own := fun c => by
    rw [hp.mem_iff, List.mem_append, List.mem_append]
  refine ⟨bufs, bs, hF, hbs, hbo, hlv, fun c => ?_, ?_, fun b hb hbo' => ?_⟩
  · rw [hlv.mem_sdiff_iff, hmem]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact .inl h
      · exact absurd h hn
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl h, fun h' => hd1 c h c (List.mem_append_left _ h') rfl⟩
      · exact ⟨.inr (.inr h), fun h' => hd2 c h' c h rfl⟩
  · refine List.nodup_append.2 ⟨(List.nodup_append.1 hn).1, (List.nodup_append.1 hn2).2.1, fun a ha b hb => ?_⟩
    exact hd1 a ha b (List.mem_append_right _ hb)
  · have h := List.mem_diff_of_mem hb hbo'
    exact ⟨(hmem b).2 (.inr (.inr h)), fun h' => hd2 b h' b h rfl⟩

/-- **The contract's frame**: `SC`'s, then the drops' (`Wr` below `sp`, the freed blocks). -/
theorem frameC (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) {M' : MachineState}
    (hF : FrameW (Wr env (spOf top) lv (ownC M top q cp operands.length)) M M') :
    FrameW (HeapW env live own FlushesOut R0 m0) m0 M' := fun a ha => by
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, hkl⟩ := hS.split
  rw [hF a fun hw => ha ?_]
  · exact hS.frame a ha
  unfold Wr MayWriteH at hw
  unfold HeapW MayWriteH
  rw [F.hsp]
  rcases hw with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, (hkl b hb hbo).1, (hkl b hb hbo).2, hm⟩⟩))

/-- **The contract's heap postcondition**: from the heap's state with nothing left to free, every word at and
above `sp` kept. -/
theorem postC (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) {M' : MachineState}
    (hH : HS env lv (ownC M top q cp operands.length) M M' [] (lv.diff (ownC M top q cp operands.length)))
    (hge : ∀ a : Word, spOf top ≤ a → M'.getMem a = M.getMem a) :
    HeapPost env.alloc live own τ (PF f operands R0)
      (FlushesPost (Model.FlushesRust.bytecode f 0 (R0 .x11).toNat (R0 .x12).toNat operands) ebs live own R0 M')
      M' := by
  obtain ⟨h', lv', hat', -, -, hd, -, hkp⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  obtain ⟨-, -, ⟨hHdr, -, hKept⟩, -⟩ := F.pre
  obtain ⟨_, hat0, -, -⟩ := F.hheap
  have hlive := Rv64mc.ProofF.Heap.canon_nodup hat0.1.2.2.1
  obtain ⟨bufs, bs, hFA, hbs, hbo, hlv, hm, hnd, hkl⟩ := hS.split
  have hm' : ∀ c, c ∈ lv.diff (ownC M top q cp operands.length) ↔
      c ∈ lv ∧ c ∉ ownC M top q cp operands.length := fun c => hlv.mem_sdiff_iff
  have hkw : ∀ b ∈ lv.diff (ownC M top q cp operands.length), ∀ x : Word,
      b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ (M'.getMem x ≠ M.getMem x) := fun b hb x h1 h2 =>
    not_not.2 (hkp b hb x (by simp only [Hole.Mem, Hole.stop]; omega))
  refine ⟨h', _, hat', ⟨fun b hb hbo' => (hm' b).2 (hkl b hb hbo'),
    fun b hb hbl' => hS.stops b ((hm' b).1 hb).1 hbl'⟩, bufs, bs, ?_, hbs, ?_, hbo⟩
  · refine Memory.flushes_keep (W := fun x => M'.getMem x ≠ M.getMem x) (fun a ha => not_not.1 ha)
      (fun o ho => ?_) hFA fun b hb => ?_
    · have hstk := F.stkD
      have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
      rw [F.hsp] at hHdr
      obtain ⟨-, hw⟩ := hHdr
      simp only [GenF.Layouts.Flushes.byteSize] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨b, hb, hbo', h1, h2⟩
      · have e : (R0 .x10 + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
        exact not_not.2 (hge _ (by rw [BitVec.le_def, e, eS]; omega))
      · have e : (R0 .x10 + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o :=
          toNat_add_ofNat (by
            have hb' := F.live_bound hb; have := F.win.heapEnd_le; simp only [Hole.stop] at h2 hb'; omega)
        simp only [Hole.stop] at h2
        exact hkw b ((hm' b).2 (hkl b hb hbo')) _ (by omega) (by omega)
    · rcases List.mem_append.1 (hbs.mem_iff.1 hb) with hb | hb
      · exact hkw b ((hm b).2 (.inl hb))
      · obtain ⟨hbl', hbo', -⟩ := hKept b hb
        exact hkw b ((hm' b).2 (hkl b hbl' hbo'))
  · exact (List.perm_ext_iff_of_nodup hlv.diff hnd).2 fun c => by rw [hm c, List.mem_append]

set_option rv_sym.heap true in
/-- **The concatenation's buffer** (pc 724 to pc 750): its capacity `N`, read at `sp + 16`, is not zero; freed. -/
theorem bufFree (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {Ms : MachineState} {Ls own2 : List Hole} {N : Nat} {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (h16 : Ms.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 N) (hN : 0 < N) (hN2 : N < 2 ^ 28)
    (hX : X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N) [⟨cp.toNat, alignSize (24 * N)⟩] fin r M)
    (hk : ∀ r' M', X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N) [] fin r' M' → AtD p i Q ret top rest 750 r' M') :
    AtD p i Q ret top rest 724 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, hHS⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hw := F.win
  have hlim := hw.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have g0 : M.getMem (top + 18446744073709551424#64) = Ms.getMem (top + 18446744073709551424#64) := by
    have e1 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    exact hge _ (BitVec.le_def.2 (by rw [e1, eS]; omega))
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h24 h9))
  unfold spOf at hR
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [750] with [hL] using [free_contract F.hae F.hdea h lv' ⟨cp.toNat, alignSize (24 * N)⟩]
  · rw [h16] at hc
    exact absurd (congrArg BitVec.toNat hc) (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  all_goals
    have h13 : alignSize (Ms.getMem (top + 18446744073709551424#64) <<< 4 +
        Ms.getMem (top + 18446744073709551424#64) <<< 3).toNat = alignSize (24 * N) := by
      rw [h16, sh43 (by omega)]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl rfl rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hge hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl h18, hHS'⟩

set_option rv_sym.heap true in
/-- **The exit** (labels 375 to 389): the registers restored, the return, the contract's postcondition. -/
theorem exitC (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) {k9 k18 : Word} {r : Reg → Word}
    {M' : MachineState}
    (hX : X env top m0 M lv (ownC M top q cp operands.length) k9 k18 []
      (lv.diff (ownC M top q cp operands.length)) r M')
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (bytecodeP f.push.length f.pull.length (regs .x11).toNat (regs .x12).toNat operands)
        (BytecodePost f operands ebs obs live own τ regs m r' m') m') (HeapW env live own FlushesOut) ret top
        R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    At p i Q ret top rest 750 r M' := by
  obtain ⟨⟨h2, -, -, -, -, hge, hF, hst2, hcd2⟩, hHS⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have hfr2 := frameC F hS hF
  have hpo2 := postC F hS hHS hge
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hS.saved
  unfold spOf at h2
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  · exact Memory.abiRegs_rf s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  · exact hpo2

/-- **`bytecode` from `SC`** (pc 520) to its return: the separator's term, the `col(0, 0)` and the concatenation
dropped, the registers restored; the contract's postcondition, frame and registers given to `hk`. -/
theorem tail (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (bytecodeP f.push.length f.pull.length (regs .x11).toNat (regs .x12).toNat operands)
        (BytecodePost f operands ebs obs live own τ regs m r' m') m') (HeapW env live own FlushesOut) ret top
        R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    At p i Q ret top rest 520 R M := by
  have hn := F.len_lt
  obtain ⟨-, hlv⟩ := hS.own_ok
  have hbm : (⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ : Hole) ∈ ownC M top q cp operands.length :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨hba, hbb, -, -⟩ := alloc_block_bd F.hae hS.mem (hlv _ hbm)
  simp only at hba hbb
  have hcp : cp.toNat + 24 * (operands.length + 1) ≤ 0x78000000 := by
    have := le_alignSize (24 * (operands.length + 1)); omega
  have hok : ∀ k, k < operands.length + 1 → formOk M (cp.toNat + 24 * k) := fun k hk' => by
    obtain ⟨ebs', -, hl, hel, -⟩ := hS.cvs
    refine Rv64mc.ProofF.Layout.DropBridge.formOk_of ?_ (hel k (by simp; omega) (by rw [hl]; simp; omega))
    rw [BitVec.ofNat_add, Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat]
  have K : ∀ r' M', X env top m0 M lv (ownC M top q cp operands.length) cp
      (BitVec.ofNat 64 (operands.length + 1)) (restC M cp operands.length)
      (lv.diff (ownC M top q cp operands.length)) r' M' → AtD p i Q ret top rest 632 r' M' := fun r' M' hX =>
    concatStart F hn hX fun r₁ M₁ hO => outLoop F hcp hok (fun r₂ M₂ hX₂ => bufFree F hS.s16 (by omega) (by omega)
      hX₂ fun r₃ M₃ hX₃ => exitC F hS hX₃ hk) (operands.length + 1) 0 r₁ M₁ (Nat.sub_zero _) hO
  exact sep_free F hS (fun T r' M' hH => colLoop F _ _ r' M' hH fun r'' M'' hX => colBuf F hX K)
    fun r' M' hX => colBuf F hX K

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.bufFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.bufFree

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.exitC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.exitC

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.tail
