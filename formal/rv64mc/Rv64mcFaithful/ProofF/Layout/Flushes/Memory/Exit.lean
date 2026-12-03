/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Exit

  **`memory`'s exit** (labels 103 to 126): `address`' terms' buffer freed where its capacity is not zero, the
  registers restored, the return; the contract's postcondition from the heap's state with nothing left to free.

  ## Main results

  * `abiRegs_rf`, `split3`, `kl3`, `frame3`, `post3`, `tail_buf`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Drop

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- **The calling convention's registers on return**, from the register file's callee-saved entries. -/
theorem abiRegs_rf {top : Word} {R0 : Reg → Word}
    {a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
      a31 : Word}
    (h8 : a8 = R0 .x8) (h9 : a9 = R0 .x9) (h18 : a18 = R0 .x18) (h19 : a19 = R0 .x19) (h20 : a20 = R0 .x20)
    (h21 : a21 = R0 .x21) (h22 : a22 = R0 .x22) (h23 : a23 = R0 .x23) (h24 : a24 = R0 .x24) (h25 : a25 = R0 .x25)
    (h26 : a26 = R0 .x26) (h27 : a27 = R0 .x27) :
    AbiRegs top R0 (Tactic.rf a0 a1 top a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
      a24 a25 a26 a27 a28 a29 a30 a31) :=
  ⟨rfl, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {q P : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **The drops' blocks against the entry's**: `lv` splits into the new buffers `bufs` and the entry's blocks with
`q` but without the `Flushes`' buffers; the blocks the drops free lie in the latter. -/
theorem split3 (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) {bufs : List Hole}
    (hperm : lv.Perm (bufs ++ ((⟨q, 40⟩ : Hole) :: live).diff (flushesBufs m0 (R0 .x10).toNat))) :
    lv.Nodup ∧ (∀ c, c ∈ lv ↔ c ∈ bufs ∨ (c ∈ (⟨q, 40⟩ : Hole) :: live ∧ c ∉ flushesBufs m0 (R0 .x10).toNat)) ∧
      (∀ c ∈ bufs, c ∈ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat → False) ∧
      ∀ c, c ∈ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat ↔ c = ⟨q, 40⟩ ∨ c ∈ abs := by
  obtain ⟨hown, hnd, -⟩ := F.pre
  obtain ⟨_, hat0, hol, -⟩ := F.hheap
  have hlive := Rv64mc.ProofF.Heap.canon_nodup hat0.1.2.2.1
  have hlv := Rv64mc.ProofF.Heap.canon_nodup hS.mem.1.2.2.1
  have hfp : (formB M (spOf top + 24#64).toNat).Perm abs :=
    Rv64mc.ProofF.Layout.DropBridge.formB_perm (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) hS.addr
  rw [hown] at hnd hol
  have hfa := List.nodup_append.1 hnd
  have hnd' : ((⟨q, 40⟩ : Hole) :: live).Nodup := List.nodup_cons.2 ⟨hS.fresh, hlive⟩
  have hX : ∀ c, c ∈ lv ↔ c ∈ bufs ∨ (c ∈ (⟨q, 40⟩ : Hole) :: live ∧ c ∉ flushesBufs m0 (R0 .x10).toNat) :=
    fun c => by rw [hperm.mem_iff, List.mem_append, hnd'.mem_sdiff_iff]
  have hdis := (List.nodup_append.1 (hperm.nodup_iff.1 hlv)).2.2
  have h3 : ∀ c, c ∈ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat ↔ c = ⟨q, 40⟩ ∨ c ∈ abs := fun c => by
    rw [List.mem_cons, hfp.mem_iff]
  refine ⟨hlv, hX, fun c hc h => ?_, h3⟩
  refine hdis c hc c ((hnd'.mem_sdiff_iff).2 ?_) rfl
  rcases (h3 c).1 h with rfl | ha
  · exact ⟨List.mem_cons_self .., fun hf => hS.fresh (hol _ (List.mem_append_left _ hf))⟩
  · exact ⟨List.mem_cons_of_mem _ (hol c (List.mem_append_right _ ha)), fun hf => hfa.2.2 c hf c ha rfl⟩

/-- **The entry's unowned blocks survive the drops**: in use after `counted`, and not freed. -/
theorem kl3 (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) :
    ∀ b ∈ live, b ∉ own → b ∈ lv ∧ b ∉ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat := by
  obtain ⟨hown, -⟩ := F.pre
  obtain ⟨bufs, bs, -, -, hperm, -⟩ := hS.post
  obtain ⟨-, hX, -, h3⟩ := split3 F hS hperm
  intro b hb hbo
  rw [hown] at hbo
  refine ⟨(hX b).2 (.inr ⟨List.mem_cons_of_mem _ hb, fun hf => hbo (List.mem_append_left _ hf)⟩), fun h => ?_⟩
  rcases (h3 b).1 h with rfl | ha
  · exact hS.fresh hb
  · exact hbo (List.mem_append_right _ ha)

/-- **The contract's frame**: `counted`'s, then the drops' (`Wr` below `sp`, the freed blocks). -/
theorem frame3 (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) {M' : MachineState}
    (hF : FrameW (Wr env (spOf top) lv ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat)) M M') :
    FrameW (HeapW env live own FlushesOut R0 m0) m0 M' := fun a ha => by
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  rw [hF a fun hw => ha ?_]
  · exact hS.frame a ha
  unfold Wr MayWriteH at hw
  unfold HeapW MayWriteH
  rw [F.hsp]
  rcases hw with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, ?_, ?_, hm⟩⟩))
    · exact (kl3 F hS b hb hbo).1
    · exact (kl3 F hS b hb hbo).2

/-- **The contract's heap postcondition**: from the heap's state with nothing left to free, every word at and
above `sp` kept. -/
theorem post3 (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) {M' : MachineState}
    (hH : HS env lv ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat) M M' []
      (lv.diff ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat)))
    (hge : ∀ a : Word, spOf top ≤ a → M'.getMem a = M.getMem a) :
    HeapPost env.alloc live own τ P
      (FlushesPost (Model.FlushesRust.memory f address (R0 .x12).toNat values) ebs live own R0 M') M' := by
  obtain ⟨h', lv', hat', -, -, hd, -, hkp⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  obtain ⟨hown, -, ⟨hHdr, -, hKept⟩, -⟩ := F.pre
  obtain ⟨_, hat0, -, -⟩ := F.hheap
  have hlive := Rv64mc.ProofF.Heap.canon_nodup hat0.1.2.2.1
  obtain ⟨bufs, bs, hFA, hbs, hperm, hbo⟩ := hS.post
  obtain ⟨hlv, hX, hdis, h3⟩ := split3 F hS hperm
  have hkl := kl3 F hS
  have hm' : ∀ c, c ∈ lv.diff ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat) ↔
      c ∈ lv ∧ c ∉ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat := fun c => hlv.mem_sdiff_iff
  have hbl : ∀ b ∈ bufs, b ∈ lv.diff ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat) := fun b hb =>
    (hm' b).2 ⟨(hX b).2 (.inl hb), hdis b hb⟩
  have hkw : ∀ b ∈ lv.diff ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat), ∀ x : Word,
      b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ (M'.getMem x ≠ M.getMem x) := fun b hb x h1 h2 =>
    not_not.2 (hkp b hb x (by simp only [Hole.Mem, Hole.stop]; omega))
  refine ⟨h', _, hat', ⟨fun b hb hbo => (hm' b).2 (hkl b hb hbo), fun b hb hbl' => hS.stops b ((hm' b).1 hb).1 hbl'⟩,
    bufs, bs, ?_, hbs, ?_, hbo⟩
  · refine flushes_keep (W := fun x => M'.getMem x ≠ M.getMem x) (fun a ha => not_not.1 ha) (fun o ho => ?_) hFA
      fun b hb => ?_
    · have hstk := F.stkD
      have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
      rw [F.hsp] at hHdr
      obtain ⟨-, hw⟩ := hHdr
      simp only [GenF.Layouts.Flushes.byteSize] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨b, hb, hbo, h1, h2⟩
      · have e : (R0 .x10 + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
        exact not_not.2 (hge _ (by rw [BitVec.le_def, e, eS]; omega))
      · have e : (R0 .x10 + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o :=
          toNat_add_ofNat (by
            have hb' := F.live_bound hb; have := F.win.heapEnd_le; simp only [Hole.stop] at h2 hb'; omega)
        simp only [Hole.stop] at h2
        exact hkw b ((hm' b).2 (hkl b hb hbo)) _ (by omega) (by omega)
    · rcases List.mem_append.1 (hbs.mem_iff.1 hb) with hb | hb
      · exact hkw b (hbl b hb)
      · obtain ⟨hbl', hbo', -⟩ := hKept b hb
        exact hkw b ((hm' b).2 (hkl b hbl' hbo'))
  · refine (List.perm_ext_iff_of_nodup hlv.diff (List.nodup_append.2 ⟨nodup_of_post hS.mem hperm, hlive.diff,
      fun a ha b hb e => ?_⟩)).2 fun c => ?_
    · subst e
      rcases hbo a ha with h | h
      · exact h (hlive.mem_sdiff_iff.1 hb).1
      · exact (hlive.mem_sdiff_iff.1 hb).2 h
    rw [hm', List.mem_append, hlive.mem_sdiff_iff, hX]
    constructor
    · rintro ⟨hc | ⟨hcl, hcf⟩, hc3⟩
      · exact .inl hc
      · rcases List.mem_cons.1 hcl with rfl | hcl
        · exact absurd (List.mem_cons_self ..) hc3
        · refine .inr ⟨hcl, fun hco => ?_⟩
          rw [hown] at hco
          rcases List.mem_append.1 hco with h | h
          · exact hcf h
          · exact hc3 ((h3 c).2 (.inr h))
    · rintro (hc | ⟨hcl, hco⟩)
      · exact ⟨.inl hc, hdis c hc⟩
      · obtain ⟨h1, h2⟩ := hkl c hcl hco
        exact ⟨(hX c).1 h1, h2⟩

set_option rv_sym.heap true in
/-- **The terms' buffer** (labels 103 to 115): freed where its capacity is not zero, to label 116. -/
theorem tail_buf (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) {r : Reg → Word} {M' : MachineState}
    (hX : X3 env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) (M.getMem (spOf top + 32#64))
      (oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40)
      (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) r M')
    (hk : ∀ r' M'', X3 env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) (M.getMem (spOf top + 32#64))
      [] (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) r' M'' → At p i Q ret top rest 232 r' M'') :
    At p i Q ret top rest 206 r M' := by
  obtain ⟨⟨h2, h22, h8, h9, h24, h25, h26, h27, hfr, hF, hS', hcode⟩, hHS⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have htop := F.win.top_le
  have al := F.al
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  obtain ⟨ep, -, -⟩ := hdr3 hS
  have ec : hcap M (spOf top + 24#64).toNat = (M.getMem (spOf top + 24#64)).toNat := by
    unfold hcap memNat; rw [Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat]
  have hR := And.intro h2 (And.intro h22 (And.intro h8 h9))
  unfold At
  rv_introT hR
  rv_symTH hp stop [232] with [hL] using [free_contract F.hae F.hdea h lv'
    ⟨hptr M (spOf top + 24#64).toNat, alignSize (40 * hcap M (spOf top + 24#64).toNat)⟩]
  · have h0 : hcap M (spOf top + 24#64).toNat = 0 := by rw [ec, hc]; rfl
    have e : oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40 = [] := by
      rw [h0]; rfl
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, h24, h25, h26, h27, hfr, hF, hS', hcode⟩, hs_rem e hHS⟩
  all_goals
    have hc0 : hcap M (spOf top + 24#64).toNat ≠ 0 := by rw [ec]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40 =
        [⟨hptr M (spOf top + 24#64).toNat, alignSize (40 * hcap M (spOf top + 24#64).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    obtain ⟨hTa, hTe, -, -⟩ := hs_block hae hHS (by rw [eO]; exact List.mem_singleton_self _)
    simp only at hTa hTe
    rw [eO] at hn hin hd
    have hsz := le_alignSize (40 * hcap M (spOf top + 24#64).toNat)
    have h11 : (M.getMem (spOf top + 32#64)).toNat = hptr M (spOf top + 24#64).toNat := ep.symm
    have h13 : alignSize (M.getMem (spOf top + 24#64) <<< 5 + M.getMem (spOf top + 24#64) <<< 3).toNat =
        alignSize (40 * hcap M (spOf top + 24#64).toNat) := by
      rw [sh53 (by rw [← ec]; omega), ← ec]
  · exact freePre_intro hat (hin _ (List.mem_singleton_self _)).1 rfl h11 rfl h13
  · exact (F.win.after hcode).callee (by rw [eS]; omega)
  · exact (F.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS', -⟩ := site_step F (w9 := M.getMem (spOf top + 32#64))
      ⟨h2, h22, h8, h9, h24, h25, h26, h27, hfr, hF, hS', hcode⟩ hat hn hin hd hlo hkp (hf := hret1_14)
      (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl h24 h25 h26 h27, hHS'⟩

set_option rv_sym.heap true in
/-- **The exit** (labels 116 to 126): the registers restored, the return, the contract's postcondition. -/
theorem exit_ok (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q
      (memoryP f.push.length f.pull.length address (R0 .x12).toNat values) R M g lv)
    {r : Reg → Word} {M' : MachineState}
    (hX : X3 env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) (M.getMem (spOf top + 32#64)) []
      (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) r M')
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (memoryP f.push.length f.pull.length address (regs .x12).toNat values)
        (MemoryPost f address values ebs abs vbs live own τ regs m r' m') m') (HeapW env live own FlushesOut) ret top
        R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    At p i Q ret top rest 232 r M' := by
  obtain ⟨⟨h2, -, -, -, h24, h25, h26, h27, hge, hF, hst2, hcd2⟩, hHS⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have hfr2 := frame3 F hS hF
  have hpo2 := post3 F hS hHS hge
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hS.saved
  unfold spOf at h2
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  · exact abiRegs_rf s2 s3 s4 s5 s6 s7 s8 s9 h24 h25 h26 h27
  · exact hpo2

end Rv64mc.ProofF.Layout.Flushes.Memory
