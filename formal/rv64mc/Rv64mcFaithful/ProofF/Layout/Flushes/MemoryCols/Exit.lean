/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Exit

  **`memory_cols`' exit** (labels 162 to 170): the registers restored, the return; the contract's postcondition
  from the heap's state with nothing left to free.

  ## Main results

  * `split5`, `kl5`, `frame5`, `post5`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Drop

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (formB)
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {cbs0 cbs1 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **The drops' blocks against the entry's**: `lv` splits into the new buffers `bufs` and the limbs' and entry's
unowned blocks; the blocks the drops free are the limbs'. -/
theorem split5 (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv) {bufs : List Hole}
    (hperm : lv.Perm (bufs ++ (cbs1 ++ cbs0 ++ live).diff own)) :
    lv.Nodup ∧ (∀ c, c ∈ lv ↔ c ∈ bufs ∨ (c ∈ cbs1 ++ cbs0 ++ live ∧ c ∉ own)) ∧
      (∀ c ∈ bufs, c ∉ own5 M top) ∧ ∀ c, c ∈ own5 M top ↔ c ∈ cbs1 ++ cbs0 := by
  obtain ⟨_, -, hol, -⟩ := F.hheap
  have hlv := Rv64mc.ProofF.Heap.canon_nodup hS.mem.1.2.2.1
  obtain ⟨-, -, hp⟩ := own5_ok hS hol
  have hO : ∀ c, c ∈ own5 M top ↔ c ∈ cbs1 ++ cbs0 := fun c => by
    rw [hp.mem_iff, List.mem_append, List.mem_append, or_comm]
  have hX : ∀ c, c ∈ lv ↔ c ∈ bufs ∨ (c ∈ cbs1 ++ cbs0 ++ live ∧ c ∉ own) :=
    fun c => by rw [hperm.mem_iff, List.mem_append, hS.cnd.mem_sdiff_iff]
  have hdis := (List.nodup_append.1 (hperm.nodup_iff.1 hlv)).2.2
  refine ⟨hlv, hX, fun c hc h => ?_, hO⟩
  have h' := (hO c).1 h
  exact hdis c hc c (hS.cnd.mem_sdiff_iff.2 ⟨List.mem_append_left _ h', fun ho => hS.cnew c h' (hol c ho)⟩) rfl

/-- **The entry's unowned blocks survive the drops**: in use after `memory`, and not freed. -/
theorem kl5 (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv) :
    ∀ b ∈ live, b ∉ own → b ∈ lv ∧ b ∉ own5 M top := by
  obtain ⟨bufs, bs, -, -, hperm, -⟩ := hS.post
  obtain ⟨-, hX, -, hO⟩ := split5 F hS hperm
  exact fun b hb hbo => ⟨(hX b).2 (.inr ⟨List.mem_append_right _ hb, hbo⟩), fun h => hS.cnew b ((hO b).1 h) hb⟩

/-- **The contract's frame**: `memory`'s, then the drops' (`Wr` below `sp`, the freed blocks). -/
theorem frame5 (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv) {M' : MachineState}
    (hF : FrameW (Wr env (spOf top) lv (own5 M top)) M M') :
    FrameW (HeapW env live own FlushesOut R0 m0) m0 M' := fun a ha => by
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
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
    · exact (kl5 F hS b hb hbo).1
    · exact (kl5 F hS b hb hbo).2

/-- **The contract's heap postcondition**: from the heap's state with nothing left to free, every word at and
above `sp` kept. -/
theorem post5 (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv) {M' : MachineState}
    (hH : HS env lv (own5 M top) M M' [] (lv.diff (own5 M top)))
    (hge : ∀ a : Word, spOf top ≤ a → M'.getMem a = M.getMem a) :
    HeapPost env.alloc live own τ (PF f address cols R0)
      (FlushesPost (Model.FlushesRust.memoryCols f address (R0 .x12).toNat (cols.map BitVec.toNat)) ebs live own R0
        M') M' := by
  obtain ⟨h', lv', hat', -, -, hd, -, hkp⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  obtain ⟨-, -, ⟨hHdr, -, hKept⟩, -⟩ := F.pre
  obtain ⟨_, hat0, hol, -⟩ := F.hheap
  have hlive := Rv64mc.ProofF.Heap.canon_nodup hat0.1.2.2.1
  obtain ⟨bufs, bs, hFA, hbs, hperm, hbo⟩ := hS.post
  obtain ⟨hlv, hX, hdis, hO⟩ := split5 F hS hperm
  have hkl := kl5 F hS
  have hm' : ∀ c, c ∈ lv.diff (own5 M top) ↔ c ∈ lv ∧ c ∉ own5 M top := fun c => hlv.mem_sdiff_iff
  have hbl : ∀ b ∈ bufs, b ∈ lv.diff (own5 M top) := fun b hb => (hm' b).2 ⟨(hX b).2 (.inl hb), hdis b hb⟩
  have hkw : ∀ b ∈ lv.diff (own5 M top), ∀ x : Word,
      b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ (M'.getMem x ≠ M.getMem x) := fun b hb x h1 h2 =>
    not_not.2 (hkp b hb x (by simp only [Hole.Mem, Hole.stop]; omega))
  refine ⟨h', _, hat', ⟨fun b hb hbo => (hm' b).2 (hkl b hb hbo), fun b hb hbl' => hS.stops b ((hm' b).1 hb).1 hbl'⟩,
    bufs, bs, ?_, hbs, ?_, hbo⟩
  · refine Memory.flushes_keep (W := fun x => M'.getMem x ≠ M.getMem x) (fun a ha => not_not.1 ha)
      (fun o ho => ?_) hFA fun b hb => ?_
    · have hstk := F.stkD
      have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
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
    rw [hm', hO, hX, List.mem_append (s := bufs), hlive.mem_sdiff_iff]
    constructor
    · rintro ⟨hc | ⟨hcl, hco⟩, hc3⟩
      · exact .inl hc
      · rcases List.mem_append.1 hcl with h | h
        · exact absurd h hc3
        · exact .inr ⟨h, hco⟩
    · rintro (hc | ⟨hcl, hco⟩)
      · exact ⟨.inl hc, fun h => hdis c hc ((hO c).2 h)⟩
      · exact ⟨.inr ⟨List.mem_append_right _ hcl, hco⟩, fun h => hS.cnew c h hcl⟩

set_option rv_sym.heap true in
/-- **The exit** (labels 162 to 170): the registers restored, the return, the contract's postcondition. -/
theorem exit_ok (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv)
    {w8 : Word} {r : Reg → Word} {M' : MachineState}
    (hX : X5 env top R0 m0 M lv (own5 M top) w8 [] (lv.diff (own5 M top)) r M')
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (memoryColsP f.push.length f.pull.length address (regs .x12).toNat (cols.map BitVec.toNat))
        (MemoryColsPost f address cols ebs abs live own τ regs m r' m') m') (HeapW env live own FlushesOut) ret top
        R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    At p i Q ret top rest 324 r M' := by
  obtain ⟨⟨h2, -, -, h22, h23, h24, h25, h26, h27, hge, hF, hst2, hcd2⟩, hHS⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have hfr2 := frame5 F hS hF
  have hpo2 := post5 F hS hHS hge
  obtain ⟨-, s8, s9, s18, s19, s20, s21⟩ := hS.saved
  unfold spOf at h2
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  · exact Memory.abiRegs_rf s8 s9 s18 s19 s20 s21 h22 h23 h24 h25 h26 h27
  · exact hpo2

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
