/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Post

  **The state after `counted`** (label 260, pc 520) and the separator's term freed (labels 260 to 290). `SC` is the
  cut between the part that calls `counted` and the drops: the `Flushes` at `a0` the method's result (as `counted`'s
  `CountedC` post gives it, `FlushesRust.bytecode` unfolding to that `counted`), the blocks in use the new buffers
  `bufs`, the blocks the drops free (`dropB`: the separator's one-term buffer `q`, the `col(0, 0)` at `sp + 56`, the
  concatenation's `Form`s from `cp` and its buffer) and the entry's unowned ones; the separator's term (its monomial
  empty), the `col`, the concatenation's elements and its capacity at `sp + 16` in place.

  ## Main definitions

  * `colOf`, `dropB`, `restC`, `ownC`, `SC`, `CurP`, `HP`, `NP`, `XP`

  ## Main results

  * `hdrW`, `ownC_perm`, `SC.blk`, `SC.own_ok`, `sep_free`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.DropDefs

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- The `col(0, 0)` header in the frame, `sp + 56`. -/
abbrev colOf (top : Word) : Word := top + 18446744073709551464#64

/-- **The blocks the drops after `counted` free**, as the call leaves them: the separator's one-term buffer `q`,
the `col`'s `cbs`, the concatenation's `n + 1` `Form`s' `sbs` and its buffer at `cp`. -/
abbrev dropB (q : Nat) (cp : Word) (n : Nat) (cbs sbs : List Hole) : List Hole :=
  ⟨q, 40⟩ :: (cbs ++ (sbs ++ [⟨cp.toNat, alignSize (24 * (n + 1))⟩]))

/-- **The concatenation's blocks read from memory `M`**: its `n + 1` `Form`s', then its buffer. -/
abbrev restC (M : MachineState) (cp : Word) (n : Nat) : List Hole :=
  seqB (formB M) cp.toNat 24 (n + 1) ++ [⟨cp.toNat, alignSize (24 * (n + 1))⟩]

/-- **The blocks `dropB` lists, read from memory `M`**, in the order the code frees them. -/
abbrev ownC (M : MachineState) (top : Word) (q : Nat) (cp : Word) (n : Nat) : List Hole :=
  ⟨q, 40⟩ :: (formB M (colOf top).toNat ++ restC M cp n)

/-- **The state after the `counted` call** (pc 520): `sp`, the allocator's addresses, the concatenation's pointer
`cp` and length in `s1` and `s2`, the separator's term `q` in `s5`; the `Flushes` at `a0` the method's result,
owning the new buffers `bufs` and the kept `ebs`; the blocks in use `bufs`, the blocks the drops free and the
entry's unowned ones, each new one ending below `τ` plus the peak; the memory written only where `bytecode` may
write; the saved registers, the static data, the code; the separator's term's capacity zero, the `col(0, 0)` at
`colOf top` owning `cbs`, the concatenation's `Form`s at `cp` owning `sbs`, its capacity at `sp + 16`. -/
structure SC (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live own : List Hole) (τ : Nat)
    (f : Flushes) (operands : List Form) (ebs : List Hole) (q : Nat) (cp : Word) (cbs sbs : List Hole)
    (R : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = cp
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r21 : R .x21 = BitVec.ofNat 64 q
  r24 : R .x24 = 0xa0002008#64
  mem : AllocAt env.alloc M g lv
  post : ∃ bufs bs, FlushesAtH M (R0 .x10)
      (Model.FlushesRust.bytecode f 0 (R0 .x11).toNat (R0 .x12).toNat operands) bs ∧ bs.Perm (bufs ++ ebs) ∧
    lv.Perm (bufs ++ (dropB q cp operands.length cbs sbs ++ live.diff own)) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own
  stops : ∀ b ∈ lv, b ∉ live → b.stop ≤ τ + PF f operands R0
  frame : FrameW (HeapW env live own FlushesOut R0 m0) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  col : FormAtH M (colOf top) (Model.colRust 0 0) cbs
  cvs : FormSliceAtH M cp ([headF R0] ++ operands) sbs
  s16 : M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)

/-- **The `col`'s terms' cursor** (labels 289 to 302): `cnt` terms left from `c` inside the terms' buffer `T`
(freed later), the cursor in `s4`, the end in `s5`, the buffer's pointer `w19` in `s3`. -/
def CurP (T : Hole) (later : List Hole) (w19 : Word) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x20).toNat = c + 8 ∧ (r .x21).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop ∧ r .x19 = w19

/-- The `col`'s terms' loop at label 291: the term at `c` and `cnt - 1` after it left. -/
def HP (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (w19 : Word) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls own k9 k18 r M ∧ CurP T later w19 c cnt r ∧ 0 < cnt ∧
    HS env Ls own Ms M (seqB (usizeB Ms) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 289. -/
def NP (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (w19 : Word) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls own k9 k18 r M ∧ CurP T later w19 c cnt r ∧ 0 < cnt ∧
    HS env Ls own Ms M (seqB (usizeB Ms) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term of the `col` freed, label 303, its buffer's pointer `w19` in `s3`. -/
def XP (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word)
    (later fin : List Hole) (w19 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  X env top m0 Ms Ls own k9 k18 later fin r M ∧ r .x19 = w19

/-- A `Form` header's capacity, pointer and length at any `a`. -/
theorem hdrW (M : MachineState) (a : Word) :
    hcap M a.toNat = (M.getMem a).toNat ∧ hptr M a.toNat = (M.getMem (a + 8#64)).toNat ∧
      hlen M a.toNat = (M.getMem (a + 16#64)).toNat :=
  ⟨by unfold hcap memNat; rw [Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat],
    Rv64mc.ProofF.Layout.DropBridge.hptr_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _),
    Rv64mc.ProofF.Layout.DropBridge.hlen_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _)⟩

/-- **The drops' blocks read from memory are `dropB`'s**, up to order. -/
theorem ownC_perm {M : MachineState} {top cp : Word} {q : Nat} {R0 : Reg → Word} {operands : List Form}
    {cbs sbs : List Hole} (hc : FormAtH M (colOf top) (Model.colRust 0 0) cbs)
    (hv : FormSliceAtH M cp ([headF R0] ++ operands) sbs) :
    (ownC M top q cp operands.length).Perm (dropB q cp operands.length cbs sbs) := by
  obtain ⟨ebs, -, hl, hk, rfl⟩ := hv
  have e : operands.length + 1 = ebs.length := by rw [hl]; simp
  have hs : (seqB (formB M) cp.toNat 24 (operands.length + 1)).Perm ebs.flatten := by
    rw [e]
    refine Rv64mc.ProofF.Layout.DropBridge.seqB_perm ebs cp.toNat fun k hk' =>
      Rv64mc.ProofF.Layout.DropBridge.formB_perm ?_ (hk k (by omega) hk')
    rw [BitVec.ofNat_add, Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat]
  exact ((Rv64mc.ProofF.Layout.DropBridge.formB_perm (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) hc).append
    (hs.append (List.Perm.refl _))).cons _

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {q : Nat} {cp : Word} {cbs sbs : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **`SC`'s blocks**: the `Flushes`' post, the blocks in use the new buffers, the drops' blocks read from memory
and the entry's unowned ones, all distinct. -/
theorem SC.blk (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) :
    ∃ bufs bs, FlushesAtH M (R0 .x10)
      (Model.FlushesRust.bytecode f 0 (R0 .x11).toNat (R0 .x12).toNat operands) bs ∧ bs.Perm (bufs ++ ebs) ∧
      (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧ lv.Nodup ∧
      lv.Perm (bufs ++ (ownC M top q cp operands.length ++ live.diff own)) := by
  obtain ⟨bufs, bs, hF, hbs, hperm, hbo⟩ := hS.post
  exact ⟨bufs, bs, hF, hbs, hbo, canon_nodup hS.mem.1.2.2.1,
    hperm.trans (((ownC_perm hS.col hS.cvs).symm.append_right _).append_left _)⟩

/-- **The drops' blocks read from memory are distinct and in use.** -/
theorem SC.own_ok (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv) :
    (ownC M top q cp operands.length).Nodup ∧ ∀ c ∈ ownC M top q cp operands.length, c ∈ lv := by
  obtain ⟨bufs, bs, -, -, -, hn, hp⟩ := hS.blk
  have h := (List.nodup_append.1 (hp.nodup_iff.1 hn)).2.1
  exact ⟨(List.nodup_append.1 h).1, fun c hc => hp.symm.subset (List.mem_append_right _ (List.mem_append_left _ hc))⟩

set_option rv_sym.heap true in
/-- **The separator's term freed** (labels 260 to 290): its monomial is empty, so only its one-term buffer `q` is
freed; then the `col`'s header read: no terms (label 303) or the terms' loop's head (label 291). -/
theorem sep_free (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hS : SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R M g lv)
    (hb : ∀ T r' M', HP env top m0 M lv (ownC M top q cp operands.length) cp
      (BitVec.ofNat 64 (operands.length + 1)) T
      (oldBlocks (hcap M (colOf top).toNat) (hptr M (colOf top).toNat) 40 ++ restC M cp operands.length)
      (lv.diff (ownC M top q cp operands.length)) (M.getMem (top + 18446744073709551472#64))
      (hptr M (colOf top).toNat) (hlen M (colOf top).toNat) r' M' → At p i Q ret top rest 582 r' M')
    (hx : ∀ r' M', XP env top m0 M lv (ownC M top q cp operands.length) cp (BitVec.ofNat 64 (operands.length + 1))
      (oldBlocks (hcap M (colOf top).toNat) (hptr M (colOf top).toNat) 40 ++ restC M cp operands.length)
      (lv.diff (ownC M top q cp operands.length)) (M.getMem (top + 18446744073709551472#64)) r' M' →
      At p i Q ret top rest 606 r' M') :
    At p i Q ret top rest 520 R M := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨hnd, hlv⟩ := hS.own_ok
  have hH0 : HS env lv (ownC M top q cp operands.length) M M (ownC M top q cp operands.length)
      (lv.diff (ownC M top q cp operands.length)) :=
    ⟨g, lv, hS.mem, hnd, fun c hc => ⟨hlv c hc, hc⟩, rfl, fun c hc _ => hc, fun _ _ _ _ => rfl⟩
  obtain ⟨hqa, hqb, -, hq8⟩ := hs_block hae hH0 (List.mem_cons_self ..)
  simp only at hqa hqb hq8
  have hP : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hle := Rv64mc.ProofF.Layout.DropBridge.formOk_of (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) hS.col
  unfold Rv64mc.ProofF.Drop.VecVecForm.formOk at hle
  obtain ⟨-, ep, el⟩ := hdrW M (colOf top)
  rw [show colOf top + 8#64 = top + 18446744073709551472#64 by rw [BitVec.add_assoc]; rfl] at ep
  rw [show colOf top + 16#64 = top + 18446744073709551480#64 by rw [BitVec.add_assoc]; rfl] at el
  have hst0 : St env top m0 M lv (ownC M top q cp operands.length) cp (BitVec.ofNat 64 (operands.length + 1)) R M :=
    ⟨hS.r2, hS.r8, hS.r24, hS.r9, hS.r18, fun _ _ => rfl, fun _ _ => rfl, hS.static, hS.code⟩
  have hcap0 := hS.cap0
  have hst := hS.static
  have hcode := hS.code
  have hWs : WindowsH env top M := hw.after hS.code
  have hlim := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have hR := And.intro hS.r2 (And.intro hS.r8 (And.intro hS.r21 hS.r24))
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [524, 582, 606] with [hL] using [free_contract F.hae F.hdea g lv ⟨q, 40⟩]
  · exact freePre_intro hS.mem (hlv _ (List.mem_cons_self ..)) rfl hP rfl (show alignSize 40 = 40 by decide)
  pick_goal 3
  · exact absurd hcap0 hc
  all_goals
    obtain ⟨hSt, hHS', hmem⟩ := site_step F (fun _ _ => rfl) (fun _ _ => rfl) hcode hS.mem hnd
      (fun c hc => ⟨hlv c hc, hc⟩) rfl (fun c hc _ => hc) (fun _ _ _ _ => rfl) (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hP)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; decide)
    have hA : allocA.toNat = 2684362760 := rfl
    have hsl := env.stat_le_stack
    rw [hae] at hsl
    simp only [AllocEnv.image] at hsl
    have hm : ∀ c : Word, 18446744073709551408 ≤ c.toNat →
        m1.getMem (top + c) = M.getMem (top + c) := fun c hc' => by
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
      rw [← hmem _ (by rw [BitVec.le_def, e, eS]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, hA]; omega))]
    have g8 := hm (18446744073709551472#64) (by decide)
    have g16 := hm (18446744073709551480#64) (by decide)
  · have e0 : hlen M (colOf top).toNat = 0 := by rw [el, ← g16, hc]; rfl
    have eB : formB M (colOf top).toNat ++ restC M cp operands.length =
        oldBlocks (hcap M (colOf top).toNat) (hptr M (colOf top).toNat) 40 ++ restC M cp operands.length := by
      unfold formB vecB; rw [e0]; rfl
    exact hx _ _ ⟨⟨hSt _ rfl rfl rfl hS.r9 hS.r18, Memory.hs_rem eB hHS'⟩, g8⟩
  · have hl0 : hlen M (colOf top).toNat ≠ 0 := by
      rw [el, ← g16]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M (colOf top).toNat ≠ 0 := by omega
    have eO : oldBlocks (hcap M (colOf top).toNat) (hptr M (colOf top).toNat) 40 =
        [⟨hptr M (colOf top).toNat, alignSize (40 * hcap M (colOf top).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M (colOf top).toNat ++ restC M cp operands.length =
        seqB (usizeB M) (hptr M (colOf top).toNat) 40 (hlen M (colOf top).toNat) ++
          (oldBlocks (hcap M (colOf top).toNat) (hptr M (colOf top).toNat) 40 ++ restC M cp operands.length) := by
      unfold formB vecB; rw [List.append_assoc]
    have hTm : (⟨hptr M (colOf top).toNat, alignSize (40 * hcap M (colOf top).toNat)⟩ : Hole) ∈
        ownC M top q cp operands.length := by
      refine List.mem_cons_of_mem _ ?_
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hH0 hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M (colOf top).toNat)
    refine hb _ _ _ ⟨hSt _ rfl rfl rfl hS.r9 hS.r18, ⟨?_, ?_, hT8,
      by rw [eO]; exact List.mem_append_left _ (List.mem_singleton_self _), le_refl _,
      by simp only [Hole.stop]; omega, g8⟩, by omega, Memory.hs_rem eB hHS'⟩
    · show (m1.getMem (top + 18446744073709551472#64) + 8#64).toNat = _
      rw [g8, BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (m1.getMem (top + 18446744073709551472#64) + 8#64 + (m1.getMem (top + 18446744073709551480#64) <<< 5 +
        m1.getMem (top + 18446744073709551480#64) <<< 3)).toNat = _
      rw [g8, g16, BitVec.toNat_add, BitVec.toNat_add, Memory.sh53 (by rw [← el]; omega), ← ep, ← el,
        BitVec.toNat_ofNat]
      omega

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.sep_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.sep_free
