/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Drop

  **`memory`'s drops** (labels 60 to 115): the constant's one-term buffer freed (its monomial is empty), then
  `address`, moved into the frame at `sp + 24` and consumed: each term's monomial freed where its capacity is not
  zero (labels 89 to 102, the cursor `s2` the term's address plus 8, `s3` the end), then its terms' buffer. The heap's
  state is `HS` over the snapshot `M3` after `counted`, the blocks to free `⟨q, 40⟩ :: formB M3 (sp + 24)` in the
  order the code frees them.

  ## Main definitions

  * `St`, `Cur3`, `H3`, `N3`, `X3`

  ## Main results

  * `sh53`, `hs_rem`, `site_step`, `inner_free`, `inner_next`, `inner_loop`, `own3_ok`, `hdr3`, `drop_q`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Counted
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- **Every drop state's facts**: `sp`, the allocator's static in `s6` and its `HoleList` in `s0`, `w9` in `s1`, the
callee-saved `s8` to `s11`, the words at and above `sp` as at `M3`, the memory written only where a free may write
(`Wr` from `sp`, over the blocks in use `L3` with `own3` to free), the static data, the code. -/
def St (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M3 : MachineState) (L3 own3 : List Hole) (w9 : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = spOf top ∧ r .x22 = 0xa0002008#64 ∧ r .x8 = 0xa0002010#64 ∧ r .x9 = w9 ∧ r .x24 = R0 .x24 ∧
    r .x25 = R0 .x25 ∧ r .x26 = R0 .x26 ∧ r .x27 = R0 .x27 ∧
    (∀ a : Word, spOf top ≤ a → M.getMem a = M3.getMem a) ∧ FrameW (Wr env (spOf top) L3 own3) M3 M ∧
    env.Static M ∧ M.code = m0.code

/-- The terms' cursor: `cnt` terms left from `c`, inside the terms' buffer `T`, which is freed later. -/
def Cur3 (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x18).toNat = c + 8 ∧ (r .x19).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop

/-- The loop at label 91: the term at `c` and `cnt - 1` after it left. -/
def H3 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M3 : MachineState) (L3 own3 : List Hole) (w9 : Word)
    (T : Hole) (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M3 L3 own3 w9 r M ∧ Cur3 T later c cnt r ∧ 0 < cnt ∧
    HS env L3 own3 M3 M (seqB (usizeB M3) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 89. -/
def N3 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M3 : MachineState) (L3 own3 : List Hole) (w9 : Word)
    (T : Hole) (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M3 L3 own3 w9 r M ∧ Cur3 T later c cnt r ∧ 0 < cnt ∧
    HS env L3 own3 M3 M (seqB (usizeB M3) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term freed, label 103. -/
def X3 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M3 : MachineState) (L3 own3 : List Hole) (w9 : Word)
    (later fin : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M3 L3 own3 w9 r M ∧ HS env L3 own3 M3 M later fin

/-- The state at `pc` of `memory`, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole} {M3 : MachineState} {L3 own3 : List Hole} {w9 : Word}
  {Q : State rvIsa → Prop} {rest : List Frame}

theorem seqB_pos {g : Nat → List Hole} {c sz n : Nat} (hn : 0 < n) :
    seqB g c sz n = g c ++ seqB g (c + sz) sz (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-- **A free site closes a step**: after the call and the `used` update, the drop's state and the heap's state
without the freed block. -/
theorem site_step (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {r regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole}
    {w9' : Word} (hst : St env top R0 m0 M3 L3 own3 w9' r M) (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own3) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ L3, c ∉ own3 → c ∈ lv) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = M3.getMem a)
    (hC2 : regsC .x2 = spOf top) (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = spOf top → r' .x22 = 0xa0002008#64 → r' .x8 = 0xa0002010#64 → r' .x9 = w9 →
      r' .x24 = R0 .x24 → r' .x25 = R0 .x25 → r' .x26 = R0 .x26 → r' .x27 = R0 .x27 →
      St env top R0 m0 M3 L3 own3 w9 r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env L3 own3 M3 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      ∀ a : Word, spOf top ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M3.getMem a := by
  obtain ⟨-, -, -, -, -, -, -, -, hfr, hF, -, hcode⟩ := hst
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site F.hae (top := spOf top) hC2 (by rw [eS]; omega) le_rfl
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  exact ⟨fun r' a2 a22 a8 a9 a24 a25 a26 a27 => ⟨a2, a22, a8, a9, a24, a25, a26, a27,
    fun a ha => (hab a ha).trans (hfr a ha), FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode⟩, hHS,
    fun a ha => (hab a ha).trans (hfr a ha)⟩

set_option rv_sym.heap true in
/-- **One term** (label 91 to 89): its monomial's buffer freed where its capacity is not zero. -/
theorem inner_free (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : H3 env top R0 m0 M3 L3 own3 w9 T later fin c cnt r M)
    (hk : ∀ r' M', N3 env top R0 m0 M3 L3 own3 w9 T later fin c cnt r' M' → r' .x19 = r .x19 →
      At p i Q ret top rest 178 r' M') :
    At p i Q ret top rest 182 r M := by
  obtain ⟨⟨h2, h22, h8, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, ⟨h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ :=
    hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block T (hin T (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  have hae := F.hae
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hstk := F.stkD
  have hp := F.hp
  have he0 : True → r .x18 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x18 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h18, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = M3.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = M3.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h22 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [178] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(M3.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : M3.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M3 c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, ⟨h18, h19, hc8, hT, hTa, hTs⟩, hcnt,
      hHS⟩ rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  all_goals
    have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  · rw [eS]; omega
  all_goals
    have hz : M3.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M3 c = [⟨(M3.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (M3.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (M3.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (M3.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [F.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x18)).toNat = (M3.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · show (spOf top).toNat % 16 = 0
    have := F.al
    rw [eS]; omega
  · exact (F.win.after hcode).callee (by rw [eS]; omega)
  · exact (F.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS', -⟩ := site_step F ⟨h2, h22, h8, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩ hat hn hin hd hlo
      hkp (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h24 h25 h26 h27, ⟨h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The terms' cursor** (label 89): to the next term (label 91) or out (label 103). -/
theorem inner_next (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : N3 env top R0 m0 M3 L3 own3 w9 T later fin c cnt r M)
    (hb : ∀ r' M', H3 env top R0 m0 M3 L3 own3 w9 T later fin (c + 40) (cnt - 1) r' M' →
      At p i Q ret top rest 182 r' M')
    (hx : ∀ r' M', X3 env top R0 m0 M3 L3 own3 w9 later fin r' M' → At p i Q ret top rest 206 r' M') :
    At p i Q ret top rest 178 r M := by
  obtain ⟨⟨h2, h22, h8, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h22 h8)
  have hC' : True → Cur3 T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x18 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h18, h19, -⟩ := hC
    have := (r .x19).isLt
    rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [182, 206]
  · -- the last term: out
    obtain ⟨h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h19] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next term
    obtain ⟨h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h19, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, rfl, h9, h24, h25, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x19).toNat = _; rw [h19]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩

/-- **The terms' loop**: from label 91 with `cnt` terms left, every monomial freed, out at label 103. -/
theorem inner_loop (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H3 env top R0 m0 M3 L3 own3 w9 T later fin c cnt r M →
      (∀ r' M', X3 env top R0 m0 M3 L3 own3 w9 later fin r' M' → At p i Q ret top rest 206 r' M') →
      At p i Q ret top rest 182 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    inner_free F hH fun r₁ M₁ hN _ => inner_next F hN
      (fun r₂ M₂ hH₂ => inner_loop F cnt (c + 40) r₂ M₂ hH₂ hx) hx

theorem sh53 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem hs_rem {M : MachineState} {rem rem' fin : List Hole} (e : rem = rem') (h : HS env L3 own3 M3 M rem fin) :
    HS env L3 own3 M3 M rem' fin :=
  e ▸ h

/-- **The blocks `memory`'s drops free**, the constant's buffer and `address`', are distinct and in use. -/
theorem own3_ok (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {q P : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) :
    ((⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat).Nodup ∧
      ∀ c ∈ (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat, c ∈ lv := by
  obtain ⟨hown, hnd, -⟩ := F.pre
  obtain ⟨_, hat0, hol, -⟩ := F.hheap
  have hlive := Rv64mc.ProofF.Heap.canon_nodup hat0.1.2.2.1
  have hfp : (formB M (spOf top + 24#64).toNat).Perm abs :=
    Rv64mc.ProofF.Layout.DropBridge.formB_perm (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) hS.addr
  rw [hown] at hnd hol
  have hfa := List.nodup_append.1 hnd
  have habs : ∀ b ∈ abs, b ∈ live ∧ b ∉ flushesBufs m0 (R0 .x10).toNat := fun b hb =>
    ⟨hol b (List.mem_append_right _ hb), fun hf => hfa.2.2 b hf b hb rfl⟩
  obtain ⟨bufs, bs, -, -, hperm, -⟩ := hS.post
  have hnd' : ((⟨q, 40⟩ : Hole) :: live).Nodup := List.nodup_cons.2 ⟨hS.fresh, hlive⟩
  have hin : ∀ c ∈ (⟨q, 40⟩ : Hole) :: live, c ∉ flushesBufs m0 (R0 .x10).toNat → c ∈ lv := fun c hc hf =>
    hperm.symm.subset (List.mem_append_right _ (hnd'.mem_sdiff_iff.2 ⟨hc, hf⟩))
  refine ⟨List.nodup_cons.2 ⟨fun h => hS.fresh (habs _ (hfp.mem_iff.1 h)).1, hfp.nodup_iff.2 hfa.2.1⟩, ?_⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hin _ (List.mem_cons_self ..) fun hf => hS.fresh (hol _ (List.mem_append_left _ hf))
  · have h := habs c (hfp.mem_iff.1 hc)
    exact hin c (List.mem_cons_of_mem _ h.1) h.2

/-- **`address`' header in the frame**, read by the drops' accessors. -/
theorem hdr3 {q P : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv) :
    hptr M (spOf top + 24#64).toNat = (M.getMem (spOf top + 32#64)).toNat ∧
      hlen M (spOf top + 24#64).toNat = (M.getMem (spOf top + 40#64)).toNat ∧
      hlen M (spOf top + 24#64).toNat ≤ hcap M (spOf top + 24#64).toNat :=
  ⟨by rw [Rv64mc.ProofF.Layout.DropBridge.hptr_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _), BitVec.add_assoc,
      show (24#64 : Word) + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 32#64 by decide],
    by rw [Rv64mc.ProofF.Layout.DropBridge.hlen_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _), BitVec.add_assoc,
      show (24#64 : Word) + BitVec.ofNat 64 GenF.Layouts.Vec.len = 40#64 by decide],
    Rv64mc.ProofF.Layout.DropBridge.formOk_of (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) hS.addr⟩

set_option rv_sym.heap true in
/-- **The constant's buffer freed** (labels 60 to 88): its monomial is empty, so only the one-term buffer
`⟨q, 40⟩` is freed; then `address`' terms: none (label 103) or the loop's head (label 91). -/
theorem drop_q (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {q P : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live own τ f address values ebs abs q P R M g lv)
    (hb : ∀ T r' M', H3 env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)
      (M.getMem (spOf top + 32#64)) T
      (oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40)
      (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) (hptr M (spOf top + 24#64).toNat)
      (hlen M (spOf top + 24#64).toNat) r' M' →
      At p i Q ret top rest 182 r' M')
    (hx : ∀ r' M', X3 env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)
      (M.getMem (spOf top + 32#64)) (oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40)
      (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) r' M' → At p i Q ret top rest 206 r' M') :
    At p i Q ret top rest 120 R M := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have htop := F.win.top_le
  have al := F.al
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e32 : (spOf top + 32#64).toNat = top.toNat - 112 := by rw [BitVec.toNat_add, eS, BitVec.toNat_ofNat]; omega
  have e40 : (spOf top + 40#64).toNat = top.toNat - 104 := by rw [BitVec.toNat_add, eS, BitVec.toNat_ofNat]; omega
  have a40 : alignSize 40 = 40 := by decide
  obtain ⟨hnd, hlv⟩ := own3_ok F hS
  have hH0 : HS env lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) M M
      (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) (lv.diff (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat)) :=
    ⟨g, lv, hS.mem, hnd, fun c hc => ⟨hlv c hc, hc⟩, rfl, fun c hc _ => hc, fun _ _ _ _ => rfl⟩
  obtain ⟨hqa, hqb, -, -⟩ := hs_block hae hH0 (List.mem_cons_self ..)
  simp only at hqa hqb
  have hq8 := hS.q8
  obtain ⟨ep, el, hle⟩ := hdr3 hS
  have hst0 : St env top R0 m0 M lv (⟨q, 40⟩ :: formB M (spOf top + 24#64).toNat) (BitVec.ofNat 64 q) R M :=
    ⟨hS.r2, hS.r22, hS.r8, hS.r9, hS.r24, hS.r25, hS.r26, hS.r27, fun _ _ => rfl, fun _ _ => rfl, hS.static,
      hS.code⟩
  have hcap0 := hS.cap0
  have hstat := hS.static
  have hcode := hS.code
  have hR := And.intro hS.r2 (And.intro hS.r8 (And.intro hS.r9 hS.r22))
  unfold At
  rv_introT hR
  rv_symTH hp stop [124, 182, 206] with [hL] using [free_contract F.hae F.hdea g lv ⟨q, 40⟩]
  · rw [inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ofNat]; omega
  · apply freePre_intro hS.mem (hlv _ (List.mem_cons_self ..)) rfl _ rfl
    · exact a40
    · show (BitVec.ofNat 64 q).toNat = q
      rw [BitVec.toNat_ofNat]; omega
  · exact (F.win.after hcode).callee (by rw [eS]; omega)
  · exact (F.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  pick_goal 3
  · exact absurd hcap0 hc
  all_goals
    obtain ⟨hSt, hHS', hmem⟩ := site_step F (w9 := M.getMem (spOf top + 32#64)) hst0 hS.mem hnd
      (fun c hc => ⟨hlv c hc, hc⟩) rfl (fun c hc _ => hc) (fun _ _ _ _ => rfl) (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11, BitVec.toNat_ofNat]; omega)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact a40)
    have hA : allocA.toNat = 2684362760 := rfl
    have hsl := env.stat_le_stack
    rw [hae] at hsl
    simp only [AllocEnv.image] at hsl
    have hw : ∀ o : Word, o.toNat < 48 → m1.getMem (spOf top + o) = M.getMem (spOf top + o) := fun o ho => by
      have e : (spOf top + o).toNat = top.toNat - 144 + o.toNat := by
        rw [BitVec.toNat_add, eS]; omega
      rw [← hmem _ (by rw [BitVec.le_def, e, eS]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, hA]; omega))]
  · have e0 : hlen M (spOf top + 24#64).toNat = 0 := by rw [el, ← hw 40#64 (by decide), hc]; rfl
    have eB : formB M (spOf top + 24#64).toNat =
        oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40 := by
      unfold formB vecB; rw [e0]; rfl
    exact hx _ _ ⟨hSt _ rfl rfl rfl (hw 32#64 (by decide)) hS.r24 hS.r25 hS.r26 hS.r27, hs_rem eB hHS'⟩
  · have hl0 : hlen M (spOf top + 24#64).toNat ≠ 0 := by
      rw [el, ← hw 40#64 (by decide)]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M (spOf top + 24#64).toNat ≠ 0 := by omega
    have eO : oldBlocks (hcap M (spOf top + 24#64).toNat) (hptr M (spOf top + 24#64).toNat) 40 =
        [⟨hptr M (spOf top + 24#64).toNat, alignSize (40 * hcap M (spOf top + 24#64).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M (spOf top + 24#64).toNat = seqB (usizeB M) (hptr M (spOf top + 24#64).toNat) 40
        (hlen M (spOf top + 24#64).toNat) ++
        [⟨hptr M (spOf top + 24#64).toNat, alignSize (40 * hcap M (spOf top + 24#64).toNat)⟩] := by
      unfold formB vecB; rw [eO]
    have hTm : (⟨hptr M (spOf top + 24#64).toNat, alignSize (40 * hcap M (spOf top + 24#64).toNat)⟩ : Hole) ∈
        (⟨q, 40⟩ : Hole) :: formB M (spOf top + 24#64).toNat := by
      rw [eB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hH0 hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M (spOf top + 24#64).toNat)
    refine hb _ _ _ ⟨hSt _ rfl rfl rfl (hw 32#64 (by decide)) hS.r24 hS.r25 hS.r26 hS.r27,
      ⟨?_, ?_, hT8, by rw [eO]; exact List.mem_singleton_self _, le_refl _, by simp only [Hole.stop]; omega⟩,
      by omega, hHS'⟩
    · show (m1.getMem (spOf top + 32#64) + 8#64).toNat = _
      rw [hw 32#64 (by decide), BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (m1.getMem (spOf top + 32#64) + 8#64 +
        (m1.getMem (spOf top + 40#64) <<< 5 + m1.getMem (spOf top + 40#64) <<< 3)).toNat = _
      rw [hw 32#64 (by decide), hw 40#64 (by decide), BitVec.toNat_add, BitVec.toNat_add, sh53 (by rw [← el]; omega),
        ← ep, ← el, BitVec.toNat_ofNat]
      omega

end Rv64mc.ProofF.Layout.Flushes.Memory
