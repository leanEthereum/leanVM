/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Drop

  **`memory_cols`' drops** (labels 88 to 161): each limb, at `sp` then at `sp + 24`, consumed: each term's monomial
  freed where its capacity is not zero (the cursor `s2` the term's address plus 8, `s3` the end, `s1` the
  allocator's address plus 8), then its terms' buffer where its capacity is not zero. The heap's state is `HS` over
  the snapshot `M5` after `memory`, the blocks to free `formB M5 sp ++ formB M5 (sp + 24)` in the order the code
  frees them. The two limbs' code differs only in its program counters and frame offsets, so each step is stated
  twice (suffixes `A` and `B`).

  ## Main definitions

  * `St`, `Cur`, `H5`, `N5`, `X5`, `own5`

  ## Main results

  * `hdrW`, `site_step`, `own5_ok`, `innerA`, `headA`, `bufA`, `innerB`, `headB`, `bufB`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Mem
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

/-- **Every drop state's facts**: `sp`, the allocator's static in `s5`, `w8` in `s0`, the callee-saved `s6` to
`s11`, the words at and above `sp` as at `M5`, the memory written only where a free may write (`Wr` from `sp`, over
the blocks in use `L5` with `own5` to free), the static data, the code. -/
def St (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M5 : MachineState) (L5 own5 : List Hole) (w8 : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = spOf top ∧ r .x21 = 0xa0002008#64 ∧ r .x8 = w8 ∧ r .x22 = R0 .x22 ∧ r .x23 = R0 .x23 ∧
    r .x24 = R0 .x24 ∧ r .x25 = R0 .x25 ∧ r .x26 = R0 .x26 ∧ r .x27 = R0 .x27 ∧
    (∀ a : Word, spOf top ≤ a → M.getMem a = M5.getMem a) ∧ FrameW (Wr env (spOf top) L5 own5) M5 M ∧
    env.Static M ∧ M.code = m0.code

/-- The terms' cursor: `cnt` terms left from `c`, inside the terms' buffer `T`, which is freed later; the
allocator's address plus 8 in `s1`. -/
def Cur (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  r .x9 = 0xa0002010#64 ∧ (r .x18).toNat = c + 8 ∧ (r .x19).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧
    T.addr ≤ c ∧ c + 40 * cnt ≤ T.stop

/-- The loop's head: the term at `c` and `cnt - 1` after it left. -/
def H5 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M5 : MachineState) (L5 own5 : List Hole) (w8 : Word)
    (T : Hole) (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M5 L5 own5 w8 r M ∧ Cur T later c cnt r ∧ 0 < cnt ∧
    HS env L5 own5 M5 M (seqB (usizeB M5) c 40 cnt ++ later) fin

/-- The term at `c` freed, the loop's back edge. -/
def N5 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M5 : MachineState) (L5 own5 : List Hole) (w8 : Word)
    (T : Hole) (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M5 L5 own5 w8 r M ∧ Cur T later c cnt r ∧ 0 < cnt ∧
    HS env L5 own5 M5 M (seqB (usizeB M5) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Between the frees: `later` left to free. -/
def X5 (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 M5 : MachineState) (L5 own5 : List Hole) (w8 : Word)
    (later fin : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top R0 m0 M5 L5 own5 w8 r M ∧ HS env L5 own5 M5 M later fin

/-- The blocks the drops free: the two limbs', in the order the code frees them. -/
abbrev own5 (M5 : MachineState) (top : Word) : List Hole :=
  formB M5 (top + 18446744073709551344#64).toNat ++ formB M5 (top + 18446744073709551368#64).toNat

/-- The state at `pc` of `memory_cols`, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {M5 : MachineState} {L5 : List Hole} {w8 : Word}
  {Q : State rvIsa → Prop} {rest : List Frame}

set_option hygiene false in
/-- The frame's words `sp` to `sp + 40`, the two limbs' headers. -/
local notation "sp0" => top + 18446744073709551344#64
set_option hygiene false in
local notation "sp8" => top + 18446744073709551352#64
set_option hygiene false in
local notation "sp16" => top + 18446744073709551360#64
set_option hygiene false in
local notation "sp24" => top + 18446744073709551368#64
set_option hygiene false in
local notation "sp32" => top + 18446744073709551376#64
set_option hygiene false in
local notation "sp40" => top + 18446744073709551384#64

/-- **A `Form`'s header words**, as the drops' accessors read them. -/
theorem hdrW (M : MachineState) (a : Word) :
    hcap M a.toNat = (M.getMem a).toNat ∧ hptr M a.toNat = (M.getMem (a + 8#64)).toNat ∧
      hlen M a.toNat = (M.getMem (a + 16#64)).toNat :=
  ⟨by unfold hcap memNat; rw [Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat],
    Rv64mc.ProofF.Layout.DropBridge.hptr_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _),
    Rv64mc.ProofF.Layout.DropBridge.hlen_eq (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _)⟩

/-- **A free site closes a step**: after the call and the `used` update, the drop's state and the heap's state
without the freed block. -/
theorem site_step (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {r regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole}
    {rem fin : List Hole} {w8' : Word} (hst : St env top R0 m0 M5 L5 own5 w8' r M) (hat : AllocAt env.alloc M h lv)
    (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own5) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ L5, c ∉ own5 → c ∈ lv) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = M5.getMem a)
    (hC2 : regsC .x2 = spOf top) (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = spOf top → r' .x21 = 0xa0002008#64 → r' .x8 = w8 → r' .x22 = R0 .x22 →
      r' .x23 = R0 .x23 → r' .x24 = R0 .x24 → r' .x25 = R0 .x25 → r' .x26 = R0 .x26 → r' .x27 = R0 .x27 →
      St env top R0 m0 M5 L5 own5 w8 r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env L5 own5 M5 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      ∀ a : Word, spOf top ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M5.getMem a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hfr, hF, -, hcode⟩ := hst
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site F.hae (top := spOf top) hC2 (by rw [eS]; omega) le_rfl
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  exact ⟨fun r' a2 a21 a8 a22 a23 a24 a25 a26 a27 => ⟨a2, a21, a8, a22, a23, a24, a25, a26, a27,
    fun a ha => (hab a ha).trans (hfr a ha), FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode⟩, hHS,
    fun a ha => (hab a ha).trans (hfr a ha)⟩

/-- **The blocks the drops free**, the two limbs', are distinct, in use, and apart from the entry's. -/
theorem own5_ok {cbs0 cbs1 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv) (hol : ∀ b ∈ own, b ∈ live) :
    (own5 M top).Nodup ∧ (∀ c ∈ own5 M top, c ∈ lv) ∧ (own5 M top).Perm (cbs0 ++ cbs1) := by
  obtain ⟨v0, h0⟩ := hS.f0
  obtain ⟨v1, h1⟩ := hS.f1
  have p0 : (formB M (top + 18446744073709551344#64).toNat).Perm cbs0 :=
    Rv64mc.ProofF.Layout.DropBridge.formB_perm (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) h0
  have p1 : (formB M (top + 18446744073709551368#64).toNat).Perm cbs1 :=
    Rv64mc.ProofF.Layout.DropBridge.formB_perm (by
      rw [Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat, spOf, BitVec.add_assoc]; rfl) h1
  have hp : (own5 M top).Perm (cbs0 ++ cbs1) := p0.append p1
  have hn : (cbs1 ++ cbs0).Nodup := (List.nodup_append.1 hS.cnd).1
  obtain ⟨bufs, bs, -, -, hperm, -⟩ := hS.post
  refine ⟨hp.nodup_iff.2 (List.perm_append_comm.nodup_iff.1 hn), fun c hc => ?_, hp⟩
  have hc' : c ∈ cbs1 ++ cbs0 := List.perm_append_comm.mem_iff.1 (hp.mem_iff.1 hc)
  refine hperm.symm.subset (List.mem_append_right _ ((hS.cnd.mem_sdiff_iff).2 ⟨List.mem_append_left _ hc', ?_⟩))
  exact fun ho => hS.cnew c hc' (hol c ho)

set_option rv_sym.heap true in
/-- **One term** (limb `sp`, pc 200 to pc 196): its monomial's buffer freed where its capacity is not zero. -/
theorem freeTA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : H5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M)
    (hk : ∀ r' M', N5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r' M' → r' .x19 = r .x19 →
      At p i Q ret top rest 196 r' M') :
    At p i Q ret top rest 200 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩, hcnt,
    hHS⟩ := hH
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
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = M5.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = M5.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h21 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [196] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(M5.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : M5.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M5 c = [] := by
      simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [Memory.seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨rfl, h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  all_goals
    have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  · rw [eS]; omega
  all_goals
    have hz : M5.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M5 c = [⟨(M5.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (M5.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat,
        this, ite_false]
    rw [Memory.seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (M5.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (M5.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [F.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x18)).toNat = (M5.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · show (spOf top).toNat % 16 = 0
    have := F.al
    rw [eS]; omega
  · exact (F.win.after hcode).callee (by rw [eS]; omega)
  · exact (F.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS', -⟩ := site_step F ⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩ hat hn hin
      hd hlo hkp (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl h8 h22 h23 h24 h25 h26 h27, ⟨rfl, h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The terms' cursor** (limb `sp`, pc 196): to the next term (pc 200) or out (pc 224). -/
theorem nextTA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : N5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M)
    (hb : ∀ r' M', H5 env top R0 m0 M5 L5 own5 w8 T later fin (c + 40) (cnt - 1) r' M' →
      At p i Q ret top rest 200 r' M')
    (hx : ∀ r' M', X5 env top R0 m0 M5 L5 own5 w8 later fin r' M' → At p i Q ret top rest 224 r' M') :
    At p i Q ret top rest 196 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 h21
  have hC' : True → Cur T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x18 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨-, h18, h19, -⟩ := hC
    have := (r .x19).isLt
    rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [200, 224]
  · -- the last term: out
    obtain ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h19] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next term
    obtain ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h19, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨h9, e, by show (r .x19).toNat = _; rw [h19]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩

/-- **The terms' loop** (limb `sp`): from pc 200 with `cnt` terms left, every monomial freed, out at pc 224. -/
theorem loopTA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M →
      (∀ r' M', X5 env top R0 m0 M5 L5 own5 w8 later fin r' M' → At p i Q ret top rest 224 r' M') →
      At p i Q ret top rest 200 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    freeTA F hH fun r₁ M₁ hN _ => nextTA F hN
      (fun r₂ M₂ hH₂ => loopTA F cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option rv_sym.heap true in
/-- **The limb's header read** (limb `sp`, pc 176): no terms (pc 224) or the terms' loop's head (pc 200). -/
theorem headTA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 fin : List Hole} {w8' : Word} {r : Reg → Word} {M : MachineState}
    (hok : hlen M5 (sp0).toNat ≤ hcap M5 (sp0).toNat)
    (hX : X5 env top R0 m0 M5 L5 own5 w8' (formB M5 (sp0).toNat ++ (formB M5 (sp24).toNat)) fin r M)
    (hb : ∀ T r' M', H5 env top R0 m0 M5 L5 own5 (M5.getMem (sp8)) T
      (oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat)) fin
      (hptr M5 (sp0).toNat) (hlen M5 (sp0).toNat) r' M' → At p i Q ret top rest 200 r' M')
    (hx : ∀ r' M', X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp8))
      (oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat)) fin r' M' →
      At p i Q ret top rest 224 r' M') :
    At p i Q ret top rest 176 r M := by
  obtain ⟨⟨h2, h21, -, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩, hHS⟩ := hX
  have hp := F.hp
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have gk : ∀ c : Word, 18446744073709551344 ≤ c.toNat → M.getMem (top + c) = M5.getMem (top + c) := fun c h => by
    have := c.isLt
    have e1 := tn _ h
    have e0 := tn (18446744073709551344#64) (by decide)
    simp only [BitVec.toNat_ofNat] at e0
    exact hge _ (BitVec.le_def.2 (by unfold spOf; omega))
  have g8 := gk (18446744073709551352#64) (by decide)
  have g16 := gk (18446744073709551360#64) (by decide)
  obtain ⟨-, ep, el⟩ := hdrW M5 (sp0)
  rw [show sp0 + 8#64 = sp8 by rw [BitVec.add_assoc]; rfl] at ep
  rw [show sp0 + 16#64 = sp16 by rw [BitVec.add_assoc]; rfl] at el
  have hal := F.al
  have htop := F.win.top_le
  have hWs : WindowsH env top M := F.win.after hcode
  have hR := And.intro h2 h21
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [200, 224]
  · -- no terms
    have e0 : hlen M5 (sp0).toNat = 0 := by rw [el, hc]; rfl
    have eB : formB M5 (sp0).toNat ++ (formB M5 (sp24).toNat) =
        oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat) := by
      unfold formB vecB; rw [e0]; rfl
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩, Memory.hs_rem eB hHS⟩
  · -- the terms' loop
    have hl0 : hlen M5 (sp0).toNat ≠ 0 := by
      rw [el]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M5 (sp0).toNat ≠ 0 := by omega
    have eO : oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 =
        [⟨hptr M5 (sp0).toNat, alignSize (40 * hcap M5 (sp0).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M5 (sp0).toNat ++ (formB M5 (sp24).toNat) = seqB (usizeB M5) (hptr M5 (sp0).toNat) 40
        (hlen M5 (sp0).toNat) ++
          (oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat)) := by
      unfold formB vecB; rw [List.append_assoc]
    have hTm : (⟨hptr M5 (sp0).toNat, alignSize (40 * hcap M5 (sp0).toNat)⟩ : Hole) ∈
        formB M5 (sp0).toNat ++ (formB M5 (sp24).toNat) := by
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hHS hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M5 (sp0).toNat)
    refine hb _ _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩,
      ⟨rfl, ?_, ?_, hT8, by rw [eO]; exact List.mem_append_left _ (List.mem_singleton_self _), le_refl _,
        by simp only [Hole.stop]; omega⟩, by omega, Memory.hs_rem eB hHS⟩
    · show (M5.getMem (sp8) + 8#64).toNat = _
      rw [BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (M5.getMem (sp8) + 8#64 + (M5.getMem (sp16) <<< 5 + M5.getMem (sp16) <<< 3)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, Memory.sh53 (by rw [← el]; omega), ← ep, ← el,
        BitVec.toNat_ofNat]
      omega

set_option rv_sym.heap true in
/-- **The limb's terms' buffer** (limb `sp`, pc 224 to pc 250): freed where its capacity is not zero. -/
theorem bufTA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp8))
      (oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat)) fin r M)
    (hk : ∀ r' M', X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp8)) (formB M5 (sp24).toNat) fin r' M' →
      At p i Q ret top rest 250 r' M') :
    At p i Q ret top rest 224 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩, hHS⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have htop := F.win.top_le
  have al := F.al
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have g0 : M.getMem (sp0) = M5.getMem (sp0) := by
    have e1 := tn (18446744073709551344#64) (by decide)
    have e0 := tn (18446744073709551344#64) (by decide)
    simp only [BitVec.toNat_ofNat] at e0 e1
    exact hge _ (BitVec.le_def.2 (by unfold spOf; omega))
  obtain ⟨ec, ep, -⟩ := hdrW M5 (sp0)
  rw [show sp0 + 8#64 = sp8 by rw [BitVec.add_assoc]; rfl] at ep
  have hWs : WindowsH env top M := F.win.after hcode
  have hR := And.intro h2 (And.intro h21 h8)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [250] with [hL] using [free_contract F.hae F.hdea h lv'
    ⟨hptr M5 (sp0).toNat, alignSize (40 * hcap M5 (sp0).toNat)⟩]
  · have h0 : hcap M5 (sp0).toNat = 0 := by rw [ec, hc]; rfl
    have e : oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 ++ (formB M5 (sp24).toNat) =
        (formB M5 (sp24).toNat) := by
      rw [h0]; rfl
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩, Memory.hs_rem e hHS⟩
  all_goals
    have hc0 : hcap M5 (sp0).toNat ≠ 0 := by
      rw [ec]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (hcap M5 (sp0).toNat) (hptr M5 (sp0).toNat) 40 =
        [⟨hptr M5 (sp0).toNat, alignSize (40 * hcap M5 (sp0).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    obtain ⟨hTa, hTe, -, -⟩ := hs_block hae hHS (by rw [eO]; exact List.mem_cons_self ..)
    simp only at hTa hTe
    rw [eO, List.singleton_append] at hn hin hd
    have hsz := le_alignSize (40 * hcap M5 (sp0).toNat)
    have h11 : (M5.getMem (sp8)).toNat = hptr M5 (sp0).toNat := ep.symm
    have h13 : alignSize (M5.getMem (sp0) <<< 5 + M5.getMem (sp0) <<< 3).toNat =
        alignSize (40 * hcap M5 (sp0).toNat) := by
      rw [Memory.sh53 (by rw [← ec]; omega), ← ec]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F ⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩ hat hn
      hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h22 h23 h24 h25 h26 h27, hHS'⟩

set_option rv_sym.heap true in
/-- **One term** (limb `sp + 24`, pc 274 to pc 270): its monomial's buffer freed where its capacity is not zero. -/
theorem freeTB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : H5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M)
    (hk : ∀ r' M', N5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r' M' → r' .x19 = r .x19 →
      At p i Q ret top rest 270 r' M') :
    At p i Q ret top rest 274 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩, hcnt,
    hHS⟩ := hH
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
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = M5.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = M5.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h21 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [270] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(M5.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : M5.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M5 c = [] := by
      simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [Memory.seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨rfl, h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  all_goals
    have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  · rw [eS]; omega
  all_goals
    have hz : M5.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M5 c = [⟨(M5.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (M5.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat,
        this, ite_false]
    rw [Memory.seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (M5.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (M5.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [F.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x18)).toNat = (M5.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (M5.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · show (spOf top).toNat % 16 = 0
    have := F.al
    rw [eS]; omega
  · exact (F.win.after hcode).callee (by rw [eS]; omega)
  · exact (F.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS', -⟩ := site_step F ⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩ hat hn hin
      hd hlo hkp (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl h8 h22 h23 h24 h25 h26 h27, ⟨rfl, h18, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The terms' cursor** (limb `sp + 24`, pc 270): to the next term (pc 274) or out (pc 298). -/
theorem nextTB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : N5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M)
    (hb : ∀ r' M', H5 env top R0 m0 M5 L5 own5 w8 T later fin (c + 40) (cnt - 1) r' M' →
      At p i Q ret top rest 274 r' M')
    (hx : ∀ r' M', X5 env top R0 m0 M5 L5 own5 w8 later fin r' M' → At p i Q ret top rest 298 r' M') :
    At p i Q ret top rest 270 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 h21
  have hC' : True → Cur T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x18 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨-, h18, h19, -⟩ := hC
    have := (r .x19).isLt
    rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [274, 298]
  · -- the last term: out
    obtain ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h19] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next term
    obtain ⟨h9, h18, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h19, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, h8, h22, h23, h24, h25, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨h9, e, by show (r .x19).toNat = _; rw [h19]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩

/-- **The terms' loop** (limb `sp + 24`): from pc 274 with `cnt` terms left, every monomial freed, out at pc 298. -/
theorem loopTB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 : List Hole} {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H5 env top R0 m0 M5 L5 own5 w8 T later fin c cnt r M →
      (∀ r' M', X5 env top R0 m0 M5 L5 own5 w8 later fin r' M' → At p i Q ret top rest 298 r' M') →
      At p i Q ret top rest 274 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    freeTB F hH fun r₁ M₁ hN _ => nextTB F hN
      (fun r₂ M₂ hH₂ => loopTB F cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option rv_sym.heap true in
/-- **The limb's header read** (limb `sp + 24`, pc 250): no terms (pc 298) or the terms' loop's head (pc 274). -/
theorem headTB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 fin : List Hole} {w8' : Word} {r : Reg → Word} {M : MachineState}
    (hok : hlen M5 (sp24).toNat ≤ hcap M5 (sp24).toNat)
    (hX : X5 env top R0 m0 M5 L5 own5 w8' (formB M5 (sp24).toNat ++ []) fin r M)
    (hb : ∀ T r' M', H5 env top R0 m0 M5 L5 own5 (M5.getMem (sp32)) T
      (oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ []) fin
      (hptr M5 (sp24).toNat) (hlen M5 (sp24).toNat) r' M' → At p i Q ret top rest 274 r' M')
    (hx : ∀ r' M', X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp32))
      (oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ []) fin r' M' →
      At p i Q ret top rest 298 r' M') :
    At p i Q ret top rest 250 r M := by
  obtain ⟨⟨h2, h21, -, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩, hHS⟩ := hX
  have hp := F.hp
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have gk : ∀ c : Word, 18446744073709551344 ≤ c.toNat → M.getMem (top + c) = M5.getMem (top + c) := fun c h => by
    have := c.isLt
    have e1 := tn _ h
    have e0 := tn (18446744073709551344#64) (by decide)
    simp only [BitVec.toNat_ofNat] at e0
    exact hge _ (BitVec.le_def.2 (by unfold spOf; omega))
  have g8 := gk (18446744073709551376#64) (by decide)
  have g16 := gk (18446744073709551384#64) (by decide)
  obtain ⟨-, ep, el⟩ := hdrW M5 (sp24)
  rw [show sp24 + 8#64 = sp32 by rw [BitVec.add_assoc]; rfl] at ep
  rw [show sp24 + 16#64 = sp40 by rw [BitVec.add_assoc]; rfl] at el
  have hal := F.al
  have htop := F.win.top_le
  have hWs : WindowsH env top M := F.win.after hcode
  have hR := And.intro h2 h21
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [274, 298]
  · -- no terms
    have e0 : hlen M5 (sp24).toNat = 0 := by rw [el, hc]; rfl
    have eB : formB M5 (sp24).toNat ++ [] =
        oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ [] := by
      unfold formB vecB; rw [e0]; rfl
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩, Memory.hs_rem eB hHS⟩
  · -- the terms' loop
    have hl0 : hlen M5 (sp24).toNat ≠ 0 := by
      rw [el]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M5 (sp24).toNat ≠ 0 := by omega
    have eO : oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 =
        [⟨hptr M5 (sp24).toNat, alignSize (40 * hcap M5 (sp24).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M5 (sp24).toNat ++ [] = seqB (usizeB M5) (hptr M5 (sp24).toNat) 40
        (hlen M5 (sp24).toNat) ++
          (oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ []) := by
      unfold formB vecB; rw [List.append_assoc]
    have hTm : (⟨hptr M5 (sp24).toNat, alignSize (40 * hcap M5 (sp24).toNat)⟩ : Hole) ∈
        formB M5 (sp24).toNat ++ [] := by
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hHS hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M5 (sp24).toNat)
    refine hb _ _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS, hcode⟩,
      ⟨rfl, ?_, ?_, hT8, by rw [eO]; exact List.mem_append_left _ (List.mem_singleton_self _), le_refl _,
        by simp only [Hole.stop]; omega⟩, by omega, Memory.hs_rem eB hHS⟩
    · show (M5.getMem (sp32) + 8#64).toNat = _
      rw [BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (M5.getMem (sp32) + 8#64 + (M5.getMem (sp40) <<< 5 + M5.getMem (sp40) <<< 3)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, Memory.sh53 (by rw [← el]; omega), ← ep, ← el,
        BitVec.toNat_ofNat]
      omega

set_option rv_sym.heap true in
/-- **The limb's terms' buffer** (limb `sp + 24`, pc 298 to pc 324): freed where its capacity is not zero. -/
theorem bufTB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {own5 fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp32))
      (oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ []) fin r M)
    (hk : ∀ r' M', X5 env top R0 m0 M5 L5 own5 (M5.getMem (sp32)) [] fin r' M' →
      At p i Q ret top rest 324 r' M') :
    At p i Q ret top rest 298 r M := by
  obtain ⟨⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩, hHS⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have htop := F.win.top_le
  have al := F.al
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have g0 : M.getMem (sp24) = M5.getMem (sp24) := by
    have e1 := tn (18446744073709551368#64) (by decide)
    have e0 := tn (18446744073709551344#64) (by decide)
    simp only [BitVec.toNat_ofNat] at e0 e1
    exact hge _ (BitVec.le_def.2 (by unfold spOf; omega))
  obtain ⟨ec, ep, -⟩ := hdrW M5 (sp24)
  rw [show sp24 + 8#64 = sp32 by rw [BitVec.add_assoc]; rfl] at ep
  have hWs : WindowsH env top M := F.win.after hcode
  have hR := And.intro h2 (And.intro h21 h8)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [324] with [hL] using [free_contract F.hae F.hdea h lv'
    ⟨hptr M5 (sp24).toNat, alignSize (40 * hcap M5 (sp24).toNat)⟩]
  · have h0 : hcap M5 (sp24).toNat = 0 := by rw [ec, hc]; rfl
    have e : oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 ++ [] =
        [] := by
      rw [h0]; rfl
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩, Memory.hs_rem e hHS⟩
  all_goals
    have hc0 : hcap M5 (sp24).toNat ≠ 0 := by
      rw [ec]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (hcap M5 (sp24).toNat) (hptr M5 (sp24).toNat) 40 =
        [⟨hptr M5 (sp24).toNat, alignSize (40 * hcap M5 (sp24).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    obtain ⟨hTa, hTe, -, -⟩ := hs_block hae hHS (by rw [eO]; exact List.mem_cons_self ..)
    simp only at hTa hTe
    rw [eO, List.singleton_append] at hn hin hd
    have hsz := le_alignSize (40 * hcap M5 (sp24).toNat)
    have h11 : (M5.getMem (sp32)).toNat = hptr M5 (sp24).toNat := ep.symm
    have h13 : alignSize (M5.getMem (sp24) <<< 5 + M5.getMem (sp24) <<< 3).toNat =
        alignSize (40 * hcap M5 (sp24).toNat) := by
      rw [Memory.sh53 (by rw [← ec]; omega), ← ec]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F ⟨h2, h21, h8, h22, h23, h24, h25, h26, h27, hge, hF, hS', hcode⟩ hat hn
      hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h22 h23 h24 h25 h26 h27, hHS'⟩

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
