/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Inner

  The innermost loop of the drop of `Vec<Vec<Form>>`: a `Form`'s terms, each `(Vec<usize>, E)` of 40 bytes, whose
  monomial's buffer is freed where its capacity is not zero (labels 51 to 64; the cursor `s4` is the term's
  address plus 8, `s0` the end). `inner_free` steps one term from label 53 to label 51, `inner_next` the cursor
  from label 51 to label 53 or out to label 65, and `inner_loop` is the loop by induction on the terms left.

  ## Main definitions

  * `Fx`, `St`, `Same`, `H3`, `N3`, `X3`

  ## Main results

  * `seqB_pos`, `le_alignSize`, `hs_block`, `site_step`: a drop site's free closing a part
  * `inner_free`, `inner_next`, `inner_loop`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.State
import Rv64mc.Tactic.SymT
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Tmpl

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Core.Ptr.DropGlueVecVecForm (Link tmpl)

/-- The drop's fixed facts: the template (`G.tmplG`, outer stride `2^(k+1) + 2^k`), its links, `deallocate`'s
contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (k needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (G.tmplG L k)
  hk : k = 3 ∨ k = 4
  hL : L.WF p
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 128 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- Every loop state's facts: `sp`, the allocator's static in `s5` and its `HoleList` in `s2`, the frame's words as
after the prologue (`M1`), the memory outside the write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 0xffffffffffffff80#64 ∧ r .x21 = 0xa0002008#64 ∧ r .x18 = 0xa0002010#64 ∧
    (∀ a : Word, top.toNat - 128 ≤ a.toNat → a.toNat < top.toNat → M.getMem a = M1.getMem a) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The registers of the outer loops, kept by the inner ones. -/
def Same (r r' : Reg → Word) : Prop :=
  r' .x9 = r .x9 ∧ r' .x19 = r .x19 ∧ r' .x22 = r .x22 ∧ r' .x23 = r .x23 ∧ r' .x24 = r .x24 ∧ r' .x25 = r .x25 ∧
    r' .x26 = r .x26 ∧ r' .x27 = r .x27

theorem Same.refl (r : Reg → Word) : Same r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {r r' r'' : Reg → Word} (h : Same r r') (h' : Same r' r'') : Same r r'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8⟩

/-- The terms' cursor: `cnt` terms left from `c`, inside the terms' buffer `T`, which is freed later. -/
def Cur3 (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x20).toNat = c + 8 ∧ (r .x8).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop

/-- The inner loop at label 53: the term at `c` and `cnt - 1` after it left. -/
def H3 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (T : Hole) (later fin : List Hole)
    (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur3 T later c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (usizeB m0) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 51. -/
def N3 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (T : Hole) (later fin : List Hole)
    (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur3 T later c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (usizeB m0) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term freed, label 65. -/
def X3 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (later fin : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ HS env live own m0 M later fin

/-- The state at `pc` of the drop, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {k : Nat} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

theorem seqB_pos {f : Nat → List Hole} {c sz n : Nat} (hn : 0 < n) :
    seqB f c sz n = f c ++ seqB f (c + sz) sz (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

theorem le_alignSize (x : Nat) : x ≤ alignSize x := by
  unfold alignSize
  exact (le_max_left x minSize).trans (le_alignUp _ 8 (by norm_num))

/-- A block to free lies in the heap, 8-aligned, at least a header. -/
theorem hs_block (hae : env.alloc = AllocEnv.image) {M : MachineState} {rem fin : List Hole}
    (hH : HS env live own m0 M rem fin) {b : Hole} (hb : b ∈ rem) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 := by
  obtain ⟨h, lv, hat, -, hin, -⟩ := hH
  have hk := hat.1.2.2.1.block b (hin b hb).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop, minSize] at hbot htp hk
  omega

/-- **A drop site's free closes a part**: after the call and the `used` update, the loop's state and the heap's
state without the freed block. -/
theorem site_step (F : Fx env p i L k needD top m0) {r regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {rem fin : List Hole} (hst : St env top live own m0 M1 r M)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hC2 : regsC .x2 = top + 0xffffffffffffff80#64) (h10 : regsC .x10 = 0xa0002010#64)
    (h11 : (regsC .x11).toNat = b.addr) (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = top + 0xffffffffffffff80#64 → r' .x21 = 0xa0002008#64 →
      r' .x18 = 0xa0002010#64 → St env top live own m0 M1 r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  obtain ⟨-, -, -, hfr, hF, -, hcode⟩ := hst
  have hroom := F.room
  have hb : b ∈ lv := (hin b (by simp)).1
  obtain ⟨hA, hw⟩ := free_step F.hae hat hb h10 h11 h13 hf hpost
  have hsp : (top + 0xffffffffffffff80#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hC2, hsp] at hw
  obtain ⟨hHS, hWr⟩ := hs_next (sp := top + 0xffffffffffffff80#64) (top := top) (by rw [hsp]; omega) hat hn hin hd
    hlo hkp hA (by rw [hsp]; exact hw)
  have hae := F.hae
  have hsl := env.stat_le_stack
  have hok := env.alloc_ok
  have hlay := env.layout
  unfold AllocEnv.Ok at hok
  rw [hae] at hsl hok hlay
  simp only [AllocEnv.image] at hsl hok hlay
  refine ⟨fun r' h2' h21' h18' => ⟨h2', h21', h18', fun a h1 h2 => ?_, FrameW.trans hF hWr fun _ h => h, ?_, ?_⟩,
    hHS⟩
  · rw [← hfr a h1 h2]
    by_contra hne
    have := hw a hne
    rw [hae] at this; simp only [AllocEnv.image] at this
    rcases this with h | h | h <;> omega
  · refine env.static_setMem hS1 ?_
    have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega
  · rw [MachineState.code_setMem, hc1, hcode]

set_option rv_sym.heap true in
/-- **One term** (label 53 to 51): its monomial's buffer freed where its capacity is not zero. -/
theorem inner_free (F : Fx env p i L k needD top m0) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H3 env top live own m0 M1 T later fin c cnt r M)
    (hk : ∀ r' M', N3 env top live own m0 M1 T later fin c cnt r' M' → Same r r' → At p i Q ret top rest 102 r' M') :
    At p i Q ret top rest 106 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, ⟨h20, h8, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block T (hin T (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  rw [F.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hp := F.hp
  have he0 : True → r .x20 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x20 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h20, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = m0.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = m0.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h21 h18)
  unfold At
  rv_introT hR
  rv_symT hp stop [102] with [hL] using [free_contract F.hae F.hD h lv
    ⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : m0.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB m0 c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, ⟨h20, h8, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · exact hS
  all_goals
    have hz : m0.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB m0 c = [⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (m0.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (8 * (m0.getMem (BitVec.ofNat 64 c)).toNat)
    have hsh : (m0.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (m0.getMem (BitVec.ofNat 64 c)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x20)).toNat = (m0.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (m0.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := site_step F ⟨h2, h21, h18, hfr, hF, hS, hcode⟩ hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl, ⟨h20, h8, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The terms' cursor** (label 51): to the next term (label 53) or out (label 65). -/
theorem inner_next (F : Fx env p i L k needD top m0) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N3 env top live own m0 M1 T later fin c cnt r M)
    (hb : ∀ r' M', H3 env top live own m0 M1 T later fin (c + 40) (cnt - 1) r' M' → Same r r' →
      At p i Q ret top rest 106 r' M')
    (hx : ∀ r' M', X3 env top live own m0 M1 later fin r' M' → Same r r' → At p i Q ret top rest 130 r' M') :
    At p i Q ret top rest 102 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h21 h18)
  have hC' : True → Cur3 T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x20 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h20, h8, -⟩ := hC
    have := (r .x8).isLt
    rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symT hp stop [106, 130]
  · -- the last term: out
    obtain ⟨h20, h8, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h8] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hHS⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- the next term
    obtain ⟨h20, h8, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h8, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x8).toNat = _; rw [h8]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The inner loop**: from label 53 with `cnt` terms left, every monomial freed, out at label 65. -/
theorem inner_loop (F : Fx env p i L k needD top m0) {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H3 env top live own m0 M1 T later fin c cnt r M →
      (∀ r' M', X3 env top live own m0 M1 later fin r' M' → Same r r' → At p i Q ret top rest 130 r' M') →
      At p i Q ret top rest 106 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    inner_free F hH fun r₁ M₁ hN hs₁ => inner_next F hN
      (fun r₂ M₂ hH₂ hs₂ => inner_loop F cnt (c + 40) r₂ M₂ hH₂ fun r₃ M₃ hX hs₃ =>
        hx r₃ M₃ hX ((hs₁.trans hs₂).trans hs₃))
      fun r₂ M₂ hX hs₂ => hx r₂ M₂ hX (hs₁.trans hs₂)

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.inner_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inner_free

end Rv64mc.ProofF.Drop.VecVecForm
