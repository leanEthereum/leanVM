/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Sep

  **After the drops, the separator's term** (labels 217 to 240): the heap's state after `operands`' drop back in
  `HC` (`s5_of`, over the entry's blocks but `operands`', with the concatenation's beside), then
  `constant(SEP_BYTECODE)`'s one-term buffer allocated into the slot `sp + 32` (`allocate_first_fit`, halting on
  `Err`), `used` updated, the term stored, and the first `col`'s arguments set, to the call at label 241.

  ## Main definitions

  * `S5`, `S6`

  ## Main results

  * `s5_of`, `sep`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.D2

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame allocAt_setMem KeepA keepA_out keepA_live)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- **The state after the drops before `counted`** (label 217): `HC` over the entry's blocks but `operands`', the
concatenation's blocks `B` beside (its buffer at `cp`, then its `Form`s' `sbs`), at its full cost; its `Form`s at
`cp`, its pointer and length in `s1` and `s2`, `count`, its capacity and the `Flushes` pointer in the frame. -/
structure S5 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live obs : List Hole) (τ : Nat)
    (operands : List Form) (B sbs : List Hole) (cp : Word) (R : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands)) B M g lv
  eB : B = ⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ :: sbs
  cvs : FormSliceAtH M cp ([headF R0] ++ operands) sbs
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = cp
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r24 : R .x24 = 0xa0002008#64
  s8 : M.getMem (top + 18446744073709551416#64) = R0 .x11
  s16 : M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)
  s24 : M.getMem (top + 18446744073709551432#64) = R0 .x10

/-- **The state at the first `col` call** (label 241): the separator's one-term buffer `⟨q, 40⟩` allocated and its
term stored (`HC` at its cost too), the call's arguments `(sp + 56, 0, 0)`, the rest as in `S5`. -/
structure S6 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live obs : List Hole) (τ : Nat)
    (operands : List Form) (B sbs : List Hole) (cp : Word) (q : Nat) (R : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands) + 40) (⟨q, 40⟩ :: B) M g lv
  eB : B = ⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ :: sbs
  cvs : FormSliceAtH M cp ([headF R0] ++ operands) sbs
  term : TermAtH M (BitVec.ofNat 64 q) ([], Model.sepBytecodeRust) []
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  qb : env.alloc.bottom ≤ q ∧ q + 40 ≤ env.alloc.top ∧ q % 8 = 0
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = cp
  r10 : R .x10 = spOf top + 56#64
  r11 : R .x11 = 0#64
  r12 : R .x12 = 0#64
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r21 : R .x21 = BitVec.ofNat 64 q
  r24 : R .x24 = 0xa0002008#64
  s8 : M.getMem (top + 18446744073709551416#64) = R0 .x11
  s16 : M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)
  s24 : M.getMem (top + 18446744073709551432#64) = R0 .x10

/-- **The separator and the two `col`s fit `bytecode`'s peak.** -/
theorem pf_sep (f : Flushes) (operands : List Form) (R0 : Reg → Word) :
    64 + concatP (ssOf R0 operands) + 40 + colP + colP ≤ PF f operands R0 := by
  have a24 : alignSize 24 = 24 := by decide
  have a40 : alignSize 40 = 40 := by decide
  unfold PF bytecodeP ssOf headF
  simp only [GenF.Layouts.Form.byteSize, GenF.Layouts.VecUsizeE.byteSize, a24, a40]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The heap's state after `operands`' drop is `HC` again** (label 217): from the drops' snapshot `DS` and `X`
with nothing left to free, over the entry's blocks but `operands`', the concatenation's beside. -/
theorem s5_of (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {q0 q1 : Nat} {Ms : MachineState} {g : LHeap} {Ls B : List Hole} {r : Reg → Word} {M : MachineState}
    (hD : DS env top ret R0 m0 live τ operands obs q0 q1 Ms g Ls B)
    (hX : X env top m0 Ms Ls (own2 Ms R0 q0 q1) (Ms.getMem (top + 18446744073709551448#64))
      (BitVec.ofNat 64 (operands.length + 1)) [] (Ls.diff (own2 Ms R0 q0 q1)) r M) :
    ∃ sbs g', S5 env top ret R0 m0 live obs τ operands B sbs (Ms.getMem (top + 18446744073709551448#64)) r M g'
      (Ls.diff (own2 Ms R0 q0 q1)) := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h, lv, hat, -, -, hd, hlo, hkp⟩⟩ := hX
  rw [List.diff_nil] at hd
  subst hd
  have hstk := F.stkD
  have hlim := F.win.stackLimit_ge
  have hlt := F.len_lt
  obtain ⟨g0, hA0, hol, hτ0⟩ := F.hheap
  obtain ⟨hown, hownd, -, -, -⟩ := F.pre
  have hobl : ∀ b ∈ obs, b ∈ live := fun b hb => hol b (by rw [hown]; exact List.mem_append_right _ hb)
  have hfp := Rv64mc.ProofF.Layout.DropBridge.formsB_perm_of hD.ops
  have hLsn : Ls.Nodup := canon_nodup hD.hc.mem.1.2.2.1
  have hnd2 := hD.hc.perm.nodup_iff.1 hLsn
  have hliven : live.Nodup := canon_nodup hA0.1.2.2.1
  have hBn : ∀ b ∈ B, b ∉ live := fun b hb => (hD.hc.new b (List.mem_append_left _ hb)).1
  have hqn : ∀ b ∈ ([⟨q1, 40⟩, ⟨q0, 24⟩] : List Hole), b ∉ live := fun b hb =>
    (hD.hc.new b (List.mem_append_right _ hb)).1
  have hBq : ∀ b ∈ B, b ∉ ([⟨q1, 40⟩, ⟨q0, 24⟩] : List Hole) := fun b hb hq =>
    (List.nodup_append.1 (List.nodup_append.1 hnd2).1).2.2 b hb b hq rfl
  have hmem : ∀ b, b ∈ Ls.diff (own2 Ms R0 q0 q1) ↔ b ∈ B ∨ (b ∈ live ∧ b ∉ obs) := fun b => by
    rw [hLsn.mem_sdiff_iff, hD.hc.perm.mem_iff, own2, List.mem_append, List.mem_append, List.mem_append,
      hfp.mem_iff]
    constructor
    · rintro ⟨(h1 | h1) | h1, hn⟩
      · exact .inl h1
      · exact absurd (.inl h1) hn
      · exact .inr ⟨h1, fun h' => hn (.inr h')⟩
    · rintro (h1 | ⟨h1, h3⟩)
      · exact ⟨.inl (.inl h1), fun h' => h'.elim (hBq b h1) fun h'' => hBn b h1 (hobl b h'')⟩
      · exact ⟨.inr h1, fun h' => h'.elim (fun h'' => hqn b h'' h1) h3⟩
  have hperm : (Ls.diff (own2 Ms R0 q0 q1)).Perm (B ++ live.diff obs) := by
    refine (List.perm_ext_iff_of_nodup hLsn.diff (List.nodup_append.2 ⟨(List.nodup_append.1
      (List.nodup_append.1 hnd2).1).1, hliven.diff, fun a ha b hb e => ?_⟩)).2 fun b => ?_
    · subst e; exact hBn a ha ((hliven.mem_sdiff_iff).1 hb).1
    · rw [hmem, List.mem_append, hliven.mem_sdiff_iff]
  have hkp' : ∀ c ∈ B, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a := fun c hc a ha =>
    hkp c ((hmem c).2 (.inl hc)) a ha
  -- the concatenation's vector, as a slice
  obtain ⟨cap, ptr, buf, eb, hc0, hp8, -, hle, hlt', hov, hbuf, hel, he, hBe⟩ := hD.vec
  have hcap : cap = operands.length + 1 := by
    have e := hD.cap
    rw [show cvOf top + BitVec.ofNat 64 GenF.Layouts.Vec.cap = cvOf top by simp] at hc0
    rw [hc0] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  subst hcap
  have hptr : ptr = Ms.getMem (top + 18446744073709551448#64) := by
    rw [← hp8, cvOf, BitVec.add_assoc]; rfl
  subst hptr
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b0, rfl, hb1, hb2⟩
  · simp only [GenF.Layouts.Form.byteSize] at h0; omega
  have hb0 : b0 = ⟨(Ms.getMem (top + 18446744073709551448#64)).toNat, alignSize (24 * (operands.length + 1))⟩ := by
    cases b0; simp only [GenF.Layouts.Form.byteSize] at hb1 hb2; rw [hb1, hb2]
  subst hb0
  have hlen1 : ([headF R0] ++ operands).length = operands.length + 1 := by simp
  have hb0B : (⟨(Ms.getMem (top + 18446744073709551448#64)).toNat, alignSize (24 * (operands.length + 1))⟩ : Hole)
      ∈ B := by rw [hBe]; simp
  have hsz := le_alignSize (24 * (operands.length + 1))
  have hov' : (Ms.getMem (top + 18446744073709551448#64)).toNat + 24 * ([headF R0] ++ operands).length < 2 ^ 64 := by
    rw [hlen1]; simp only [GenF.Layouts.Form.byteSize] at hov; omega
  have hsl : FormSliceAtH Ms (Ms.getMem (top + 18446744073709551448#64)) ([headF R0] ++ operands) eb.flatten :=
    ⟨eb, by simpa using hov', hel, he, rfl⟩
  obtain ⟨ebs', hov2, harr, hfl⟩ := formSliceAtH_arr hsl
  have hcvs : FormSliceAtH M (Ms.getMem (top + 18446744073709551448#64)) ([headF R0] ++ operands) eb.flatten := by
    rw [hfl]
    refine FormSliceAtH.of_arr hov2 (harr.keepF hov2 fun y hy => ?_)
    rcases hy with ⟨h1, h3⟩ | ⟨b, hb, hm⟩
    · refine hkp' _ hb0B y ?_
      simp only [Hole.Mem, Hole.stop]; rw [hlen1] at h3; omega
    · exact hkp' b (by rw [hBe]; exact List.mem_cons_of_mem _ (hfl ▸ hb)) y hm
  -- the frame
  have hstkn : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have hge : ∀ a : Word, top.toNat - 208 ≤ a.toNat → M.getMem a = Ms.getMem a := fun a ha =>
    hfr a (BitVec.le_def.2 (by rw [hstkn]; omega))
  have hframe : FrameW (StepW env (live.diff obs) top) m0 M := by
    refine FrameW.trans (W' := Wr env (spOf top) Ls (own2 Ms R0 q0 q1))
      (fun a ha => hD.hc.frame a fun h' => ha (h'.mono (fun b hb => ((hliven.mem_sdiff_iff).1 hb).1) le_rfl))
      hF fun a ha => ?_
    rcases ha with ⟨h1, h3⟩ | h1 | h1 | ⟨h1, h3, hp⟩
    · exact StepW.stack h1 (by rw [hstkn] at h3; omega)
    · exact h1.elim
    · exact StepW.static h1.1 h1.2
    · refine StepW.free h1 h3 fun b hb hm => hp ⟨b, ?_, ?_, hm⟩
      · exact hD.hc.perm.mem_iff.2 (List.mem_append_right _ ((hliven.mem_sdiff_iff).1 hb).1)
      · have hb' := (hliven.mem_sdiff_iff).1 hb
        rw [own2, List.mem_append, hfp.mem_iff]
        exact fun h' => h'.elim (fun h'' => hqn b h'' hb'.1) hb'.2
  have e8 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have hHC : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands)) B M h
      (Ls.diff (own2 Ms R0 q0 q1)) := by
    refine ⟨hat, hperm, fun b hb => ⟨fun h' => hBn b hb ((hliven.mem_sdiff_iff).1 h').1,
      (hD.hc.new b (List.mem_append_left _ hb)).2⟩, ?_, hframe,
      saved_keep (by omega) hD.hc.saved fun a h1 _ => hge a (by omega), hS, hcode⟩
    refine Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hat (fun b hb hbl => ?_)
      fun b _ hbl => (F.live_bound hbl).2.2.1
    rcases (hmem b).1 hb with h1 | ⟨h1, -⟩
    · exact (hD.hc.new b (List.mem_append_left _ h1)).2
    · exact absurd h1 hbl
  exact ⟨eb.flatten, h, hHC, by rw [hBe]; rfl, hcvs, h2, h8, h9, h18, h24,
    by rw [hge _ (by rw [e8]; omega)]; exact hD.s8, by rw [hge _ (by rw [e16]; omega)]; exact hD.s16,
    by rw [hge _ (by rw [e24]; omega)]; exact hD.s24⟩

set_option hygiene false in
/-- Two words of `sepB`'s stores apart, by their numbers. -/
local macro "nevM" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; simp only [eQ8, eQ16, eQ24, eQ32, hq, eAn]; omega))

set_option hygiene false in
/-- A word of `sepB`'s final memory, read through its stores. -/
local macro "rd" : tactic => `(tactic| (
  rw [hM]; simp (disch := nevM) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **The separator's term stored** (labels 226 to 240) after the allocation of its one-term buffer `⟨q, 40⟩`, the
`used` counter raised, the first `col`'s arguments set, to the call at label 241. -/
theorem sepB (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {B sbs : List Hole} {cp : Word} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S5 env top ret R0 m0 live obs τ operands B sbs cp R M g lv) {m1 : MachineState} {g' : LHeap} {q : Nat}
    (hN : AffNew env g lv (τ + (64 + concatP (ssOf R0 operands))) 40 8 q g' (cvOf top).toNat 2684362760#64 m1)
    (hf1 : ∀ a, ¬(StepW env lv (spOf top) a ∨ a = cvOf top ∨ a = cvOf top + 8 ∨ a = cvOf top + 16) →
      m1.getMem a = M.getMem a) (hst1 : env.Static m1) (hcd1 : m1.code = M.code) {R2 : Reg → Word}
    (h2 : R2 .x2 = top + 18446744073709551408#64) (h8 : R2 .x8 = 2684362768#64) (h9 : R2 .x9 = cp)
    (h18 : R2 .x18 = BitVec.ofNat 64 (operands.length + 1)) (h19 : R2 .x19 = 8#64) (h24 : R2 .x24 = 2684362760#64)
    (hk : ∀ R' M' g' lv', S6 env top ret R0 m0 live obs τ operands B sbs cp q R' M' g' lv' →
      R' .x1 = L.s14.hi → At p i Q ret top rest 483 R' M') :
    At p i Q ret top rest 452 R2 m1 := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkS
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top m1 := hw.after (hcd1.trans hS.hc.code)
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hq : (m1.getMem (top + 18446744073709551440#64)).toNat = q := hN.ptr _ rfl
  have hNd := hN.done (top + 18446744073709551456#64) (by rw [e160, cvOf, e176]; omega)
  have a40 : alignSize 40 = 40 := by decide
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hq8 := hNd.al8
  rw [a40] at hqhi
  have hR := And.intro h2 (And.intro h19 h24)
  unfold At
  rv_introT hR
  rv_symTH hp stop [483] with [hL]
  generalize hQ : m1.getMem (top + 18446744073709551440#64) = Qw at hq ⊢
  have hql : q < 2 ^ 64 := by omega
  have eQ0 : Qw = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
  have eQ8 : (Qw + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ16 : (Qw + 16#64).toNat = q + 16 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ24 : (Qw + 24#64).toNat = q + 24 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ32 : (Qw + 32#64).toNat = q + 32 := by rw [toNat_add_ofNat (by omega), hq]
  have eAn : (2684362760#64 : Word).toNat = 2684362760 := rfl
  generalize hMa : m1.setMem 2684362760#64
    (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551456#64)) = Ma at hNd ⊢
  set M2 := ((((Ma.setMem Qw 0#64).setMem (Qw + 8#64) 8#64).setMem (Qw + 16#64) 0#64).setMem (Qw + 24#64)
    4#64).setMem (Qw + 32#64) 0#64 with hM
  clear_value M2
  -- the words the stores miss
  have kM : ∀ y : Word, (y.toNat < q ∨ q + 40 ≤ y.toNat) → M2.getMem y = Ma.getMem y := fun y h1 => by
    rw [hM]
    simp (disch := nevM) only [MachineState.getMem_setMem_ne]
  have kMa : ∀ y : Word, y.toNat ≠ 2684362760 → Ma.getMem y = m1.getMem y := fun y h1 => by
    rw [← hMa, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eAn]; exact h1))]
  have hFr : FrameW (fun a => (⟨q, 40⟩ : Hole).Mem a.toNat) Ma M2 := fun a ha =>
    kM a (by simp only [Hole.Mem, Hole.stop] at ha; omega)
  have hA' : AllocAt env.alloc M2 g' (⟨q, 40⟩ :: lv) :=
    allocAt_frame (a40 ▸ hNd.mem) hFr fun a ha => hNd.keepA (a40 ▸ ha)
  have hC := hS.hc
  have hlive : ∀ b ∈ live.diff obs, b ∈ lv := fun b hb => hC.perm.mem_iff.2 (List.mem_append_right _ hb)
  have hstw : ∀ a, StepW env lv (spOf top) a → StepW env (live.diff obs) top a := fun a h =>
    h.mono hlive (by rw [show (spOf top).toNat = top.toNat - 208 from eS]; omega)
  have hA0 : ∀ a : Word, a.toNat = 2684362760 → StepW env (live.diff obs) top a := fun a h =>
    StepW.static (le_of_eq (by rw [i1, h])) (by rw [h, i1, i2]; decide)
  have hslot : ∀ a : Word, (a = cvOf top ∨ a = cvOf top + 8 ∨ a = cvOf top + 16) →
      top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152 := fun a h => by
    rcases h with rfl | rfl | rfl
    · rw [cvOf, e176]; omega
    · rw [BitVec.toNat_add, cvOf, e176]; simp; omega
    · rw [BitVec.toNat_add, cvOf, e176]; simp; omega
  -- the words of the blocks in use before, and the frame's words outside the slot
  have hkb : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat → M2.getMem y = M.getMem y := fun b hb y hy => by
    have hbb := Rv64mc.ProofF.Shared.alloc_block_bd hae hC.mem hb
    have hd := live_disj hA' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb)
      (fun h => hNd.fresh (by rw [a40, h]; exact hb))
    simp only [Hole.Mem, Hole.stop, Disj] at hy hd
    rw [kM y (by omega), kMa y (by omega)]
    refine hf1 y fun h => ?_
    rcases h with h | h
    · rcases h with ⟨h4, -⟩ | h4 | h4 | ⟨-, -, hp'⟩
      · have := env.layout; omega
      · exact h4
      · omega
      · exact hp' ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · have := hslot y h; omega
  have hks : ∀ y : Word, top.toNat - 208 ≤ y.toNat → (y.toNat < top.toNat - 176 ∨ top.toNat - 152 ≤ y.toNat) →
      y.toNat < 2 ^ 64 → M2.getMem y = M.getMem y := fun y h1 h3 _ => by
    rw [kM y (by omega), kMa y (by omega)]
    refine hf1 y fun h => ?_
    rcases h with h | h
    · rcases h with ⟨-, h4⟩ | h4 | h4 | h4
      · rw [eS] at h4; omega
      · exact h4
      · omega
      · omega
    · have := hslot y h; omega
  have hqS : (⟨q, 40⟩ : Hole).stop ≤ τ + (64 + concatP (ssOf R0 operands) + 40) := by
    have h5 := hNd.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have h6 := hNd.top
    simp only [Hole.stop, a40] at h5 h6 ⊢
    omega
  have hHC : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands) + 40) (⟨q, 40⟩ :: B) M2 g'
      (⟨q, 40⟩ :: lv) := by
    refine ⟨hA', hC.perm.cons _, fun b hb => ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hb with rfl | h
      · exact ⟨fun hl' => hNd.fresh (by rw [a40]; exact hlive _ hl'), hqS⟩
      · have := hC.new b h; exact ⟨this.1, by omega⟩
    · have h6 := hNd.top; rw [a40] at h6; omega
    · have hq1 : ¬ (⟨q, 40⟩ : Hole).Mem a.toNat := fun h => ha (hstw a (hNd.stepW (a40 ▸ h)))
      rw [hFr a hq1, kMa a (fun h => ha (hA0 a h)), hf1 a ?_, hC.frame a ha]
      rintro (h | h)
      · exact ha (hstw a h)
      · have := hslot a h; exact ha (StepW.stack (by omega) (by omega))
    · exact saved_keep (by omega) hC.saved fun a h3 h4 => hks a (by omega) (.inr (by omega)) a.isLt
    · refine env.static_frameW (hMa ▸ env.static_setMem hst1
        (by have hWF := hw.winFacts; unfold WinFacts at hWF; rw [eAn]; omega))
        hFr fun a ha => ?_
      have := env.heap_le_static
      have := env.layout
      simp only [Hole.Mem, Hole.stop] at ha; omega
    · rw [hM, ← hMa]; simp only [MachineState.code_setMem]; exact hcd1.trans hC.code
  have hcvs : FormSliceAtH M2 cp ([headF R0] ++ operands) sbs := by
    obtain ⟨ebv, hp', harr, rfl⟩ := formSliceAtH_arr hS.cvs
    have hb0 : (⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ : Hole) ∈ lv :=
      hC.perm.mem_iff.2 (List.mem_append_left _ (by rw [hS.eB]; exact List.mem_cons_self ..))
    have hsz := le_alignSize (24 * (operands.length + 1))
    refine FormSliceAtH.of_arr hp' (harr.keepF hp' fun y hy => ?_)
    rcases hy with ⟨h3, h4⟩ | ⟨b, hb, hm⟩
    · refine hkb _ hb0 y ?_
      simp only [Hole.Mem, Hole.stop, List.length_append, List.length_singleton] at h4 ⊢; omega
    · exact hkb b (hC.perm.mem_iff.2 (List.mem_append_left _ (by rw [hS.eB]; exact List.mem_cons_of_mem _ hb)))
        y hm
  have e8 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have hlim : (Model.limbs Model.sepBytecodeRust) = (4#64, 0#64) := by
    unfold Model.sepBytecodeRust
    rw [Model.ofLimbsW, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec, BF64.toBitVec_ofBitVec]
  have h0 : M2.getMem Qw = 0#64 := by rd
  have hterm : TermAtH M2 Qw ([], Model.sepBytecodeRust) [] :=
    Memory.cstTerm (w := 8#64) h0 (by rd) (by rd) (by rw [hlim]; rd) (by rw [hlim]; rd)
  rw [eQ0] at hterm h0
  refine hk _ M2 g' (⟨q, 40⟩ :: lv) ⟨hHC, hS.eB, hcvs, hterm, h0, ⟨hqlo, hqhi, hq8⟩, Tactic.rf_get_x2 ..,
    (Tactic.rf_get_x8 ..).trans h8, (Tactic.rf_get_x9 ..).trans h9,
    by rw [Tactic.rf_get_x10, spOf, BitVec.add_assoc]; rfl, Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..,
    (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x21 ..).trans eQ0, Tactic.rf_get_x24 .., ?_, ?_, ?_⟩
    (Tactic.rf_get_x1 ..)
  · rw [hks _ (by rw [e8]; omega) (.inl (by rw [e8]; omega)) (BitVec.isLt _)]; exact hS.s8
  · rw [hks _ (by rw [e16]; omega) (.inl (by rw [e16]; omega)) (BitVec.isLt _)]; exact hS.s16
  · rw [hks _ (by rw [e24]; omega) (.inl (by rw [e24]; omega)) (BitVec.isLt _)]; exact hS.s24

set_option rv_sym.heap true in
/-- **The separator's one-term buffer** (labels 217 to 225): `allocate_first_fit` of 40 bytes into the slot
`sp + 32`; on `Err` the halt, out of room for `bytecode`'s peak. -/
theorem sep (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {B sbs : List Hole} {cp : Word} {R : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hS : S5 env top ret R0 m0 live obs τ operands B sbs cp R M g lv)
    (hk : ∀ q R' M' g' lv', S6 env top ret R0 m0 live obs τ operands B sbs cp q R' M' g' lv' →
      R' .x1 = L.s14.hi → At p i Q ret top rest 483 R' M') :
    At p i Q ret top rest 434 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkS
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  have hC := hS.hc
  have hWs : WindowsH env top M := hw.after hC.code
  have hst := hC.static
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := lv) hC.hi eA
  have hA' := AllocAtS.intro hC.mem
  have hH := F.hhalt
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hsl := hw.stackLimit_ge
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have hR := And.intro hS.r2 (And.intro hS.r8 hS.r24)
  unfold spOf at hR
  unfold Stop PF at hstop
  unfold At
  rv_introT hR
  rv_symTH hp stop [452] with [hL] using [ha, hH]
  -- `Err`: no room
  · intro hr
    have hn : galloc g 40 8 = none :=
      AffErr.of_eq hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
    refine galloc_none_not_room hC.mem.1 hC.hi ⟨1, rfl⟩ hn ?_
    have := pf_sep f operands R0
    have a40 : alignSize 40 = 40 := by decide
    unfold PF at this
    unfold Room at hr ⊢
    omega
  -- `Ok`: the separator's buffer
  · obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
    exact sepB F hS hNw hret1_14 hret1_15 hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      ((Tactic.rf_get_x9 ..).trans hS.r9) ((Tactic.rf_get_x18 ..).trans hS.r18) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x24 ..) (hk q)

/-- info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.s5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s5_of

/-- info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep

end Rv64mc.ProofF.Layout.Flushes.Bytecode
