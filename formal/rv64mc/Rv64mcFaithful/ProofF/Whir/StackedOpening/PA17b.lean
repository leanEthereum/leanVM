import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17s

/-!
# A17, second run: `sumcheck` (labels 1810 to 1827), started

`sc_length`: `sumcheck`'s point has one coordinate per equality (so `|tail| = μ` for `Term`). `a17_sc`, the run
from label 1810 (`S1810`) through `sumcheck` to label 1828 on `Ok` (`S1828`) or 1944 on `Err` (`E1944`).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-- `sumcheck`'s point has one coordinate per equality. -/
theorem sc_length (count : Nat) : ∀ (es : List (Option E)) (acc : List E × E) {t : Model.TState} {res : List E × E}
    {t2 : Model.TState}, (es.foldlM (Model.TM.sumcheckRound count) acc).run t = some (res, t2) →
      res.1.length = acc.1.length + es.length
  | [], acc, t, res, t2, h => by
    simp only [List.foldlM_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | e :: es, acc, t, res, t2, h => by
    rw [List.foldlM_cons, StateT.run_bind] at h
    rcases h1 : (Model.TM.sumcheckRound count acc e).run t with _ | ⟨acc', t1⟩ <;> rw [h1] at h
    · cases h
    have := sc_length count es acc' h
    simp only [Model.TM.sumcheckRound, StateT.run_bind] at h1
    rcases h2 : (Model.TM.sumcheckRoundPoly count acc.2 e).run t with _ | ⟨msg, t3⟩ <;> rw [h2] at h1
    · cases h1
    have e := congrArg (fun x : (List E × E) × Model.TState => x.1.1.length) (Option.some.inj h1)
    simp only [List.length_append, List.length_cons, List.length_nil] at e
    rw [List.length_cons]
    omega

-- A17SC
/-! ## `sumcheck`'s call: its writes, the result's slot -/

/-- What `sumcheck` writes besides its stack and the heap: the result's slot and the transcript. -/
abbrev ScOut : (Reg → Word) → MachineState → Word → Prop := fun regs _ a =>
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

/-- The memory at label 1828: the result's pointer and length stored to `0xc8`, `0x68` (1822, 1824). -/
abbrev scM (X : Ctx) (m1 : MachineState) : MachineState :=
  (m1.setMem (X.at_ 0xc8) (m1.getMem (X.at_ 0x2c8))).setMem (X.at_ 0x68) (m1.getMem (X.at_ 0x2d0))

/-- The two stores of `scM` keep every other word. -/
theorem scM_frame (X : Ctx) (m1 : MachineState) : FrameW (fun a => a = X.at_ 0xc8 ∨ a = X.at_ 0x68) m1 (scM X m1) :=
  ((FrameW.refl _ m1).setMem (.inl rfl)).setMem (.inr rfl)

/-- **`sumcheck`'s call and the stores after it** write within a step's set or the transcript. -/
theorem sc_frame {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : FrameW (HeapW X.env lv [] ScOut regs M) M m1) :
    FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize)) M (scM X m1) := by
  refine (((FrameW.refl _ M).trans hk fun a ha => ?_).setMem (.inl (slot_step hlo hhi (by decide)))).setMem
    (.inl (slot_step hlo hhi (by decide)))
  have e := Ctx.at_toNat hlo hhi (o := 0x2c0) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at ha
  simp only [ScOut, h2, h10, h11, GenF.Layouts.ResultVecEE.byteSize] at ha
  rcases ha with h | (h | h) | h | h
  · exact .inl (StepW.stack h.1 (by omega))
  · exact .inl (StepW.stack (by omega) (by omega))
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`sumcheck`'s call keeps the frame's slots** outside the result's. -/
theorem sc_slot {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : FrameW (HeapW X.env lv [] ScOut regs M) M m1) {o : Nat} (ho : o + 8 ≤ 0x380)
    (hd : o + 8 ≤ 0x2c0 ∨ 0x2e8 ≤ o) : m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine hk _ fun hw => ?_
  have e := Ctx.at_toNat hlo hhi (o := 0x2c0) (by omega)
  have e' := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hss := X.env.stat_le_stack
  have hD := hP.1.2.1
  unfold DstOk at hD
  simp only [GenF.Layouts.Transcript.byteSize] at hD
  unfold HeapW MayWriteH at hw
  simp only [ScOut, h2, h10, h11, GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize] at hw
  rcases hw with h | (h | h) | h | h
  · omega
  · omega
  · rcases hD with h' | h' | h' <;> omega
  · omega
  · omega

/-- `sumcheck`'s point's buffer is within its peak. -/
theorem sc_alloc_le (μ : Nat) : allocP (GenF.Layouts.E.byteSize * μ) ≤ sumcheckP 3 μ := by
  unfold sumcheckP
  split_ifs with h
  · subst h; simp [allocP]
  · omega

/-- **A `Vec<E>` whose capacity is its length** as `BodyAtH`. -/
theorem body_of_evec {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs)
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 xs.length) :
    BodyAtH GenF.Layouts.E.byteSize EEl M xs.length (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc', hp, -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := h
  simp only [List.length_map] at hle heb hel
  have hcap : cap = xs.length := by
    rw [hc] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
    omega
  subst hcap
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  rw [hfl, List.append_nil, hp]
  refine ⟨le_rfl, hlt, hend, hbuf, fun k hk => ?_⟩
  have := (hel k hk (by omega)).1
  simpa only [List.getElem_map, EEl] using this

/-- **An `Option<E>` vector kept** by a memory agreeing on its header's slots and its blocks. -/
theorem ovec_keep {X : Ctx} {M M' : MachineState} {os : List (Option (Word × Word))} {bs : List Hole} {o : Nat}
    (h : OptEVecAtH M (X.at_ o) os bs) (hc : M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hp : M'.getMem (X.at_ (o + 8)) = M.getMem (X.at_ (o + 8)))
    (hl : M'.getMem (X.at_ (o + 16)) = M.getMem (X.at_ (o + 16)))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) : OptEVecAtH M' (X.at_ o) os bs := by
  unfold OptEVecAtH PVecAtH at h ⊢
  refine VecAtH.agree h (by decide) ?_ ?_ ?_ hb fun p x eb h1 h2 _ he => ⟨?_, he.2⟩
  · simpa only [GenF.Layouts.Vec.cap, X.at_add, Nat.add_zero] using hc
  · simpa only [GenF.Layouts.Vec.ptr, X.at_add] using hp
  · simpa only [GenF.Layouts.Vec.len, X.at_add] using hl
  · obtain ⟨he, -⟩ := he
    simp only [GenF.Layouts.OptionE.byteSize] at h1 h2
    cases x with
    | none =>
      simp only [OptEAtH, GenF.Layouts.OptionE.tagOffset] at he ⊢
      exact (agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he
    | some e =>
      simp only [OptEAtH, EAtH, GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, add_add_ofNat] at he ⊢
      exact ⟨(agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
        (agree_word h2 (k := 8 + 0) (by omega) (by omega) (by omega)).trans he.2.1,
        (agree_word h2 (k := 8 + 8) (by omega) (by omega) (by omega)).trans he.2.2⟩

/-- **The equalities' buffer as `sumcheck`'s input** (`vec![None; μ]` at `0x2a8`, owning blocks in use apart from
the caller's): readable, in a block in use, apart from the transcript, aligned, all `None`; its length in `0x2b8`. -/
theorem optbuf_in {X : Ctx} {M : MachineState} {g : LHeap} {lv bO : List Hole} {μ : Nat}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hO : OptEVecAtH M (X.at_ 0x2a8) (List.replicate μ none) bO) (hAt : AllocAt X.env.alloc M g lv)
    (hsub : ∀ b ∈ bO, b ∈ lv) (hbn : ∀ b ∈ bO, b ∉ X.live) (hlvX : ∀ b ∈ X.live, b ∈ lv) :
    M.getMem (X.sp + 696#64) = BitVec.ofNat 64 (List.replicate μ (none : Option E)).length ∧
    InputOk X.env lv X.sp (X.regs .x10) (M.getMem (X.sp + 688#64))
      (GenF.Layouts.OptionE.byteSize * (List.replicate μ (none : Option E)).length) ∧
    (List.replicate μ (none : Option E) = [] ∨ (M.getMem (X.sp + 688#64)).toNat % 8 = 0) ∧
    ∀ k (h : k < (List.replicate μ (none : Option E)).length),
      OptEAtH M (M.getMem (X.sp + 688#64) + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
        (Option.map Model.limbs (List.replicate μ (none : Option E))[k]) := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := hO
  have hp' : M.getMem (X.at_ 0x2b0) = ptr := by rw [← hp, X.at_add]; rfl
  have hl' : M.getMem (X.at_ 0x2b8) = BitVec.ofNat 64 (List.replicate μ (none : Option (Word × Word))).length := by
    rw [← hl, X.at_add]; rfl
  rw [show X.sp + 688#64 = X.at_ 0x2b0 from rfl, hp', show X.sp + 696#64 = X.at_ 0x2b8 from rfl, hl']
  simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize] at hle hend hbuf hel heb ⊢
  refine ⟨trivial, ?_, ?_, fun k hk => ?_⟩
  rotate_right
  · have := (hel k hk (by omega)).1
    simpa only [List.getElem_replicate, Option.map_none, GenF.Layouts.OptionE.byteSize] using this
  all_goals rcases Nat.eq_zero_or_pos μ with h0 | hpos
  · exact ⟨.inl (by rw [h0]), .inl (by rw [h0]), .inl (by rw [h0])⟩
  rotate_left
  · exact .inl (by rw [h0]; rfl)
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    have hb := allocAt_block hAt (hsub b (by simp))
    exact .inr (by omega)
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hbl := hsub b (by simp)
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt hbl
  have hsz := le_alignSize (24 * cap)
  rw [← hbs] at hsz
  have hpl : ptr.toNat / 8 * 8 = ptr.toNat := by omega
  refine ⟨.inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩,
    .inr (.inr ⟨b, hbl, by omega, by omega⟩), .inr ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · unfold Rv64mc.Spec.Transcript.Apart
    have hOT := hP.2.2.1
    unfold OffFree at hOT
    simp only [GenF.Layouts.Transcript.byteSize] at hOT ⊢
    rcases hOT with h | ⟨h, -⟩ | ⟨b', hb', h1, h2⟩
    · omega
    · omega
    · have hd := Rv64mc.ProofF.Layout.live_disj hAt hbl (hlvX b' hb') (fun e => hbn b (by simp) (e ▸ hb'))
      unfold Disj Hole.stop at hd
      omega

/-- The result's slot at `0x2c0`, as the post names its words. -/
theorem at_sc (X : Ctx) (k : Nat) : X.sp + 704#64 + BitVec.ofNat 64 k = X.at_ (0x2c0 + k) := X.at_add 0x2c0 k

/-- The two stores of `scM` keep the other slots. -/
theorem scM_slot {X : Ctx} {m1 : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0x380) (h1 : o ≠ 0xc8) (h2 : o ≠ 0x68) :
    (scM X m1).getMem (X.at_ o) = m1.getMem (X.at_ o) :=
  (set_keep hlo hhi ho (by decide) h2).trans (set_keep hlo hhi ho (by decide) h1)

/-- **`K17` and the equalities after `sumcheck`'s call and the stores at 1822, 1824**, the blocks `bufs` it
returned added to `ex`; the slots outside the result's and the two stored kept. -/
theorem k17_sc {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {wo : Bool} {bO bufs : List Hole}
    {δ δ' D μ : Nat} {g h' : LHeap} {lv live' : List Hole} {r r' regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) (hbt : X.env.alloc.bottom ≤ X.env.alloc.top)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K17 X cfg sc ℓ s al rs sub F wo bO δ g lv r M)
    (hO : OptEVecAtH M (X.at_ 0x2a8) (List.replicate μ none) bO)
    (hk : FrameW (HeapW X.env lv [] ScOut regs M) M m1)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hA1 : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (δ + grownP al.length s.glued.length)) D live')
    (hD : δ + D ≤ δ') (hperm : live'.Perm (bufs ++ lv)) (hnb : ∀ b ∈ bufs, b ∉ lv)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (hc : m1.code = M.code) :
    K17 X cfg sc ℓ s al rs sub F wo (bO ++ bufs) δ' h' live' r' (scM X m1) ∧
      OptEVecAtH (scM X m1) (X.at_ 0x2a8) (List.replicate μ none) bO ∧
      ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2e8 ≤ o) → o ≠ 0xc8 → o ≠ 0x68 →
        (scM X m1).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, -, -, hAt, hpm, hfr, hhi0, -⟩ := id hK
  have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2e8 ≤ o) → o ≠ 0xc8 → o ≠ 0x68 →
      (scM X m1).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h1' h3 h4 =>
    (scM_slot hlo hhi (by omega) h3 h4).trans (sc_slot hlo hhi hP htop h2 h10 h11 hk h1 h1')
  have hfw := sc_frame hlo hhi h2 h10 h11 hk
  have hbl : ∀ b ∈ bO, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb))
  have hbn : ∀ b ∈ bO, b ∉ X.live := fun b hb => hfr b (List.mem_append_right _ hb)
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hss := X.env.stat_le_stack
  have kS : ∀ o, o < 0x380 → Auto.KeepA X.env h' (X.at_ o) := fun o ho => by
    have := Ctx.at_toNat hlo hhi ho
    exact Auto.keepA_out hA1.1 ⟨.inr (by omega), .inr (by omega)⟩
  have hA2 : AllocAt X.env.alloc (scM X m1) h' live' :=
    Auto.allocAt_setMem (Auto.allocAt_setMem hA1 (kS 0xc8 (by decide))) (kS 0x68 (by decide))
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2c0 ∨ 0x2e8 ≤ o) ∧ o ≠ 0xc8 ∧ o ≠ 0x68 :=
    by decide
  refine ⟨k17_keep hlo hP hK hAt.1 (fun b hb _ => hb) hfw
    (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2.1 (hkey o ho).2.2.2) hA2 (perm_grow hperm)
    ?_ ?_ e2 e8 (fun _ => e20) e24 e26 e27 ?_,
    ovec_keep hO (hsl _ (by decide) (by decide) (by decide) (by decide))
      (hsl (0x2a8 + 8) (by decide) (by decide) (by decide) (by decide))
      (hsl (0x2a8 + 16) (by decide) (by decide) (by decide) (by decide))
      (fun b hb => own_agreeT hAt.1 (by omega) hlvX hP.2.2.1 hfw (hbl b hb) (hbn b hb)), hsl⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hbn b hb
    · exact fun hl => hnb b hb (hlvX b hl)
  · have := hi_post hAt.1 hhi0 hA1.1 hpr hbt
    omega
  · simp only [scM, MachineState.code_setMem]; exact hc

/-- **`S1828` from `sumcheck`'s `Ok`.** -/
theorem s1828_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' t2 : Model.TState}
    {tail : List E} {c' : E} {bO bufs : List Hole} {g g0 h' : LHeap} {lv live' : List Hole}
    {r r' regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) (hbt : X.env.alloc.bottom ≤ X.env.alloc.top)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hae : X.env.alloc = AllocEnv.image)
    (hA0 : AllocAt X.env.alloc X.m g0 X.live)
    (hK : K17 X cfg sc ℓ s al rs sub F (!t'.checked) bO
      (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length))) g lv r M)
    (hO : OptEVecAtH M (X.at_ 0x2a8) (List.replicate (X.logN - al.length) none) bO) (hTr : Tr X M t')
    (hk : FrameW (HeapW X.env lv [] ScOut regs M) M m1)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hA1 : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) +
      grownP al.length s.glued.length)) (allocP (GenF.Layouts.E.byteSize * (M.getMem (X.sp + 696#64)).toNat)) live')
    (h696 : M.getMem (X.sp + 696#64) = BitVec.ofNat 64 (X.logN - al.length)) (hμ : X.logN - al.length < 2 ^ 64)
    (hsc : scRun X al c t' = some ((tail, c'), t2))
    (hperm : live'.Perm (bufs ++ lv)) (hnb : ∀ b ∈ bufs, b ∉ lv)
    (hEV : EVecAtH m1 (X.at_ 0x2c0) (tail.map Model.limbs) bufs)
    (hcap : m1.getMem (X.at_ 0x2c0) = BitVec.ofNat 64 tail.length) (hEc : EAtH m1 (X.at_ 0x2d8) (Model.limbs c'))
    (hT1 : TranscriptAtH X.env m1 (X.regs .x10) t2 X.bs)
    (hq : proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)) (hc : m1.code = M.code)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e9 : r' .x9 = M.getMem (X.at_ 0x2b0))
    (e18 : r' .x18 = m1.getMem (X.at_ 0x40)) (e19 : r' .x19 = (if t'.checked then 1#64 else 0#64))
    (e22 : r' .x22 = m1.getMem (X.at_ 0x2c0)) (e23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (e25 : r' .x25 = X.regs .x10)
    (hRs : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hPRs : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t') :
    S1828 X cfg sc ℓ s al rs sub F tail c' t2 r' (scM X m1) := by
  have hck := sc_checked hsc
  have hlen : tail.length = X.logN - al.length := by
    have := sc_length 3 (List.replicate (X.logN - al.length) none) ([], c) (t := t') hsc
    simpa using this
  have hD : c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) +
      allocP (GenF.Layouts.E.byteSize * (M.getMem (X.sp + 696#64)).toNat) ≤ scP X cfg ℓ al := by
    rw [h696, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hμ]
    have := sc_alloc_le (X.logN - al.length)
    unfold scP
    omega
  obtain ⟨hK', hO', hsl⟩ := k17_sc hlo hhi htop hbt hP hK hO hk h2 h10 h11 hA1 hpr hD hperm hnb e2 e8 e20 e24 e26
    e27 hc
  rw [← hck] at hK'
  have msl : ∀ o, o < 0x380 → o ≠ 0xc8 → o ≠ 0x68 → (scM X m1).getMem (X.at_ o) = m1.getMem (X.at_ o) :=
    fun o ho h1 h3 => scM_slot hlo hhi ho h1 h3
  have e := fun o (ho : o < 0x380) => Ctx.at_toNat hlo hhi ho
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hfwS : FrameW (StepW X.env X.live (X.regs .x2)) m1 (scM X m1) := (scM_frame X m1).mono fun a h => by
    rcases h with rfl | rfl <;> exact slot_step hlo hhi (by decide)
  have hb : ∀ b ∈ bufs, Agree m1 (scM X m1) (b.addr / 8 * 8) (b.addr + b.size) := fun b hb x h1 h3 => by
    refine scM_frame X m1 x ?_
    obtain ⟨-, hbt', -⟩ := allocAt_block hA1 (hperm.symm.subset (List.mem_append_left _ hb))
    rintro (rfl | rfl)
    · have := e 0xc8 (by decide); omega
    · have := e 0x68 (by decide); omega
  have hp8 : (scM X m1).getMem (X.at_ 0xc8) =
      m1.getMem (X.at_ 0x2c0 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) := by
    rw [set_keep hlo hhi (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq, X.at_add]; rfl
  have hl8 : (scM X m1).getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := hEV
    rw [X.at_add, List.length_map] at hl
    rw [MachineState.getMem_setMem_eq]
    exact hl
  have hBd := body_of_evec hEV (by rw [X.at_add]; exact hcap)
  refine ⟨h', live', bO, bufs, hK', hO', tr_keep (by omega) hae hP hA0 hfwS ⟨hT1, hq.trans hTr.2⟩,
    e22.trans hcap, ?_, hl8, hlen, ?_, e9.trans (hsl _ (by decide) (by decide) (by decide) (by decide)).symm,
    e18.trans (msl _ (by decide) (by decide) (by decide)).symm, by rw [e19, hck], e23, e25, rest_sc hRs hsc,
    prest_sc hPRs hsc⟩
  · rw [hp8]
    refine BodyAtH.agree hBd (by decide) hb fun p x h1 h3 he => ?_
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h3 ⊢
    exact ⟨(agree_word h3 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word h3 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩
  · obtain ⟨h1, h3⟩ := hEc
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, X.at_add] at h1 h3
    exact ⟨(msl _ (by decide) (by decide) (by decide)).trans h1,
      (msl _ (by decide) (by decide) (by decide)).trans h3⟩

/-- **`E1944` from `sumcheck`'s `Err`.** -/
theorem e1944_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {t' : Model.TState}
    {bO : List Hole} {g h' : LHeap} {lv live' : List Hole} {D : Nat} {r r' regs : Reg → Word} {M m1 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat) (hbt : X.env.alloc.bottom ≤ X.env.alloc.top)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hK : K17 X cfg sc ℓ s al rs sub F (!t'.checked) bO
      (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length))) g lv r M)
    (hO : OptEVecAtH M (X.at_ 0x2a8) (List.replicate (X.logN - al.length) none) bO)
    (hk : FrameW (HeapW X.env lv [] ScOut regs M) M m1)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hA1 : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) +
      grownP al.length s.glued.length)) D live')
    (hsc : scRun X al c t' = none) (hperm : live'.Perm lv) (herr : ErrWordOk m1 (X.at_ 0x2c8))
    (hnf : ¬ sumcheckFail 3 (List.replicate (X.logN - al.length) none) ([], c) t') (hc : m1.code = M.code)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e9 : r' .x9 = M.getMem (X.at_ 0x2b0))
    (e18 : r' .x18 = m1.getMem (X.at_ 0x40)) (e19 : r' .x19 = (if t'.checked then 1#64 else 0#64))
    (e23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (hRs : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hPRs : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t') :
    E1944 X r' (scM X m1) := by
  obtain ⟨hK', hO', hsl⟩ := k17_sc (bufs := []) (δ' := c14P X cfg ℓ al +
    allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) + D) hlo hhi htop hbt hP hK hO hk h2 h10 h11 hA1
    hpr le_rfl (by simpa using hperm) (by simp) e2 e8 e20 e24 e26 e27 hc
  rw [List.append_nil] at hK'
  refine ⟨t', cfg, sc, ℓ, s, al, rs, sub, F, _, h', live', bO, hK', hO',
    e9.trans (hsl _ (by decide) (by decide) (by decide) (by decide)).symm,
    e18.trans (scM_slot hlo hhi (by decide) (by decide) (by decide)).symm, e19, e23, run_none_sc hRs hsc,
    nofail_sc hPRs hsc hnf, fun h => ?_⟩
  rw [set_keep hlo hhi (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq] at h
  unfold ErrWordOk at herr
  rw [h] at herr
  exact absurd herr (by decide)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1810 to 1827**: `sumcheck(.., 3, vec![None; μ])` into the slot `0x2c0`; on `Ok` to 1828 (`S1828`), on
`Err` to 1944 (`E1944`). -/
theorem a17_sc {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {t' : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (hRs : Rest X (afterChecks cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded c) t')
    (hPRs : PRest X (afterChecksFail cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) c) t')
    (k : ∀ tail c' t2 r M, S1828 X cfg sc ℓ s al rs sub F tail c' t2 r M → AtV p i Q ret top rest 3656 r M)
    (kE : ∀ r M, E1944 X r M → AtV p i Q ret top rest 3888 r M)
    (hS1 : S1810 X cfg sc ℓ s c al rs sub F t' r M) :
    AtV p i Q ret top rest 3620 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hal16 : (X.regs .x2).toNat % 16 = 0 := by have := Fx.al; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bO, hK, hO, hTr, hE, hR4⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hp := Fx.hp
  have hL := Fx.hL
  have hSc := Fx.hSc t' X.bs c (List.replicate (X.logN - al.length) none) lv []
    (X.τ + (c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) +
      grownP al.length s.glued.length))
  have hTP := tslot_of hP hTr hlvX hlo hhi2 hal16 (o := 0x2c0) (n := GenF.Layouts.ResultVecEE.byteSize) (by decide)
    (by decide) (by decide)
  obtain ⟨r19, r20, r21, r23, r25⟩ := hR4
  have w1c8 : M.getMem (X.sp + 456#64) = (Model.limbs c).2 := hE.2
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := hwf; omega
  have hsum := foldsSum_le hP7.1
  have hμ64 : X.logN - al.length < 2 ^ 64 := by omega
  have hae := Fx.hae
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hOB := optbuf_in hP (by have := hwf; constructor <;> omega) htop hO hAt
    (fun b hb => hpm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb)))
    (fun b hb => hfr b (List.mem_append_right _ hb)) hlvX
  have stash := Stash.mk (And.intro hK <| And.intro hO <| And.intro hTr <| And.intro hEn <|
    And.intro hS <| And.intro hP7 <| And.intro hP <| And.intro hTP <| And.intro hOB <|
    And.intro hAt <| And.intro hhi <| And.intro hRs <| And.intro hPRs <| And.intro hA0 <| And.intro k kE)
  clear hK hO hTr hE hEn hS hP7 hP hlvX hTP hOB r20 hV hLc hAt hpm hfr hhi hRd hSb hFo r27 hQ hWd w1e0 hRp hJ hLl
    hFr hRs hPRs k kE hA0
  have hR := And.intro h2 (And.intro r21 (And.intro r25 (And.intro r23 r19)))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3656, 3888] with [hL] using [hSc]
  all_goals obtain ⟨hK, hO, hTr, hEn, hS, hP7, hP, ⟨t1, ⟨t2, t3, t4, t5⟩, t6, t7, -, -, t10, t11, t12, t13⟩,
    hOB, hAt, hhi, hRs, hPRs, hA0, k, kE⟩ := stash.out
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hOB.1
  · exact hOB.2.1.1
  · exact hOB.2.1.2.1
  · exact hOB.2.1.2.2
  · exact hOB.2.2.1
  · exact hOB.2.2.2
  · exact ⟨g, hAt, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hc⟩ ha
    refine hS fr st r' m' ⟨h10, ?_⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hc
    rw [hOB.1, List.length_replicate] at hc
    rcases hc with hr | hf
    · left
      intro hr'
      apply hr
      unfold Room at hr' ⊢
      have := a17_budget (δ := scP X cfg ℓ al) hP7 (by unfold scP c15P c14P; omega)
      simp only [BitVec.toNat_ofNat] at ⊢
      rw [Nat.mod_eq_of_lt hμ64, show 3 % 2 ^ 64 = 3 from rfl]
      unfold scP at this
      omega
    · right
      exact fail_sc hPRs hf
  · -- 3888, `Err`
    obtain ⟨h', live', hA1, hpr, hm⟩ := hret1_16
    rcases hsc : StateT.run (Model.TM.sumcheck c (3#64).toNat (List.replicate (X.logN - al.length) none)) t' with
      _ | ⟨⟨tail, c'⟩, t2⟩ <;> rw [hsc] at hm
    · obtain ⟨hp1, -, herr, hnf⟩ := hm
      simp only [at_sc, GenF.Layouts.ResultVecEE.Err.f0, Nat.reduceAdd] at herr
      exact kE _ _ (e1944_of hlo hhi2 htop hbt hP hK hO hret1_14
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hA1 hpr hsc hp1 herr hnf hret1_17
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x23 ..) hRs hPRs)
    · exfalso
      obtain ⟨-, -, -, -, hcap, -⟩ := hm
      simp only [at_sc, GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap, Nat.reduceAdd] at hcap
      have hlen := sc_length 3 (List.replicate (X.logN - al.length) none) ([], c) (t := t') hsc
      simp only [List.length_nil, List.length_replicate, Nat.zero_add] at hlen
      have e := congrArg BitVec.toNat (hcap.symm.trans hc)
      rw [BitVec.toNat_ofNat, hlen] at e
      simp only [BitVec.toNat_ofNat] at e
      omega
  · -- 3656, `Ok`
    obtain ⟨h', live', hA1, hpr, hm⟩ := hret1_16
    rcases hsc : StateT.run (Model.TM.sumcheck c (3#64).toNat (List.replicate (X.logN - al.length) none)) t' with
      _ | ⟨⟨tail, c'⟩, t2⟩ <;> rw [hsc] at hm
    · exfalso
      have h0 := hm.2.1
      simp only [at_sc, GenF.Layouts.ResultVecEE.tagOffset, Nat.reduceAdd] at h0
      exact hc h0
    · obtain ⟨bufs, hp1, hp2, hEV, hcap, hEc, hT1, hq⟩ := hm
      simp only [at_sc, GenF.Layouts.VecEE.f0, GenF.Layouts.VecEE.f1, GenF.Layouts.Vec.cap, Nat.reduceAdd]
        at hEV hcap hEc
      have h696 := hOB.1
      rw [List.length_replicate] at h696
      exact k _ _ _ _ _ (s1828_of hlo hhi2 htop hbt hP hae hA0 hK hO hTr hret1_14
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hA1 hpr h696 hμ64 hsc hp1 hp2 hEV hcap
        hEc hT1 hq hret1_17
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) hRs hPRs)

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_sc

end Rv64mc.ProofF.Whir.StackedOpening
