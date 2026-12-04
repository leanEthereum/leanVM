/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

  **What `GluedWeight::evaluate`'s parts share** (`Parts.lean`): the frame's numbers from the call's facts (`Hyp`),
  the weight's blocks in the heap, the inner cuts' frame `IF` and `IC` kept by the stores into the inner body's
  scratch words (`SW`, `SW2`), and the inner body's term table: the bit facts that name every live word of the body
  by `Cuts.lean`'s vocabulary.

  ## Main definitions

  * `SW`, `SW2`: the inner body's scratch words, with and without the cursors' slots

  ## Main results

  * `Hyp.x2`, `Hyp.pre`, `Hyp.room`, `Hyp.sp_toNat`, `Hyp.at_toNat`, `Hyp.gb_heap`
  * `elist_keep`, `pvec_blocks_eq`, `gw_keep`, `gw_blocks_eq`, `if_keep`, `ic_keep`
  * `hi_post`: a call's top; `shl3`: `c <<< 3` is `8 c`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Parts
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (toNat_neg allocAt_keep)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-! ## The frame's numbers -/

theorem Hyp.x2 (hH : Hyp env p i L n need X Q ret top) : X.regs .x2 = top := hH.2.2.1.1.1.2

theorem Hyp.pre (hH : Hyp env p i L n need X Q ret top) : GluedEvalPre X.env X.g X.x X.live X.τ X.regs X.m :=
  hH.2.2.1.1.2.2.2.1.1.2

theorem Hyp.room (hH : Hyp env p i L n need X Q ret top) : X.env.stackLimit.toNat + 0x1c0 + n ≤ top.toNat := by
  have := hH.2.1.room; rw [← hH.1] at this; exact this

theorem Hyp.win (hH : Hyp env p i L n need X Q ret top) : WindowsH X.env top X.m := hH.2.2.1.2

theorem Hyp.sp_toNat (hH : Hyp env p i L n need X Q ret top) : X.sp.toNat = top.toNat - 0x1c0 := by
  rw [Ctx.sp, hH.x2]; exact toNat_neg rfl (by have := hH.room; omega)

theorem Hyp.at_toNat (hH : Hyp env p i L n need X Q ret top) {o : Nat} (ho : o < 0x1c0) :
    (X.at_ o).toNat = X.sp.toNat + o := by
  have := top.isLt
  have := hH.sp_toNat
  have := hH.room
  rw [Ctx.at_, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Hyp.atc_toNat (hH : Hyp env p i L n need X Q ret top) {o c : Nat} (ho : o + c < 0x1c0) :
    (X.at_ o + BitVec.ofNat 64 c).toNat = X.sp.toNat + o + c := by
  have := top.isLt
  have := hH.sp_toNat
  have := hH.room
  rw [BitVec.toNat_add, hH.at_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The windows' and the environment's numbers. -/
theorem Hyp.wf (hH : Hyp env p i L n need X Q ret top) : WinFacts X.env top := hH.win.winFacts

/-! ## The weight's blocks -/

/-- A list of `E` limbs read back where nothing in its bytes changed. -/
theorem elist_keep {M M' : MachineState} {a : Word} {xs : List (Word × Word)} (h : EListAtH M a xs)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 16 * xs.length → M'.getMem b = M.getMem b) :
    EListAtH M' a xs := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  have h1 := h.1
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, h64] at h1 e0 e1 ⊢
  refine ⟨(hk _ ?_ ?_).trans e0, (hk _ ?_ ?_).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] <;> omega

/-- **A plain `Vec`'s blocks are its header's**: two readings with the same capacity and pointer words own the same
blocks. -/
theorem pvec_blocks_eq {α : Type} {sz : Nat} {El El' : MachineState → Word → α → Prop} {M M' : MachineState}
    {a : Word} {xs : List α} {bs bs' : List Hole} (h : PVecAtH sz El M a xs bs) (h' : PVecAtH sz El' M' a xs bs')
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) :
    bs = bs' := by
  obtain ⟨cap, ptr, buf, ebs, hc1, hp1, -, -, hlt, -, hb, hlen, he, rfl⟩ := h
  obtain ⟨cap', ptr', buf', ebs', hc2, hp2, -, -, hlt', -, hb', hlen', he', rfl⟩ := h'
  have ecap : cap = cap' := by
    have := congrArg BitVec.toNat (hc1.symm.trans (hc.symm.trans hc2))
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at this
  have eptr : ptr = ptr' := hp1.symm.trans (hp.symm.trans hp2)
  subst ecap eptr
  have ebuf : buf = buf' := by
    rcases hb with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hba, hbs⟩ <;> rcases hb' with ⟨h0', rfl⟩ | ⟨h0', b', rfl, hba', hbs'⟩
    · rfl
    · omega
    · omega
    · cases b; cases b'; simp only at hba hbs hba' hbs'; rw [hba, hbs, hba', hbs']
  have hnil : ∀ (es : List (List Hole)) (hl : es.length = xs.length),
      (∀ k (h : k < xs.length) (h' : k < es.length), es[k] = []) → es.flatten = [] := by
    intro es hl hk
    rw [List.flatten_eq_nil_iff]
    intro l hl'
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hl'
    exact hk k (hl ▸ hk') hk'
  rw [ebuf, hnil ebs hlen fun k h h' => (he k h h').2, hnil ebs' hlen' fun k h h' => (he' k h h').2]

/-- **A `Queries` weight's blocks are its header's.** -/
theorem gw_blocks_eq {M M' : MachineState} {a : Word} {ml : Nat} {qs : List Word} {qw : List E}
    {bs bs' : List Hole} (h : GluedWeightAtH M a (.queries ml qs qw) bs)
    (h' : GluedWeightAtH M' a (.queries ml qs qw) bs')
    (hk : ∀ c, c < 56 → M'.getMem (a + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c)) : bs = bs' := by
  obtain ⟨-, bq, bw, rfl, hq, hw, -⟩ := h
  obtain ⟨-, bq', bw', rfl, hq', hw', -⟩ := h'
  have hd : ∀ c d, c + d < 56 → M'.getMem (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d) =
      M.getMem (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d) := fun c d hcd => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ hcd
  rw [pvec_blocks_eq hq hq' (hd _ _ (by decide)) (hd _ _ (by decide)),
    pvec_blocks_eq hw hw' (hd _ _ (by decide)) (hd _ _ (by decide))]

/-- **A `Queries` weight kept under a frame** that misses its header's 56 bytes and its blocks. -/
theorem gw_keep {W : Word → Prop} {M M' : MachineState} {a : Word} {ml : Nat} {qs : List Word} {qw : List E}
    {bs : List Hole} (h : GluedWeightAtH M a (.queries ml qs qw) bs) (hf : FrameW W M M')
    (hhdr : ∀ c, c < 56 → ¬ W (a + BitVec.ofNat 64 c))
    (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) :
    GluedWeightAtH M' a (.queries ml qs qw) bs := by
  obtain ⟨hml, bq, bw, rfl, hq, hw, hl⟩ := h
  have hd : ∀ c d, c + d < 56 → ¬ W (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d) := fun c d hcd => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhdr _ hcd
  refine ⟨hml, bq, bw, rfl, KVecAtH.keep hq hf ⟨hd _ _ (by decide), hd _ _ (by decide), hd _ _ (by decide)⟩
    (fun b hb => hbs b (List.mem_append_left _ hb)),
    EVecAtH.keep hw hf ⟨hd _ _ (by decide), hd _ _ (by decide), hd _ _ (by decide)⟩
    (fun b hb => hbs b (List.mem_append_right _ hb)), (hf _ (hhdr _ (by decide))).trans hl⟩

/-- **The weight's header lies outside the call's frame and slot** (`KeptH`, the slot apart). -/
theorem Hyp.hdr_out (hH : Hyp env p i L n need X Q ret top) {c : Nat} (hc : c < 56) :
    (X.regs .x11 + BitVec.ofNat 64 c).toNat = (X.regs .x11).toNat + c ∧
      ¬ X.Wr (X.regs .x11 + BitVec.ofNat 64 c) ∧
      ((X.regs .x11 + BitVec.ofNat 64 c).toNat < X.env.stackLimit.toNat ∨
        top.toNat ≤ (X.regs .x11 + BitVec.ofNat 64 c).toNat) := by
  obtain ⟨-, -, hR, hK, -, -, -, hAp, -⟩ := hH.pre
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hlt : (X.regs .x11).toNat + 56 ≤ 0xc0000000 := by
    rcases hR with h0 | ⟨hw, -⟩
    · simp [GenF.Layouts.GluedWeight.byteSize] at h0
    · have := inWindow_iff.1 hw
      rw [BitVec.toNat_ofNat] at this
      simp only [GenF.Layouts.GluedWeight.byteSize] at this
      omega
  have e : (X.regs .x11 + BitVec.ofNat 64 c).toNat = (X.regs .x11).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have hk := hK (X.regs .x11 + BitVec.ofNat 64 c) (by rw [e]; omega)
    (by rw [e]; simp only [GenF.Layouts.GluedWeight.byteSize]; omega)
  refine ⟨e, fun hw => ?_, ?_⟩
  · rcases hw with h | h | h | h
    · exact hk (.inl h)
    · unfold SlotOut at h
      unfold Rv64mc.Spec.Transcript.Apart at hAp
      simp only [GenF.Layouts.ResultE.byteSize, GenF.Layouts.GluedWeight.byteSize] at h hAp
      rw [e] at h; omega
    · exact hk (.inr (.inr (.inl h)))
    · exact hk (.inr (.inr (.inr h)))
  · by_contra hc'
    exact hk (.inl ⟨by omega, by rw [hH.x2]; omega⟩)

/-- **The weight's blocks lie in the heap**: `Pre`'s blocks, which the header in `M`, kept from the entry, names. -/
theorem Hyp.gb_heap (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {r : Reg → Word} {M : MachineState} (hFr : Fr X r M) (hWt : Wt X M) (hg : X.g = .queries ml qs qw) :
    ∀ b ∈ X.gb, InHeapB X.env b := by
  obtain ⟨-, -, -, -, ⟨gb', hgw, hgb⟩, -⟩ := hH.pre
  have hFW : FrameW X.Wr X.m M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := hWt.1
  rw [hg] at hgw hW
  have := gw_blocks_eq hgw hW fun c hc => hFW _ (hH.hdr_out hc).2.1
  subst this
  exact fun b hb => (hgb b hb).2

/-! ## The inner body's scratch words -/

/-- **The inner body's scratch words** `sp + 0x90 .. 0xd0`: its spills, the product's and the cursors' slots. -/
def SW (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x90 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0xd0

/-- **The inner body's scratch words but the cursors' slots** `0xa8`, `0xc8`. -/
def SW2 (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x90 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0xa8) ∨
    (X.sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0xc8)

/-- **`IF` kept by the inner body's stores**: every word it reads lies outside `sp + 0x90 .. 0xd0`. -/
theorem if_keep (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k j : Nat} {bR bI bW : List Hole} {r R : Reg → Word} {M M' : MachineState}
    (hI : IF X ml qs qw s k j bR bI bW r M) (hF : FrameW (SW X) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp) :
    IF X ml qs qw s k j bR bI bW R M' := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  obtain ⟨⟨⟨hFr, hWt, hg, hml, hnew, hSl, hSub, h128, h8⟩, hMks⟩, hkq, hj, h68, h70, h78, hKW, h60, h88, hHp⟩ := hI
  have hgb := hH.gb_heap hFr hWt hg
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩ := hFr
  obtain ⟨h, lv, hA, hlv, hown, hhi⟩ := hHp
  -- the frame's words outside the scratch
  have kA : ∀ o, o < 0x1c0 → ¬ (0x90 ≤ o ∧ o < 0xd0) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hn => hF _ fun hw => by unfold SW at hw; rw [hH.at_toNat ho] at hw; omega
  -- every word below the stack limit or at and above the entry's `sp`
  have kO : ∀ a : Word, (a.toNat < X.env.stackLimit.toNat ∨ top.toNat ≤ a.toNat) → M'.getMem a = M.getMem a :=
    fun a ha => hF _ fun hw => by unfold SW at hw; omega
  -- the blocks in use, in the heap
  have kB : ∀ b ∈ bR ++ bI ++ bW, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ SW X x :=
    fun b hb x h1 h2 hw => by
      have := allocAt_block hA (hlv.symm.subset (List.mem_append_left _ hb))
      unfold SW at hw; omega
  have kW : ∀ c, c < 56 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 c) =
      M.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc => kO _ (hH.hdr_out hc).2.2
  have kH : ∀ o c, o + c < 0x1c0 → ¬ (0x90 ≤ o + c ∧ o + c < 0xd0) → ¬ SW X (X.at_ o + BitVec.ofNat 64 c) :=
    fun o c ho hn hw => by unfold SW at hw; rw [hH.atc_toNat ho] at hw; omega
  refine ⟨⟨⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hg, hml, hnew, ?_, ?_, ?_, ?_⟩,
    ?_⟩, hkq, hj, ?_, ?_, ?_, ?_, ?_, ?_, ⟨h, lv, ?_, hlv, hown, hhi⟩⟩
  · rw [kA _ (by decide) (by decide)]; exact f1
  · rw [kA _ (by decide) (by decide)]; exact f2
  · rw [kA _ (by decide) (by decide)]; exact f3
  · rw [kA _ (by decide) (by decide)]; exact f4
  · rw [kA _ (by decide) (by decide)]; exact f5
  · rw [kA _ (by decide) (by decide)]; exact f6
  · rw [kA _ (by decide) (by decide)]; exact f7
  · rw [kA _ (by decide) (by decide)]; exact f8
  · rw [kA _ (by decide) (by decide)]; exact f9
  · rw [kA _ (by decide) (by decide)]; exact f10
  · rw [kA _ (by decide) (by decide)]; exact f11
  · rw [kA _ (by decide) (by decide)]; exact f12
  · rw [kA _ (by decide) (by decide)]; exact f13
  · exact FrameW.trans hFW hF fun a ha => HeapW.stack (by unfold SW at ha; omega) (by unfold SW at ha; rw [hx2]; omega)
  · exact EnvH.static_frameW hSt hF fun a ha => by unfold SW at ha; omega
  · exact hc.trans hcode
  · -- the weight and the point
    obtain ⟨hW, hX⟩ := hWt
    show GluedWeightAtH M' (X.regs .x11) X.g X.gb ∧ EListAtH M' (X.regs .x12) (X.x.map Model.limbs)
    rw [hg] at hW ⊢
    refine ⟨gw_keep hW hF (fun c hc hw => ?_) fun b hb x h1 h2 hw => ?_, ?_⟩
    · have := (hH.hdr_out hc).2.2; unfold SW at hw; omega
    · have := hgb b hb; unfold InHeapB at this; unfold SW at hw; omega
    · obtain ⟨-, -, -, -, -, -, hK, -, -⟩ := hH.pre
      refine elist_keep hX fun a h1 h2' => kO a ?_
      by_contra hn
      simp only [List.length_map] at h2'
      exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · -- the slots of the call
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (by decide) (by decide)]; exact s1
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s2
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s3
    · rw [kA _ (by decide) (by decide)]; exact s4
    · rw [kA _ (by decide) (by decide)]; exact s5
    · rw [kA _ (by decide) (by decide)]; exact s6
  · -- the subspace
    obtain ⟨b1, b2, hr, hi, he⟩ := hSub
    refine ⟨b1, b2, KVecAtH.keep hr hF ⟨?_, ?_, ?_⟩ (fun b hb => kB b (by simp [he, hb])),
      KVecAtH.keep hi hF ⟨?_, ?_, ?_⟩ (fun b hb => kB b (by simp [he, hb])), he⟩ <;>
    · simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_assoc]
      exact kH _ _ (by decide) (by decide)
  · rw [kA _ (by decide) (by decide)]; exact h128
  · rw [kA _ (by decide) (by decide), kA _ (by decide) (by decide)]; exact h8
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := hMks
    exact ⟨(kA _ (by decide) (by decide)).trans m1, (kA _ (by decide) (by decide)).trans m2,
      (kA _ (by decide) (by decide)).trans m3, (kA _ (by decide) (by decide)).trans m4,
      (kA _ (by decide) (by decide)).trans m5, (kA _ (by decide) (by decide)).trans m6,
      (kA _ (by decide) (by decide)).trans m7, (kA _ (by decide) (by decide)).trans m8,
      (kA _ (by decide) (by decide)).trans m9, (kA _ (by decide) (by decide)).trans m10,
      (kA _ (by decide) (by decide)).trans m11, (kA _ (by decide) (by decide)).trans m12,
      (kA _ (by decide) (by decide)).trans m13⟩
  · rw [kA _ (by decide) (by decide)]; exact h68
  · rw [kA _ (by decide) (by decide)]; exact h70
  · rw [kA _ (by decide) (by decide)]; exact h78
  · refine KVecAtH.keep hKW hF ⟨?_, ?_, ?_⟩ (fun b hb => kB b (by simp [hb])) <;>
    · simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
      exact kH _ _ (by decide) (by decide)
  · rw [kA _ (by decide) (by decide), kA _ (by decide) (by decide)]; exact h60
  · rw [kA _ (by decide) (by decide), kA _ (by decide) (by decide)]; exact h88
  · exact allocAt_keep hA hF fun a ha => by unfold SW at ha; constructor <;> omega

/-- **`IC` kept by the stores into the scratch words but the cursors' slots.** -/
theorem ic_keep (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k j : Nat} {bR bI bW : List Hole} {r R : Reg → Word} {M M' : MachineState}
    (hI : IC X ml qs qw s k j bR bI bW r M) (hF : FrameW (SW2 X) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp) :
    IC X ml qs qw s k j bR bI bW R M' := by
  have hsp := hH.sp_toNat
  have hroom := hH.room
  obtain ⟨hI, hc8, ha8⟩ := hI
  have kA : ∀ o, o < 0x1c0 → ¬ (0x90 ≤ o ∧ o < 0xa8) → ¬ (0xb0 ≤ o ∧ o < 0xc8) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hn hn' => hF _ fun hw => by unfold SW2 at hw; rw [hH.at_toNat ho] at hw; omega
  refine ⟨if_keep hH hI (fun a ha => hF a fun hw => ha (by unfold SW2 at hw; unfold SW; omega)) hc h2, ?_, ?_⟩
  · rw [kA _ (by decide) (by decide) (by decide), kA 0x60 (by decide) (by decide) (by decide)]; exact hc8
  · rw [kA _ (by decide) (by decide) (by decide)]; exact ha8

/-- **`IC` at I1** from `IF` at G5: the scratch stores, the cursors' slots written. -/
theorem ic_of_if (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k j : Nat} {bR bI bW : List Hole} {r R : Reg → Word} {M M' : MachineState}
    (hI : IF X ml qs qw s k j bR bI bW r M) (hF : FrameW (SW X) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (hc8 : M'.getMem (X.at_ 0xc8) = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j))
    (ha8 : M'.getMem (X.at_ 0xa8) = X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j)) :
    IC X ml qs qw s k j bR bI bW R M' := by
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have k60 : M'.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x60) :=
    hF _ fun hw => by unfold SW at hw; rw [hH.at_toNat (by decide)] at hw; omega
  exact ⟨if_keep hH hI hF hc h2, by rw [k60]; exact hc8, ha8⟩

/-- **A call's top**: at most its entry's bound plus its drift, with or without room. -/
theorem hi_post {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat} (hbt : ae.bottom ≤ ae.top)
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live') :
    h'.list.hi ≤ τ + D := by
  by_cases hroom : τ + D ≤ ae.top
  · have hb : ae.bottom ≤ τ := by
      have := GhostOk.bottom_le_hi hg hbt
      rw [hg.1] at this; omega
    exact hr.hi_le hg hτ hg' hroom hb
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this
    omega

/-- `c <<< 3` is `8 c` modulo `2^64`. -/
theorem shl3 (c : Nat) : BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [GenF.Layouts.K.byteSize, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem at_add (X : Ctx) (o c : Nat) : X.at_ o + BitVec.ofNat 64 c = X.at_ (o + c) := by
  rw [Ctx.at_, Ctx.at_, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Hyp.sp_add_toNat (hH : Hyp env p i L n need X Q ret top) {o : Nat} (ho : o < 0x1c0) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := hH.at_toNat ho

/-- **The frame with other registers**: only `sp` is read off them. -/
theorem Fr.regs {r R : Reg → Word} {M : MachineState} (h : Fr X r M) (h2 : R .x2 = X.sp) : Fr X R M :=
  ⟨h2, h.2⟩

theorem QF0.regs {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {bR bI : List Hole}
    {r R : Reg → Word} {M : MachineState} (h : QF0 X ml qs qw s bR bI r M) (h2 : R .x2 = X.sp) :
    QF0 X ml qs qw s bR bI R M :=
  ⟨h.1.regs h2, h.2⟩

theorem QF.regs {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {bR bI : List Hole}
    {r R : Reg → Word} {M : MachineState} (h : QF X ml qs qw s bR bI r M) (h2 : R .x2 = X.sp) :
    QF X ml qs qw s bR bI R M :=
  ⟨h.1.regs h2, h.2⟩

/-! ## The inner body's terms -/

/-- **The mask slots** as the code addresses them, off `sp`. -/
theorem mks_sp {M : MachineState} {q : Nat} (h : Mks X M q) :
    M.getMem (X.sp + 224#64) = 0x8888888888888888#64 ∧ M.getMem (X.sp + 248#64) = 0x4444444444444444#64 ∧
      M.getMem (X.sp + 240#64) = 0x2222222222222222#64 ∧ M.getMem (X.sp + 232#64) = 0x1111111111111111#64 ∧
      M.getMem (X.sp + 208#64) = 0x00000000ff000000#64 ∧ M.getMem (X.sp + 216#64) = 0x0f0f0f0f0f0f0f0f#64 ∧
      M.getMem (X.sp + 264#64) = 0x3333333333333333#64 ∧ M.getMem (X.sp + 256#64) = 0x000000000000ff00#64 ∧
      M.getMem (X.sp + 128#64) = 0x0000000055555555#64 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

theorem IC.x2 {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (h : IC X ml qs qw s k j bR bI bW r M) :
    r .x2 = X.sp := h.1.1.1.1.1

theorem IC.code {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (h : IC X ml qs qw s k j bR bI bW r M) :
    M.code = X.m.code := h.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem IC.mks {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {k j : Nat}
    {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState} (h : IC X ml qs qw s k j bR bI bW r M) :
    Mks X M (min qw.length qs.length) := h.1.1.2

/-- **`clmul_low` from its four masked class sums.** -/
theorem clmulLow_zm (a b : Word) : Model.clmulLow a b = zm a b 0 ||| zm a b 1 ||| zm a b 2 ||| zm a b 3 := rfl

/-- **`reduce`'s `v`** from the reversed product's reversal, as the code shifts it. -/
theorem vv_code (a b : Word) : vv a b =
    let R := (Model.clmulLow a.reverse b.reverse).reverse
    (R >>> 62 ^^^ R >>> 61) ^^^ R >>> 1 := by
  simp only [vv, hiv, shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), ← BitVec.shiftRight_add, BitVec.zero_xor]
  ac_rfl

theorem xor1_and {w m : Word} (hm : m &&& 1#64 = 0#64) : (w ^^^ 1#64) &&& m = w &&& m := by
  ext i hi
  have := congrArg (·.getLsbD i) hm
  simp at this ⊢
  by_cases h : i = 0 <;> simp_all

/-- **The masked operand `K(1) + value`** where the mask misses bit 0: the code masks `value` itself. -/
theorem cls_k1 (w : Word) : cls (w ^^^ 1#64) 1 = w &&& 0x2222222222222222#64 := by
  rw [cls, classMask_1]; exact xor1_and (by decide)

theorem cls_k2 (w : Word) : cls (w ^^^ 1#64) 2 = w &&& 0x4444444444444444#64 := by
  rw [cls, classMask_2]; exact xor1_and (by decide)

theorem cls_k3 (w : Word) : cls (w ^^^ 1#64) 3 = w &&& 0x8888888888888888#64 := by
  rw [cls, classMask_3]; exact xor1_and (by decide)

theorem cls_f1 (w : Word) : cls (1#64 ^^^ w) 1 = w &&& 0x2222222222222222#64 := by
  rw [BitVec.xor_comm]; exact cls_k1 w

theorem cls_f2 (w : Word) : cls (1#64 ^^^ w) 2 = w &&& 0x4444444444444444#64 := by
  rw [BitVec.xor_comm]; exact cls_k2 w

theorem cls_f3 (w : Word) : cls (1#64 ^^^ w) 3 = w &&& 0x8888888888888888#64 := by
  rw [BitVec.xor_comm]; exact cls_k3 w

/-- **The last stage of the bit reversal**, from its third stage. -/
theorem rev_sw2 (x : Word) :
    (sw2 x >>> 1 &&& 0x5555555555555555#64) ||| (sw2 x &&& 0x5555555555555555#64) <<< 1 = x.reverse := by
  rw [← reverse_net]; rfl

theorem shr1_shl1_rev (x : Word) : shr1 x ||| shl1 x = x.reverse := rev_sw2 x

/-- A right shift drops `K(1)`'s bit: the code shifts `value` itself. -/
theorem xor1_shr {w : Word} {s : Nat} (hs : 0 < s) : (w ^^^ 1#64) >>> s = w >>> s := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_xor]
  have : (1#64).getLsbD (s + i) = false := by
    simp [BitVec.getLsbD_one]; omega
  rw [this, Bool.xor_false]

/-- **`base_mul`** from `clmul_low` and `reduce`'s `v`, as the code sums them. -/
theorem baseMul_vv (a b : Word) : Model.baseMul a b =
    ((Model.clmulLow a b ^^^ vv a b <<< 1) ^^^ (vv a b <<< 3 ^^^ vv a b <<< 4)) ^^^ vv a b := by
  rw [Model.baseMul, reduce_eq_reduce64, Model.clmul, lo128_join, hi128_join]
  simp only [reduce64, vv, hiv]
  ac_rfl

theorem one_xor_and {w m : Word} (hm : m &&& 1#64 = 0#64) : (1#64 ^^^ w) &&& m = w &&& m := by
  rw [BitVec.xor_comm]; exact xor1_and hm

theorem one_xor_shr {w : Word} {s : Nat} (hs : 0 < s) : (1#64 ^^^ w) >>> s = w >>> s := by
  rw [BitVec.xor_comm]; exact xor1_shr hs

/-- **A class sum**, as a sum of the operands' class products in the Rust's order. -/
macro "gz" : tactic => `(tactic| ((simp only [zp, zq, zm, tm]) <;> ac_rfl))

/-- **A class sum** whose products the code multiplies the other way round, `a`'s classes on the right. -/
macro "gzc" a:term:max : tactic => `(tactic| (
  simp only [zp, zq, zm, tm]
  all_goals try simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  all_goals try simp only [BitVec.mul_comm (cls $a _)]
  all_goals ac_rfl))

/-- **A reversed word** `y.reverse`, from the code's network: the network unfolded on both sides, `K(1) + value`
written as the code writes it, `f0` too. -/
macro "grev" y:term:max : tactic => `(tactic| (
  rw [← reverse_net $y]
  all_goals try simp only [swapBits, bswap, It.k, It.f0]
  all_goals try simp (disch := decide) only [xor1_and, xor1_shr, one_xor_and, one_xor_shr]
  all_goals ac_rfl))

end Rv64mc.ProofF.Whir.GluedEval
