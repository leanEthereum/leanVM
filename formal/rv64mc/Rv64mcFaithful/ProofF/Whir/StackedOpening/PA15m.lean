import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15q
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15m

  **A15's `merkle`** (labels 1705 to 1718, 1783 to 1786, 2039 to 2049): `merkle` into the slot `0x2c0`, the
  words' capacity stored at `0x1e8`, to C12 on `Ok`; on `Err` the queries freed, to the join `E2050`.

  ## Main results

  * `a15m`, `a15_f2039`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)

/-! ## `merkle`'s arguments -/

theorem lw_lt {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (hOk : LvOk X cfg ℓ) :
    (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat = leafWordsOf ℓ (foldOf cfg ℓ) := by
  have hf := (foldOf_mem hOk).2
  have h : 2 ^ (foldOf cfg ℓ % 64) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold leafWordsOf
  split <;> omega

/-- **The root as `merkle`'s input**: `VsoPre`'s facts on `a1`. -/
theorem root_in {X : Ctx} {lv : List Hole} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hsp : X.sp.toNat ≤ (X.regs .x2).toNat) :
    InputOk X.env lv X.sp (X.regs .x10) (X.regs .x11) GenF.Layouts.Digest.byteSize :=
  ⟨hP.2.2.2.2.2.2.1.of_sp_le hsp, hP.2.2.2.2.2.2.2.2.1.mono hlv, .inr hP.2.2.2.2.2.2.2.2.2.1⟩

/-- **The queries as `merkle`'s input** (a buffer in a block in use apart from the caller's): their words,
aligned, readable, in a block in use, apart from the transcript. -/
theorem mk_in {X : Ctx} {M : MachineState} {g : LHeap} {lv bQ : List Hole} {qc : Nat} {ptr : Word}
    {qs : List Word} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000)
    (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hB : BodyAtH 8 WEl M qc ptr qs bQ) (hAt : AllocAt X.env.alloc M g lv)
    (hsub : ∀ b ∈ bQ, b ∈ lv) (hbn : ∀ b ∈ bQ, b ∉ X.live) (hlvX : ∀ b ∈ X.live, b ∈ lv) :
    WordsAt M ptr qs ∧ (qs = [] ∨ ptr.toNat % 8 = 0) ∧
      InputOk X.env lv X.sp (X.regs .x10) ptr (GenF.Layouts.K.byteSize * qs.length) := by
  obtain ⟨hle, hlt, hend, hbuf, hel⟩ := hB
  simp only [GenF.Layouts.K.byteSize]
  refine ⟨⟨by omega, fun k hk => hel k hk⟩, ?_, ?_⟩
  all_goals rcases Nat.eq_zero_or_pos qs.length with h0 | hpos
  · exact .inl (List.eq_nil_of_length_eq_zero h0)
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    have hb := allocAt_block hAt (hsub b (by simp))
    exact .inr (by omega)
  · exact ⟨.inl (by rw [h0]), .inl (by rw [h0]), .inl (by rw [h0])⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hbl := hsub b (by simp)
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt hbl
  have hsz := le_alignSize (8 * qc)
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

/-! ## After the call -/

/-- **A plain `Vec`'s three words**: its capacity, its length and its buffer. -/
theorem pvec_facts {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (hv : PVecAtH sz El M a xs bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 xs.length ∧
      BodyAtH sz El M cap (M.getMem (a + BitVec.ofNat 64 8)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hv
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  rw [hnil, List.append_nil]
  refine ⟨cap, hcap, hlen, ⟨hle, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  rw [hptr]
  exact (he k hk (by rw [hebl]; exact hk)).1

/-- **A store to a frame slot outside `lvSlots`** keeps `LvN` and the blocks of `more` (no transcript). -/
theorem lvN_storeE {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {more : List Hole} {δ : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hN : LvN X cfg sc ℓ al gl root more δ r M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M')
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    LvN X cfg sc ℓ al gl root more δ r' M' ∧ ∀ b ∈ more, Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
  obtain ⟨h1, h2', bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi'⟩⟩ := hN
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hk' : FrameW (StepW X.env lv (X.regs .x2)) M M' := hk.mono fun a ha => .inl ha
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hV', hLc'⟩ := lvParts_keepT (r' := r') hlo hP hAt.1
    (fun b hb => hperm.symm.subset (by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_right _ hb)) (fun b hb => hfr b (List.mem_append_left _ hb)) hV hLc
    (hk'.mono fun a ha => .inl ha) hsl h2 hc
  have hA' : AllocAt X.env.alloc M' g lv := allocAt_keep hAt hk fun a ha => ⟨by omega, by omega⟩
  exact ⟨⟨h1, h2', bV, bS, bR, bF, bA, bG, hV', hLc', ⟨g, lv, hA', hperm, hfr, hhi'⟩⟩,
    fun b hb => blk_agree hAt hlo' hk' (hperm.symm.subset (by simp [hb]))⟩

/-- **The final level's pieces kept** by a memory keeping the frame below `0x2c0` but `0x1e8`, and the blocks. -/
theorem keep15 {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {fo : List E} {qs : List Word} {qc : Nat}
    {r r' : Reg → Word} {M M' : MachineState} {bRd bSub bFo bQ : List Hole}
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hQ : BodyAtH 8 WEl M qc (r .x26) qs bQ) (hF : F15 X cfg ℓ s c al rs sub M)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (hsl : ∀ q, q + 8 ≤ 0x2c0 → q ≠ 0x1e8 → M'.getMem (X.at_ q) = M.getMem (X.at_ q))
    (hag : ∀ b ∈ bRd ++ bSub ++ bFo ++ bQ, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24) (r26 : r' .x26 = r .x26) :
    RdAt X M' (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M' (X.at_ 0x220) sub bSub ∧ FoAt X r' M' fo bFo ∧
      BodyAtH 8 WEl M' qc (r' .x26) qs bQ ∧ F15 X cfg ℓ s c al rs sub M' ∧
      M'.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
      M'.getMem (X.at_ 0x40) = M.getMem (X.at_ 0x40) := by
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], M'.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsl _ (by decide) (by decide)
  have hs8 : ∀ q ∈ f15Slots, M'.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [f15Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> exact hsl _ (by decide) (by decide)
  refine ⟨RdAt.agree hRd (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide))
      (hsl _ (by decide) (by decide)) (fun b hb => hag b (by simp [hb])),
    sub_agree hSub hs6 (fun b hb => hag b (by simp [hb])), ⟨?_, r8.trans hFo.2⟩,
    r26 ▸ BodyAtH.agree hQ (by decide) (fun b hb => hag b (by simp [hb])) wel_keep, f15_keep hF hs8,
    (hsl _ (by decide) (by decide)).trans w1e0, hsl _ (by decide) (by decide)⟩
  rw [hsl _ (by decide) (by decide), r24]
  exact body_agree hFo.1 fun b hb => hag b (by simp [hb])

/-- **A `&[K]` row kept** where its 16 bytes agree and every block of `bs` does (as `PA9`'s `kslice_agree`). -/
theorem kslice_agree15 {bs : List Hole} {M M' : MachineState} {p : Word} {row : List Word}
    (h1 : p.toNat + 16 < 2 ^ 64) (h2 : Agree M M' (p.toNat / 8 * 8) (p.toNat + 16))
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (he : KSliceAtH bs M p row) : KSliceAtH bs M' p row := by
  simp only [KSliceAtH, GenF.Layouts.SliceE.len, GenF.Layouts.SliceE.ptr, GenF.Layouts.K.byteSize] at he ⊢
  have w8 : M'.getMem (p + BitVec.ofNat 64 8) = M.getMem (p + BitVec.ofNat 64 8) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have w0 : M'.getMem (p + BitVec.ofNat 64 0) = M.getMem (p + BitVec.ofNat 64 0) :=
    h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [w8, w0]
  obtain ⟨hl, ⟨hw1, hw2⟩, hr⟩ := he
  refine ⟨hl, ⟨hw1, fun k hk => ?_⟩, hr⟩
  rcases hr with h0 | ⟨b, hb', hba, hbs⟩
  · simp [h0] at hk
  · refine ((hb b hb') _ ?_ ?_).trans (hw2 k hk) <;> rw [toNat_add_ofNat (by omega)] <;> omega

/-- **A stack store keeps the proof's blocks** (heap blocks in use). -/
theorem bs_agree {X : Ctx} {M M1 M' : MachineState} {g : LHeap} {lv : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hAt : AllocAt X.env.alloc M g lv)
    (hlvX : ∀ b ∈ X.live, b ∈ lv) (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M1 M') :
    ∀ b ∈ X.bs, Agree M1 M' (b.addr / 8 * 8) (b.addr + b.size) := fun b hb x _ h2 =>
  hk x fun h3 => by
    have := allocAt_block hAt (hlvX b (hP.2.1 b hb))
    omega

/-- **`merkle`'s `Ok`** (labels 1714 to 1718, the tag not `-1`): C12. -/
theorem mk_ok {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {fo : List E}
    {qs : List Word} {qc : Nat} {r r' regs : Reg → Word} {M m1 M2 : MachineState}
    {bV bS bR bF bA bG bRd bSub bFo bQ lv : List Hole} {g : LHeap}
    (hae : X.env.alloc = AllocEnv.image) (htop : X.env.alloc.top ≤ X.env.stackLimit.toNat)
    (hTr : Tr X M t) (hfl : fo.length = nF X cfg ℓ al)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0) +
      grownP al.length s.glued.length))
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hQ : BodyAtH 8 WEl M qc (r .x26) qs bQ) (hF : F15 X cfg ℓ s c al rs sub M)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (hql : qs.length = cfg.queries.getD ℓ 0)
    (hRs : Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t)
    (hPRs : PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0) +
        grownP al.length s.glued.length)) (merkleD (BitVec.ofNat 64 qs.length).toNat) live' ∧
      match StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
        (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat) t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) m1 (X.sp + 704#64) rows bufs ∧
          TranscriptAtH X.env m1 (X.regs .x10) t' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          ErrWordOk m1 (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0))
    (hk2 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) m1 M2)
    (hsl2 : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x1e8 → M2.getMem (X.at_ o) = m1.getMem (X.at_ o)) (hc2 : M2.code = m1.code)
    (hne : ¬ m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (w1e8 : M2.getMem (X.at_ 0x1e8) = m1.getMem (X.sp + 704#64))
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24) (r26 : r' .x26 = r .x26)
    (r27 : r' .x27 = BitVec.ofNat 64 qc) (r9 : r' .x9 = BitVec.ofNat 64 qs.length)
    (r21 : r' .x21 = (Model.limbs c).1) (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (r25 : r' .x25 = X.regs .x10) (r10 : r' .x10 = m1.getMem (X.sp + 704#64))
    (r20 : r' .x20 = m1.getMem (X.sp + 712#64)) (r22 : r' .x22 = m1.getMem (X.sp + 720#64)) :
    ∃ F t', C12At X cfg sc ℓ s c al rs sub F t' r' M2 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hql ▸ queries_lt hOk), hql] at hpr
  rw [lw_lt hOk] at hm
  rcases hrun : StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
    (leafWordsOf ℓ (foldOf cfg ℓ))) t with _ | ⟨ws, t'⟩ <;> rw [hrun] at hm
  · exfalso
    obtain ⟨-, htag, -⟩ := hm
    rw [show X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset = X.sp + 704#64 from
      BitVec.add_zero _] at htag
    exact hne htag
  obtain ⟨bufs, hlv', hfrs, hpv, hT1, hq1⟩ := hm
  obtain ⟨hlen, hwl⟩ := merkle_len hrun
  obtain ⟨hN1, hsl1, hag1⟩ := call_post (more := bRd ++ bSub ++ bFo ++ bQ) (n := GenF.Layouts.ResultVecE.byteSize)
    hP hlo hhi (by decide) (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr hlv'
    hfrs
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x1e8 := by decide
  obtain ⟨hN2, hT2, hag2⟩ := lvN_stores hlo hae hP hN1 ⟨hT1, hq1.trans hTr.2⟩ hk2
    (fun o ho => hsl2 o (hkey o ho).1 (hkey o ho).2) r2 hc2
  obtain ⟨hRd', hSb', hFo', hQ', hF', w1e0', -⟩ := keep15 hRd hSub hFo hQ hF w1e0
    (fun q h1 h2' => (hsl2 q (by omega) h2').trans (hsl1 q (by omega) (.inl h1)))
    (fun b hb x h1 h2' => (hag2 b (List.mem_append_left _ hb) x h1 h2').trans (hag1 b hb x h1 h2')) r8 r24 r26
  obtain ⟨cap, hcap, hlenw, hbody⟩ := pvec_facts hpv
  rw [show X.sp + 704#64 + BitVec.ofNat 64 16 = X.sp + 720#64 from e2d0 X] at hlenw
  rw [show X.sp + 704#64 + BitVec.ofNat 64 8 = X.sp + 712#64 from e2c8 X] at hbody
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hbw : BodyAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) M2 cap (r' .x20) ws bufs := by
    rw [r20]
    exact BodyAtH.agree hbody (by decide) (fun b hb => hag2 b (List.mem_append_right _ hb))
      fun p x hp ha he => kslice_agree15 hp ha (bs_agree hP hAt hlvX htop hk2) he
  have hmd : merkleD (cfg.queries.getD ℓ 0) ≤ merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0) :=
    le_max_right _ _
  have hN3 := lvN_mono hN2 (δ' := freadsP X cfg ℓ al) (by simp only [freadsP, P0, nF]; omega)
  refine ⟨⟨fo, qs, ws⟩, t', ⟨hF'.1, hF'.2.1, ⟨bRd, bSub, bFo, bQ, bufs, lv_of hN3 hT2, hRd', hSb', hFo',
    ⟨qc, r27, hQ'⟩, .inr ⟨cap, w1e8.trans hcap, hbw⟩⟩, hF'.2.2.1, hfl, hF'.2.2.2.1, hF'.2.2.2.2.1, w1e0',
    hF'.2.2.2.2.2.1, hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.1, hF'.2.2.2.2.2.2.2.2.2, hql,
    hlen, hwl⟩, r9, r22.trans (by rw [hlenw, hlen]), r10.trans w1e8.symm, r21, r23, r25, rest_m hrun hRs,
    prest_m hrun hPRs⟩

/-- **`merkle`'s `Err`** (labels 1714 to 1718, 1783 to 1786): to the queries' free, `F2039`. -/
theorem mk_err {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {fo : List E}
    {qs : List Word} {qc : Nat} {r r' regs : Reg → Word} {M m1 M2 : MachineState}
    {bV bS bR bF bA bG bRd bSub bFo bQ lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo ++ bQ), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0) +
      grownP al.length s.glued.length))
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hQ : BodyAtH 8 WEl M qc (r .x26) qs bQ) (hF : F15 X cfg ℓ s c al rs sub M)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (hql : qs.length = cfg.queries.getD ℓ 0)
    (hRs : Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t)
    (hPRs : PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hk : ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0) +
        grownP al.length s.glued.length)) (merkleD (BitVec.ofNat 64 qs.length).toNat) live' ∧
      match StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
        (BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))).toNat) t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH X.bs) m1 (X.sp + 704#64) rows bufs ∧
          TranscriptAtH X.env m1 (X.regs .x10) t' X.bs ∧ proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10)
      | none => live'.Perm lv ∧ m1.getMem (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          ErrWordOk m1 (X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0))
    (hk2 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) m1 M2)
    (hsl2 : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x1e8 → M2.getMem (X.at_ o) = m1.getMem (X.at_ o)) (hc2 : M2.code = m1.code)
    (heq : m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24) (r26 : r' .x26 = r .x26)
    (r27 : r' .x27 = BitVec.ofNat 64 qc) (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap)
    (r9 : r' .x9 = m1.getMem (X.sp + 712#64)) (r18 : r' .x18 = m1.getMem (X.sp + 64#64)) :
    F2039 X r' M2 := by
  obtain ⟨h', live', hA', hpr, hm⟩ := hpost
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hql ▸ queries_lt hOk), hql] at hpr
  rw [lw_lt hOk] at hm
  rcases hrun : StateT.run (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) qs
    (leafWordsOf ℓ (foldOf cfg ℓ))) t with _ | ⟨ws, t'⟩ <;> rw [hrun] at hm
  · obtain ⟨hlv', -, hew⟩ := hm
    obtain ⟨hN1, hsl1, hag1⟩ := call_post (more := bRd ++ bSub ++ bFo ++ bQ) (bufs := [])
      (n := GenF.Layouts.ResultVecE.byteSize) hP hlo hhi (by decide) (by decide) (by decide) hOk hG hV hLc hAt
      hperm hfr hhi' h2 h10 h11 hk hc r2 hA' hpr (by simpa using hlv') (by simp)
    have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x1e8 := by decide
    obtain ⟨hN2, hag2⟩ := lvN_storeE hlo hP hN1 hk2 (fun o ho => hsl2 o (hkey o ho).1 (hkey o ho).2) r2 hc2
    obtain ⟨hRd', hSb', hFo', hQ', hF', -, -⟩ := keep15 hRd hSub hFo hQ hF w1e0
      (fun q h1 h2' => (hsl2 q (by omega) h2').trans (hsl1 q (by omega) (.inl h1)))
      (fun b hb x h1 h2' => (hag2 b (List.mem_append_left _ hb) x h1 h2').trans (hag1 b hb x h1 h2')) r8 r24 r26
    obtain ⟨hnone, hnf⟩ := none_m hrun hRs hPRs
    rw [show X.sp + 704#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = X.sp + 712#64 from e2c8 X] at hew
    exact ⟨qs, qc, bQ, ⟨cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, bRd, bSub, bFo, fo,
      (M2.getMem (X.at_ 0x128)).toNat, lvE_of (by simpa only [List.append_nil] using hN2) r2, hRd', hSb',
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]), hFo'.1,
      hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.1, r23⟩, r27, hQ', ⟨hnone, hnf, by rw [r9]; exact hew.ne_ok⟩,
      r18.trans (hsl2 0x40 (by decide) (by decide)).symm⟩
  · exfalso
    obtain ⟨bufs, -, -, hpv, -⟩ := hm
    obtain ⟨cap, hcap, -, hbody⟩ := pvec_facts hpv
    rw [hcap] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    simp only [GenF.Layouts.SliceE.byteSize] at this
    omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **`merkle`** (labels 1705 to 1718, 1783 to 1786): to C12 on `Ok`, to `F2039` on `Err`. -/
theorem a15m (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (kC : ∀ F t' r M, C12At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3438 r M)
    (kF : ∀ r M, F2039 X r M → AtV p i Q ret top rest 4078 r M) (r : Reg → Word)
    (M : MachineState) (hC : N1705 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 3410 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, fo, qs, bRd, bSub, bFo, bQ, qc, hfl, hql, hRs, hPRs, hN, hTr, hRd, hSb, hFo, e27, hQ, hF, w1e0, e23,
    e25, e18, e20, e9, e19, e21⟩ := hC
  obtain ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩⟩ := id hN
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hroom := F.room
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hts := tslot_of (o := 0x2c0) (n := 24) hP hTr hlvX (by rw [hx2]; omega) (by rw [hx2]; omega)
    (by rw [hx2]; omega) (by decide) (by decide) (by decide)
  have hrt := root_in hP hlvX (lv := lv) (by rw [hx2]; omega)
  have hin := mk_in hP (by have := hwf; constructor <;> omega) htop hQ hAt
    (fun b hb => hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [hb]))))
    (fun b hb => hfr b (List.mem_append_right _ (by simp [hb]))) hlvX
  have hR := And.intro h2 (And.intro e23 (And.intro e25 (And.intro e18 (And.intro e20 (And.intro e9
    (And.intro e19 (And.intro e21 e27)))))))
  have hMk := F.hMk t X.bs s.currentRoot qs lv []
    (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0) +
      grownP al.length s.glued.length))
  have hK := Hid.mk andI[hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hFo, hF, hRs, hPRs, hfl,
    w1e0, hql, hQ, hts, hrt, hin, htop]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hR hK hS hMk kC kF
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3438, 4078] with [hL] using [hMk]
  all_goals obtain ⟨hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hFo, hF, hRs, hPRs, hfl, w1e0,
    hql, hQ, hts, hrt, hin, htop⟩ := hK.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hts.1
  · exact hts.2.1.1
  · exact hts.2.1.2.1
  · exact hts.2.1.2.2.1
  · exact hts.2.1.2.2.2
  · exact hts.2.2.1
  · exact hts.2.2.2.1
  · exact hts.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.1
  · exact hts.2.2.2.2.2.2.2.2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hLc.2.2.2.2.2
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.1
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.2.1
  · rw [show X.sp + 224#64 = X.at_ 0xe0 from rfl, hV.2.1.1.1]
    exact hrt.2.2
  · exact hin.1
  · exact hin.2.1
  · exact hin.2.2.1
  · exact hin.2.2.2.1
  · exact hin.2.2.2.2
  · exact blOf_ne15 _ _ _
  · exact ⟨g, hAt, by simp, by simpa using hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hr⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, or_false] at hr
    rw [lw_lt hOk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hql ▸ queries_lt hOk), hql] at hr
    exact hS fr st r' m' ⟨h10, .inl (a15_room (δ := P0 X cfg ℓ al + collectP (nF X cfg ℓ al) +
      allocP (8 * cfg.queries.getD ℓ 0)) (P := merkleP (leafWordsOf ℓ (foldOf cfg ℓ)) (cfg.queries.getD ℓ 0)) hOk
      hF.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 (by simp only [freadsP, P0, nF]; omega) hr)⟩ ha
  · exact hW.noCodeAt_of_code (hret1_17.trans hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (hW.stackObj (at_stack hlo hhi2 (o := 488) (by decide)).1
        (by have e := Ctx.at_toNat hlo hhi2 (o := 488) (by decide); unfold Ctx.at_ at e; omega)) (by decide)
  · exact kF _ _ (mk_err hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hRd hSb hFo hQ hF w1e0 hql hRs hPRs rfl rfl rfl
      hret1_14 hret1_17 hret1_16 (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 488) (by decide)))
      (fun o ho hn => by unfold Ctx.at_; exact sm_off (by omega) (by omega) hn)
      (by simp only [MachineState.code_setMem])
      hc (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..))
  · obtain ⟨F', t', h⟩ := mk_ok hae htop hTr hfl hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hRd hSb hFo hQ hF w1e0
      hql hRs hPRs rfl rfl rfl hret1_14 hret1_17 hret1_16 (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 488)
      (by decide))) (fun o ho hn => by unfold Ctx.at_; exact sm_off (by omega) (by omega) hn)
      (by simp only [MachineState.code_setMem]) hc (MachineState.getMem_setMem_eq ..) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..)
    exact kC _ _ _ _ h

/-! ## The queries' free (labels 2039 to 2049) -/

theorem b15_rp {X : Ctx} {more : List Hole} {r : Reg → Word} {M : MachineState} (h : B15 X more r M) : RpAt X M := by
  obtain ⟨cfg, sc, ℓ, al, gl, root, δ, f, rs, sub, bRd, bSub, bFo, fo, cap, -, -, -, -, -, -, hRp, -⟩ := h
  exact hRp

set_option rv_sym.heap true in
/-- **`merkle`'s `Err`: the queries freed** (labels 2039 to 2049): from `F2039` to the join `E2050`. -/
theorem a15_f2039 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ r M, E2050 X r M → AtV p i Q ret top rest 4100 r M) (r : Reg → Word) (M : MachineState)
    (hC : F2039 X r M) : AtV p i Q ret top rest 4078 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hp := F.hp
  have hL := F.hL
  obtain ⟨qs, qc, bQ, hB, h27, ⟨hle, hcl, hov, hbuf, -⟩, hw, h18⟩ := hC
  obtain ⟨h2, hcode, hSt, h23⟩ := b15_fr hB
  have hWM : WindowsH X.env top M := hW.after hcode
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Ctx.at_] at h18
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bw, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h18 (And.intro h23 h27))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [4100, 4090] with [hL]
    · exact k _ _ ⟨b15_regs hB (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x23 ..).trans h23.symm),
        by rw [Tactic.rf_get_x9]; exact hw, Tactic.rf_get_x18 .., (Tactic.rf_get_x21 ..).trans (b15_rp hB)⟩
    · exact absurd (by rw [show qc = 0 by omega]) hc
  · obtain ⟨g, lv, hA, hb, hfree⟩ := b15_free hlo hhi2 hae hP hB
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := bw) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h18 (And.intro h23 h27))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [4100] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl hc) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · obtain ⟨hB', hsl, -⟩ := hfree _ _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x24 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      refine k _ _ ⟨hB', by rw [Tactic.rf_get_x9]; exact hw,
        (Tactic.rf_get_x18 ..).trans (hsl 0x40 (by decide)).symm, ?_⟩
      have hne : BitVec.ofNat 64 X.env.alloc.heap ≠ X.at_ 0x178 := fun e => by
        have e1 := congrArg BitVec.toNat e
        rw [hAd, Ctx.at_toNat hlo hhi2 (o := 0x178) (by decide)] at e1
        have := X.env.stat_le_stack
        have : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
        omega
      rw [Tactic.rf_get_x21, ← b15_rp hB', MachineState.getMem_setMem_ne fun e => hne e.symm]
      rfl

end Rv64mc.ProofF.Whir.StackedOpening.A15
