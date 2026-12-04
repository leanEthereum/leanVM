import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15b
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15c
import Rv64mcFaithful.ProofF.Whir.SampleQueriesFrame

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15q

  **A15's queries** (labels 1694 to 1704, 1779 to 1782, 2049): `sample_queries` into the slot `0x2c0`, to `N1705`
  on `Ok`; on `Err` to the join `E2050`.

  ## Main definitions

  * `N1705`

  ## Main results

  * `a15q`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)

/-- **After the queries, `Ok`** (label 1705): the queries at `x26` (capacity in `x27`, count in `x9`), `-1` in
`x19`, the claim's low limb in `x21`, the rest `afterQ`. -/
def N1705 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t fo qs bRd bSub bFo bQ qc, fo.length = nF X cfg ℓ al ∧ qs.length = cfg.queries.getD ℓ 0 ∧
    Rest X (afterQ X cfg sc ℓ s c al rs sub fo qs) t ∧ PRest X (afterQFail X cfg sc ℓ s c al rs sub fo qs) t ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo ++ bQ)
      (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0)) r M ∧
    Tr X M t ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M fo bFo ∧
    r .x27 = BitVec.ofNat 64 qc ∧ BodyAtH 8 WEl M qc (r .x26) qs bQ ∧ F15 X cfg ℓ s c al rs sub M ∧
    M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x9 = BitVec.ofNat 64 qs.length ∧ r .x19 = 0xffffffffffffffff#64 ∧ r .x21 = (Model.limbs c).1

/-! ## `sample_queries`' arguments and frame (as `PA8c`'s) -/

/-- **`sample_queries`' arguments on the caller's transcript's sponge**, with the slot at `0x2c0`. -/
theorem sq_pre15 {X : Ctx} {top : Word} {m M : MachineState} {t : Model.TState} {lv : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hW : WindowsH X.env top m)
    (hx2 : X.regs .x2 = top) (hsp : X.sp.toNat = top.toNat - 896)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hT : Tr X M t) (hlv : ∀ b ∈ X.live, b ∈ lv) :
    Rv64mc.Spec.Transcript.SpongeAt M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) t.sponge ∧
      ReadOk X.env X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge)
        GenF.Layouts.Sponge.byteSize ∧
      DstOk X.env X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) GenF.Layouts.Sponge.byteSize ∧
      ProtH X.env lv X.sp (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge)
        GenF.Layouts.Sponge.byteSize ∧
      Rv64mc.Spec.Transcript.Apart (X.sp + 704#64) GenF.Layouts.ResultVecU64.byteSize
        (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) GenF.Layouts.Sponge.byteSize := by
  have e0 : X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = X.regs .x10 := by
    simp [GenF.Layouts.Transcript.sponge]
  rw [e0]
  have hA := tr_win hP hW hx2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hx := congrArg BitVec.toNat hx2
  obtain ⟨-, -, hOT, -⟩ := id hP
  obtain ⟨hs, hD⟩ := dx_pre hP hW hx2 (by omega) hT
  have e7 := Ctx.at_toNat hlo (by omega) (o := 704) (by decide)
  rw [show X.sp + 704#64 = X.at_ 704 from rfl]
  have h8 : (X.regs .x10).toNat / 8 * 8 = (X.regs .x10).toNat := by omega
  simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.ResultVecU64.byteSize]
  refine ⟨hs, .inr ⟨?_, ?_⟩, hD, ⟨by omega, fun x h1 h2 => ⟨by omega, by omega, fun hb ht => ?_⟩⟩, ?_⟩
  · rw [inWindow_iff, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · omega
  · unfold OffFree at hOT
    simp only [GenF.Layouts.Transcript.byteSize] at hOT
    rcases hOT with h | h | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact ⟨b, hlv b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · unfold Rv64mc.Spec.Transcript.Apart
    omega

theorem blOf_ne15 (logN rate : Nat) (al : List E) : blOf logN rate al ≠ 0 := by
  unfold blOf
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64 : Word).toNat = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))] at this
  exact absurd this (Nat.two_pow_pos _).ne'

/-- **`sample_queries`' write set**, from the frame: a step's at the entry's top, or the caller's sponge. -/
theorem sqW15 {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (hw : HeapW X.env lv [] QueriesOut regs M a) :
    StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize) := by
  have e := Ctx.at_toNat hlo hhi (o := 0x2c0) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH QueriesOut SretOut spongeAddr at hw
  rw [h2, h10, h11, show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = X.regs .x10 by
    simp [GenF.Layouts.Transcript.sponge]] at hw
  simp only [GenF.Layouts.ResultVecU64.byteSize] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl (.inl ⟨h.1, by omega⟩)
  · exact .inl (.inl ⟨by omega, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`sample_queries`' frame as `call_post` takes it** (slot or transcript). -/
theorem sq_hk15 {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M m1 : MachineState}
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a) :
    ∀ a, ¬ HeapW X.env lv [] (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecU64.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs M a →
      m1.getMem a = M.getMem a := fun a ha => hk a fun hw => ha (by
  unfold HeapW MayWriteH QueriesOut SretOut spongeAddr at *
  rw [show regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = regs .x11 by
    simp [GenF.Layouts.Transcript.sponge]] at hw
  rcases hw with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr ⟨h.1, by
      have := h.2; simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at this ⊢; omega⟩))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h)))

/-- **The caller's transcript after a sponge-only write** (`sample_queries`): the sponge `s`, the rest kept. -/
theorem tr_sq15 {X : Ctx} {g : LHeap} {lv : List Hole} {M m1 : MachineState} {t : Model.TState}
    {s : Model.SpongeRust} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hae : X.env.alloc = AllocEnv.image) (hAt : AllocAt X.env.alloc M g lv) (hlv : ∀ b ∈ X.live, b ∈ lv)
    (hlo : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat) (hT : Tr X M t)
    (hs : Rv64mc.Spec.Transcript.SpongeAt m1 (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s)
    (hf : FrameW (fun a => StepW X.env lv (X.regs .x2) a ∨ ((X.regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x10).toNat + GenF.Layouts.Sponge.byteSize)) M m1) :
    Tr X m1 { t with sponge := s } := by
  have hg := hAt.1
  have hn := hT.1.nowrap
  have hsa := (TranscriptStep.sponge0 hT.1).aligned
  have hD := hP.1.2.1
  obtain ⟨-, hbsl, hOT, hOP, -⟩ := id hP
  have hR := hP.1.2.2.1
  rw [← hT.2] at hR hOP
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have trW : ∀ x : Word, (X.regs .x10).toNat + 328 ≤ x.toNat → x.toNat < (X.regs .x10).toNat + 360 →
      m1.getMem x = M.getMem x := fun x h1 h2 => hf x (by
    rintro (h | h)
    · exact region_nWG hg hlo hlv (by decide) hsa hD hOT (by omega)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega) h
    · simp only [GenF.Layouts.Sponge.byteSize] at h; omega)
  have e328 : (X.regs .x10 + BitVec.ofNat 64 328).toNat = (X.regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have e336 : (X.regs .x10 + BitVec.ofNat 64 336).toNat = (X.regs .x10).toNat + 336 := toNat_add_ofNat (by omega)
  have hpa : proofAddr m1 (X.regs .x10) = proofAddr M (X.regs .x10) := trW _ (by
    simp only [GenF.Layouts.Transcript.proof]; omega) (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have h1 := hT.1.of_sponge hs ((trW _ (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)
    (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)).trans hT.1.streamOffset) hf
    (fun x h1 h2 hw => by
      rcases hw with h | h
      · exact region_nWG hg hlo hlv (by decide) hsa hD hOT (by simp only [GenF.Layouts.Transcript.proof] at h1; omega)
          h2 h
      · simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.proof] at h h1; omega)
    (fun x h1 h2 hw => by
      rcases hw with h | h
      · exact proof_nW hAt hlo hlv hae (by decide) hR hOP h1 h2 h
      · have hq1 := hT.1.proof_apart
        have hq2 := hT.1.proof.aligned
        simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize]
          at hq1 hq2 h h2
        omega)
    (fun b hb x h1 h2 hw => by
      have hbl := hlv b (hbsl b hb)
      have h8 := (hg.2.2.1.block b hbl).2.1
      rcases hw with h | h
      · exact nW_ofG hg hlo (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) h
      · have := tr_bs hP hT b hb
        simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at this h
        omega)
    hT.1.stream_le
  refine ⟨?_, hpa.trans hT.2⟩
  have e : { t with sponge := s, streamOffset := t.streamOffset } = { t with sponge := s } := by cases t; rfl
  rw [e] at h1
  exact h1

/-! ## The queries' vector -/

/-- **A `Vec<u64>`'s three words**: its capacity, its length and its buffer. -/
theorem wvec_facts {M : MachineState} {a : Word} {qs : List Word} {bs : List Hole} (hv : U64VecAtH M a qs bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 qs.length ∧
      BodyAtH 8 WEl M cap (M.getMem (a + BitVec.ofNat 64 8)) qs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hv
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (by rw [hebl] at hk; exact hk) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  rw [hnil, List.append_nil]
  simp only [GenF.Layouts.K.byteSize] at hw hbuf ⊢
  refine ⟨cap, hcap, hlen, ⟨hle, hlt, by rw [hptr]; exact hw, by rw [hptr]; exact hbuf, fun k hk => ?_⟩⟩
  have := (he k hk (by rw [hebl]; exact hk)).1
  rw [hptr]
  simpa [WEl, GenF.Layouts.K.byteSize] using this

theorem wel_keep {M M' : MachineState} : ∀ (p : Word) (x : Word), p.toNat + 8 < 2 ^ 64 →
    Agree M M' (p.toNat / 8 * 8) (p.toNat + 8) → WEl M p x → WEl M' p x := by
  intro p x hp ha he
  unfold WEl at he ⊢
  have := agree_word ha (k := 0) (by omega) (by omega) (by omega)
  simp only [BitVec.add_zero] at this
  exact this.trans he

theorem qP_eq {regs : Reg → Word} {M : MachineState} {q : Nat} (h13 : regs .x13 = BitVec.ofNat 64 q)
    (hq : q < 2 ^ 64) : queriesP regs M = allocP (8 * q) := by
  unfold queriesP abuf allocP
  rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

/-! ## After the call -/

/-- **The level's state after `sample_queries`' call**: `call_post`, with `F15`, `rounds`, the subspace, `folded`,
`2^μ` and the slots `0x298` and `0x40` kept. -/
theorem q_frame {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {fo : List E} {r r' regs : Reg → Word}
    {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bFo lv : List Hole} {g : LHeap} {h' : LHeap}
    {live' bufs : List Hole}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (h13 : regs .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0))
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hpr : PostRel lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
      (queriesP regs M) live')
    (hlv' : live'.Perm (bufs ++ lv)) (hfrs : ∀ b ∈ bufs, b ∉ lv) :
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo ++ bufs)
      (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + allocP (8 * cfg.queries.getD ℓ 0)) r' m1 ∧
    RdAt X m1 (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH m1 (X.at_ 0x220) sub bSub ∧ FoAt X r' m1 fo bFo ∧
    F15 X cfg ℓ s c al rs sub m1 ∧
    m1.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    m1.getMem (X.at_ 0x40) = M.getMem (X.at_ 0x40) ∧ m1.getMem (X.at_ 0x178) = M.getMem (X.at_ 0x178) := by
  rw [qP_eq h13 (queries_lt hOk)] at hpr
  obtain ⟨hN, hsl, hag⟩ := call_post (n := GenF.Layouts.ResultVecU64.byteSize) hP hlo hhi (by decide)
    (by decide) (by decide) hOk hG hV hLc hAt hperm hfr hhi' h2 h10 h11 (sq_hk15 hk) hc r2 hA' hpr hlv' hfrs
  have sl : ∀ q, q + 8 ≤ 0x2c0 → m1.getMem (X.at_ q) = M.getMem (X.at_ q) := fun q hq =>
    hsl q (by omega) (.inl hq)
  have hs6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl _ (by decide)
  have hs8 : ∀ q ∈ f15Slots, m1.getMem (X.at_ q) = M.getMem (X.at_ q) := by
    intro q hq
    simp only [f15Slots, List.mem_cons, List.not_mem_nil, or_false] at hq
    exact sl q (by omega)
  refine ⟨hN, RdAt.agree hRd (sl _ (by decide)) (sl _ (by decide)) (sl _ (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub hs6 (fun b hb => hag b (by simp [hb])), ⟨?_, r8.trans hFo.2⟩, f15_keep hF hs8,
    (sl _ (by decide)).trans w1e0, sl _ (by decide), sl _ (by decide)⟩
  rw [sl _ (by decide), r24]
  exact body_agree hFo.1 fun b hb => hag b (by simp [hb])

/-- **The queries' `Ok`** (labels 1699 to 1704, the tag not `-1`): `N1705`. -/
theorem q_ok {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {fo : List E}
    {r r1 r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bFo lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hae : X.env.alloc = AllocEnv.image)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
    (hTr : Tr X M t) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M) (hfl : fo.length = nF X cfg ℓ al)
    (hRs : Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t) (hPRs : PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (h12 : regs .x12 = blOf X.logN (rateOf cfg ℓ) al) (h13 : regs .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0))
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a) (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
        (queriesP regs M) live' ∧
      QueriesPost t lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
        regs M r1 m1 live')
    (hne : ¬ m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24)
    (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r25 : r' .x25 = X.regs .x10)
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r27 : r' .x27 = m1.getMem (X.sp + 704#64)) (r26 : r' .x26 = m1.getMem (X.sp + 712#64))
    (r9 : r' .x9 = m1.getMem (X.sp + 720#64)) (r19 : r' .x19 = 0xffffffffffffffff#64)
    (r21 : r' .x21 = m1.getMem (X.sp + 464#64)) :
    N1705 X cfg sc ℓ s c al rs sub r' m1 := by
  obtain ⟨h', live', hA', hpr, hq⟩ := hpost
  unfold QueriesPost at hq
  rw [h12, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (queries_lt hOk)] at hq
  rcases hrun : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t with
    _ | ⟨qs, t'⟩ <;> simp only [hrun] at hq
  · exfalso
    obtain ⟨htag, -, -⟩ := hq
    rw [h10, show X.at_ 0x2c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.tagOffset = X.sp + 704#64 from
      BitVec.add_zero _] at htag
    exact hne htag
  obtain ⟨⟨bufs, hv, hlv', hfrs⟩, hsp⟩ := hq
  obtain ⟨hN', hRd', hSb', hFo', hF', w1e0', -, -⟩ := q_frame hP hlo hhi hOk hG hV hLc hAt hperm hfr hhi' hRd hSub
    hFo hF w1e0 h2 h10 h11 h13 hk hc r2 r8 r24 hA' hpr hlv' hfrs
  rw [h10, show X.at_ 0x2c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Ok.f0 = X.at_ 0x2c0 from
    BitVec.add_zero _] at hv
  obtain ⟨qc, hcap, hlen, hbody⟩ := wvec_facts hv
  rw [e2d0] at hlen
  rw [e2c8] at hbody
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  unfold spongeAddr at hsp
  rw [h11] at hsp
  have hT' := tr_sq15 (s := t'.sponge) hP hae hAt hlvX (by omega) hTr hsp
    (fun a ha => hk a fun hw => ha (sqW15 hlo hhi h2 h10 h11 hw))
  rw [← sampleQueries_frame hrun] at hT'
  exact ⟨t', fo, qs, bRd, bSub, bFo, bufs, qc, hfl, sq_len hrun, rest_q hrun hRs, prest_q hrun hPRs, hN', hT', hRd',
    hSb', hFo', r27.trans hcap, r26 ▸ hbody, hF', w1e0', r23, r25, r18, r20, r9.trans hlen, r19,
    r21.trans hF'.2.2.2.2.1.1⟩

/-- **The queries' `Err`** (labels 1699 to 1704, 1779 to 1782, 2049): to the join `E2050`. -/
theorem q_err {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {fo : List E}
    {r r1 r' regs : Reg → Word} {M m1 : MachineState} {bV bS bR bF bA bG bRd bSub bFo lv : List Hole} {g : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hOk : LvOk X cfg ℓ) (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ al g)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al s.glued s.currentRoot bA bG)
    (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo) ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ bSub ++ bFo), b ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
    (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (hRs : Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t) (hPRs : PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t)
    (w1e0 : M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x2c0) (h11 : regs .x11 = X.regs .x10)
    (h12 : regs .x12 = blOf X.logN (rateOf cfg ℓ) al) (h13 : regs .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0))
    (hk : ∀ a, ¬ HeapW X.env lv [] QueriesOut regs M a → m1.getMem a = M.getMem a) (hc : m1.code = M.code)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
        (queriesP regs M) live' ∧
      QueriesPost t lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
        regs M r1 m1 live')
    (heq : m1.getMem (X.sp + 704#64) = 0xffffffffffffffff#64)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24)
    (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r9 : r' .x9 = m1.getMem (X.sp + 712#64))
    (r18 : r' .x18 = m1.getMem (X.sp + 64#64)) (r21 : r' .x21 = m1.getMem (X.sp + 376#64)) :
    E2050 X r' m1 := by
  obtain ⟨h', live', hA', hpr, hq⟩ := hpost
  unfold QueriesPost at hq
  rw [h12, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (queries_lt hOk)] at hq
  rcases hrun : (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)).run t with
    _ | ⟨qs, t'⟩ <;> simp only [hrun] at hq
  · obtain ⟨-, hew, rfl⟩ := hq
    obtain ⟨hN', hRd', hSb', hFo', hF', -, -, -⟩ := q_frame (bufs := []) hP hlo hhi hOk hG hV hLc hAt hperm hfr hhi'
      hRd hSub hFo hF w1e0 h2 h10 h11 h13 hk hc r2 r8 r24 hA' hpr (by simp) (by simp)
    obtain ⟨hnone, hnf⟩ := none_q hrun hRs hPRs
    rw [h10, X.at_add] at hew
    refine ⟨⟨cfg, sc, ℓ, al, s.glued, s.currentRoot, _, _, rs, sub, bRd, bSub, bFo, fo,
      (m1.getMem (X.at_ 0x128)).toNat, lvE_of hN' r2, hRd', hSb',
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]), hFo'.1,
      hF'.2.2.2.2.2.2.1, hF'.2.2.2.2.2.1, r23⟩, ⟨hnone, hnf, by rw [r9]; exact hew.ne_ok⟩, r18,
      r21.trans hF'.2.2.2.2.2.1⟩
  · exfalso
    obtain ⟨⟨bufs, hv, -⟩, -⟩ := hq
    rw [h10, show X.at_ 0x2c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Ok.f0 = X.sp + 704#64 from
      BitVec.add_zero _] at hv
    obtain ⟨qc, hcap, -, hbody⟩ := wvec_facts hv
    rw [hcap] at heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbody.2.1,
      show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
    have := hbody.2.2.1
    omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **`sample_queries`** (labels 1694 to 1704, 1779 to 1782, 2049): to `N1705` on `Ok`, `E2050` on `Err`. -/
theorem a15q (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k1705 : ∀ r M, N1705 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 3410 r M)
    (kE : ∀ r M, E2050 X r M → AtV p i Q ret top rest 4100 r M) (r : Reg → Word)
    (M : MachineState) (hC : N1694 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 3388 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, fo, bRd, bSub, bFo, hfl, hRs, hPRs, hN, hTr, hRd, hSb, hFo, hF, w1e0, e23, e25, e18, e20, e13⟩ := hC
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
  have hq := sq_pre15 (lv := lv) hP hW hx2 hsp hlo hTr fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hR := And.intro h2 (And.intro e23 (And.intro e25 (And.intro e18 (And.intro e20 e13))))
  have hSq := F.hSq t lv [] (X.τ + (P0 X cfg ℓ al + collectP (nF X cfg ℓ al) + grownP al.length s.glued.length))
  have hK := Hid.mk andI[hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hFo, hF, hRs, hPRs, hfl,
    w1e0, hq]
  clear * - hp hL hW hae hroom hal16 hx2 hsp hlo hhi2 hR hK hS hSq k1705 kE
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3410, 4100] with [hL] using [hSq]
  all_goals obtain ⟨hFr, hP, hOk, hG, hV, hLc, hAt, hperm, hfr, hhi, hTr, hRd, hSb, hFo, hF, hRs, hPRs, hfl, w1e0,
    hq⟩ := hK.get
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact blOf_ne15 _ _ _
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2.1
  · exact hq.2.2.2.1.1
  · exact hq.2.2.2.1.2
  · exact hq.2.2.2.2
  · exact ⟨g, hAt, by simp, by simpa using hhi⟩
  · exact (hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).callee (by show X.sp.toNat ≤ top.toNat; omega)
  · intro fr st r' m' ⟨h10, hr⟩ ha
    refine hS fr st r' m' ⟨h10, .inl (a15_room (δ := P0 X cfg ℓ al + collectP (nF X cfg ℓ al))
      (P := allocP (8 * cfg.queries.getD ℓ 0)) hOk hF.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 ?_ ?_)⟩ ha
    · simp only [freadsP, P0, nF]; omega
    · rwa [qP_eq rfl (queries_lt hOk)] at hr
  · exact kE _ _ (q_err hP hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hRd hSb hFo hF hRs hPRs w1e0 rfl rfl rfl rfl rfl
      hret1_14 hret1_17 hret1_16 hc
      (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..))
  · exact k1705 _ _ (q_ok hP hae hlo hhi2 hOk hG hV hLc hAt hperm hfr hhi hTr hRd hSb hFo hF hfl hRs hPRs w1e0 rfl rfl
      rfl rfl rfl hret1_14 hret1_17 hret1_16 hc
      (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..))

end Rv64mc.ProofF.Whir.StackedOpening.A15
