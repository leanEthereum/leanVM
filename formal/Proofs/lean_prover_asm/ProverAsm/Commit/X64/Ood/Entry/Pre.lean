module

public import ProverAsm.Commit.X64.Ood.Entry.After
import ProverAsm.Heavy

/-!
# `OodPre` at 3677

`oodPre_of_after`: from `CommitPre` and `OodEntry` at 3267 and `After` at the end, `ood_sample`'s precondition holds,
given the end's registers, four frame words and the `ProverState` there.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement (TablesAt RodataSafe TlsIndexAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open ProverAsm.Commit.X64 (Apart.symm)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m' : MachineData} {lines : Nat → BitVec 64 × Nat} {ptr : BitVec 64} {cap : Nat}

/-- `ood_sample`'s argument regions at the end, by the start's addresses. -/
theorem regions_end (hrsp : rspOf m' = rspOf m0) (h160 : frameWord m' 160 = frameWord m0 1832) :
    proveOodLoc.regions m' ptr cap msg.length =
      [(frameAt m0 960, 288), (ptr, cap), msgR m0 msg, (frameAt m0 2360, 56)] := by
  have fa : ∀ o, frameAt m' o = frameAt m0 o := fun o => by unfold frameAt; rw [hrsp]
  show [(frameAt m' 960, 288), (ptr, cap), (BitVec.ofNat 64 (frameWord m' 160), 8 * msg.length),
    (frameAt m' 2360, 56)] = _
  rw [fa, fa, h160]
  rfl

/-- The frame's slots that `ood_sample` writes are above the return address and off the `ProverState` and the
claim. -/
theorem slots_ok : ∀ s ∈ [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)],
    (8 ≤ s.1 ∧ 0 < s.2 ∧ s.1 + s.2 ≤ 2888) ∧ (s.1 + s.2 ≤ 960 ∨ 1248 ≤ s.1) ∧ (s.1 + s.2 ≤ 2360 ∨ 2416 ≤ s.1) := by
  decide

/-- A slot at the end is one of the start's. -/
theorem slot_end (hrsp : rspOf m' = rspOf m0) {r : BitVec 64 × Nat} (hr : r ∈ proveOodLoc.frame m') :
    ∃ s ∈ [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)], r = (frameAt m0 s.1, s.2) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact ⟨s, hs, by unfold frameAt; rw [hrsp]⟩

/-- `ood_sample`'s writable regions at the end, by kind. -/
theorem kind_rw (hrsp : rspOf m' = rspOf m0) (h160 : frameWord m' 160 = frameWord m0 1832) {r : BitVec 64 × Nat}
    (hr : r ∈ argW m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)) : Kind sc m0 msg (ptr, cap) r := by
  unfold argW at hr
  rw [regions_end hrsp h160] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .slot 960 288 (by decide) (by decide) (by decide)
  · exact .block
  · exact .held _ List.mem_cons_self
  · exact .slot 2360 56 (by decide) (by decide) (by decide)
  · exact .held _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- `ood_sample`'s regions at the end, by kind. -/
theorem kind_all (hrsp : rspOf m' = rspOf m0) (h160 : frameWord m' 160 = frameWord m0 1832) {r : BitVec 64 × Nat}
    (hr : r ∈ argRegions m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++
      proveOodLoc.frame m') : Kind sc m0 msg (ptr, cap) r := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp (arg_mem hr) with hr | hr
    · exact kind_rw hrsp h160 hr
    · exact .held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · obtain ⟨s, hs, rfl⟩ := slot_end hrsp hr
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := slots_ok s hs
    exact .slot _ _ h1 h2 h3

/-- **`ood_sample`'s writable regions are pairwise apart at the end.** -/
theorem pairwise_end (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (ptr, cap) m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hl : 1 ≤ msg.length)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (h160 : frameWord m' 160 = frameWord m0 1832) :
    (argW m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)).Pairwise
      fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hmsg : msgR m0 msg ∈ heldR sc m0 msg := List.mem_cons_self
  have hit : itR sc ∈ heldR sc m0 msg := List.mem_cons_of_mem _ List.mem_cons_self
  have hnwF : NoWrap (rspOf m0) 2888 := e.frame.2.1
  have bS : ∀ o n, 8 ≤ o → 0 < n → o + n ≤ 2888 → Apart ptr cap (frameAt m0 o) n := fun o n h1 h2 h3 =>
    a.block_apart (r := (frameAt m0 o, n)) h2
      ((Kind.slot (sc := sc) (msg := msg) (b := (ptr, cap)) o n h1 h2 h3).facts a hS h hl e).2.1.1
      fun q hq => held_frag h.2.2.2.1 hS e (e.frame.inFrag_slot h3 hq)
  have bH : ∀ r ∈ heldR sc m0 msg, Apart ptr cap r.1 r.2 := fun r hr =>
    a.block_apart (heldR_pos hl hr) (e.regs.entry (held_mem hr)).1.1 fun q hq => held_reg h e hr hq
  have h1 := slot_toNat e (o := 960) (by decide)
  have h2 := slot_toNat e (o := 2360) (by decide)
  have hpsc : Apart (frameAt m0 960) 288 (frameAt m0 2360) 56 := by
    unfold Apart
    omega
  have hmi : Apart (msgR m0 msg).1 (msgR m0 msg).2 (itR sc).1 (itR sc).2 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp e.regs.pw).2).1 _ List.mem_cons_self
  unfold argW
  rw [regions_end a.rsp h160]
  simp only [List.cons_append, List.nil_append]
  refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => ?_)
    (List.pairwise_singleton _ _))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Apart.symm (bS 960 288 (by decide) (by decide) (by decide))
    · exact slot_held e (o := 960) (n := 288) (by decide) (by decide) (by decide) hmsg
    · exact hpsc
    · exact slot_held e (o := 960) (n := 288) (by decide) (by decide) (by decide) hit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact bH _ hmsg
    · exact bS 2360 56 (by decide) (by decide) (by decide)
    · exact bH _ hit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Apart.symm (slot_held e (o := 2360) (n := 56) (by decide) (by decide) (by decide) hmsg)
    · exact hmi
  · obtain rfl := List.mem_singleton.mp hr
    exact slot_held e (o := 2360) (n := 56) (by decide) (by decide) (by decide) hit

/-- **A read-only region is apart from each writable one at the end.** -/
theorem cross_end (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (ptr, cap) m')
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (h160 : frameWord m' 160 = frameWord m0 1832)
    {t : BitVec 64 × Nat} (ht : t ∈ oodRo) {r : BitVec 64 × Nat}
    (hr : r ∈ argW m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)) : Apart t.1 t.2 r.1 r.2 := by
  have hth : t ∈ heldR sc m0 msg := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
  unfold argW at hr
  rw [regions_end a.rsp h160] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Apart.symm (slot_held e (o := 960) (n := 288) (by decide) (by decide) (by decide) hth)
  · exact Apart.symm (a.block_apart (oodRo_pos ht) (e.regs.entry (held_mem hth)).1.1 fun q hq =>
      held_reg h e hth hq)
  · exact e.regs.cross ht (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Apart.symm (slot_held e (o := 2360) (n := 56) (by decide) (by decide) (by decide) hth)
  · exact e.regs.cross ht (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **The frame's slots that `ood_sample` writes are apart from its regions at the end.** -/
theorem slots_apart_end (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (ptr, cap) m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (h160 : frameWord m' 160 = frameWord m0 1832) :
    RegionsApart (proveOodLoc.frame m') (argRegions m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)
      (addrOf inTaskTlsIndexLabel)) := by
  rintro q ⟨r, hr, hin⟩ ⟨r', hr', hin'⟩
  obtain ⟨s, hs, rfl⟩ := slot_end a.rsp hr
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := slots_ok s hs
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  have hfa := slot_toNat e (o := s.1) (by omega)
  have hnw : NoWrap (frameAt m0 s.1) s.2 := by unfold NoWrap; rw [hfa]; omega
  have frag : ∀ o n, o + n ≤ 2888 → 0 < n → (s.1 + s.2 ≤ o ∨ o + n ≤ s.1) →
      ¬ InRange (frameAt m0 o) n q := fun o n hon hn hap hq => by
    have hfo := slot_toNat e (o := o) (by omega)
    exact Fragment.not_apart hnw (by unfold NoWrap; rw [hfo]; omega) hin hq
      (by unfold Apart; rw [hfa, hfo]; omega)
  have held : ∀ r ∈ heldR sc m0 msg, ¬ InRange r.1 r.2 q := fun r hr hq =>
    Fragment.not_apart hnw (e.regs.entry (held_mem hr)).1.1 hin hq (slot_held e h1 h3 h2 hr)
  rcases List.mem_append.mp (arg_mem hr') with hr' | hr'
  · unfold argW at hr'
    rw [regions_end a.rsp h160] at hr'
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact frag 960 288 (by decide) (by decide) h4 hin'
    · exact a.new (held_frag h.2.2.2.1 hS e (e.frame.inFrag_slot h3 hin)) hin'
    · exact held _ List.mem_cons_self hin'
    · exact frag 2360 56 (by decide) (by decide) h5 hin'
    · exact held _ (List.mem_cons_of_mem _ List.mem_cons_self) hin'
  · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')) hin'

/-- **The enclosing frame at the end** (`FragmentFrame`), with `ood_sample`'s regions. -/
theorem frame_end (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (ptr, cap) m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (h160 : frameWord m' 160 = frameWord m0 1832) :
    FragmentFrame σ' pool wp cell T { sc with lines := lines } S 2888
      (argRegions m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++
        proveOodLoc.frame m') m' oodRo := by
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  have hF := e.frame
  have hfb : Fragment.fragBase m' = Fragment.fragBase m0 := by
    show rspOf m' - BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 8
    rw [a.rsp]
  have hsr : ∀ q, scratchRet m' S q → scratchRet m0 S q := fun q hq => by
    unfold scratchRet at hq ⊢
    rwa [a.rsp] at hq
  have hfr : ∀ i < 2888 + 8, Held σ0 T sc pv m0 (Fragment.fragBase m0 + BitVec.ofNat 64 i) := fun i hi =>
    held_frag hRt hS e (inRange_add _ hi)
  -- a held byte that the start keeps off the frame and the regions is off the end's regions
  have off : ∀ q, Held σ0 T sc pv m0 q →
      ¬ InRegions ((Fragment.fragBase m0, 2888 + 8) :: startR sc m0 msg pv) q →
      ¬ InRegions ((Fragment.fragBase m', 2888 + 8) :: (argRegions m' ptr cap msg.length
        (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m')) q := by
    rintro q hq h0 ⟨r, hr, hin⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · have hin' : InRange (Fragment.fragBase m') (2888 + 8) q := hin
      rw [hfb] at hin'
      exact h0 ⟨_, List.mem_cons_self, hin'⟩
    · exact (kind_all (sc := sc) a.rsp h160 hr).not_in a e hq h0 hin
  have hsh := hF.sharedApart
  refine ⟨by rw [a.rsp]; exact hF.1, by rw [a.rsp]; exact hF.2.1, fun i hi => ?_, fun i hi => ?_, ?_, ?_,
    fun q hq hs => a.regions (held_scr hRt e (hsr q hq)) hs, ?_⟩
  · have := a.some (hfr (i + 8) (by omega))
    rwa [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel, ← a.rsp] at this
  · show ¬ σ'.own (Fragment.fragBase m' + _) ∧ ¬ InRegions _ (Fragment.fragBase m' + _)
    rw [hfb]
    exact ⟨a.own (hfr i hi), a.regions (hfr i hi)⟩
  · refine ⟨fun q hp => a.statics h e hp, hsh.2.1, hsh.2.2.1, fun q hq => ?_, fun hT q hq => ?_, fun hT => ?_⟩
    · -- what a dispatch reads
      have hq0 := shared_back a.rt hq
      obtain ⟨hs, -, hgot, hin⟩ := hsh.2.2.2.1 q hq0
      have hH := held_shared h e hq0
      refine ⟨fun hq => hs (hsr q hq), a.own hH, hgot, fun ⟨r, hr, h1⟩ => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact a.regions hH ⟨r, hr, h1⟩
      · exact off q hH (fun ⟨r, hr, h1⟩ => hin ⟨r, List.mem_append_right _ hr, h1⟩) ⟨r, hr, h1⟩
    · -- what only the threads' code reads
      obtain ⟨hs, -, hgot, -, hrg⟩ := hsh.2.2.2.2.1 hT q hq
      have hH := held_thread e hT hq
      refine ⟨fun hq => hs (hsr q hq), a.own hH, hgot, a.regions hH, fun r hr hin => ?_⟩
      have hframe : ¬ Fragment.InFrag m0 2888 q := fun hf => argRo_size (hrg _ List.mem_cons_self hf) rfl
      -- a writable held region is none of the read-only ones
      have hself : ∀ r ∈ [msgR m0 msg, itR sc], ¬ InRange r.1 r.2 q := fun r hr hin => by
        have hrh : r ∈ heldR sc m0 msg := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        have hrw : r ∈ frameR m0 :: msgR m0 msg :: itR sc :: pv.block 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnw := (e.regs.entry (held_mem hrh)).1.1
        exact Fragment.not_apart hnw hnw hin hin (e.regs.cross
          (hrg r (List.mem_cons_of_mem _ (List.mem_append_right _ hrh)) hin) hrw)
      rcases List.mem_cons.mp hr with rfl | hr
      · have hin' : InRange (Fragment.fragBase m') (2888 + 8) q := hin
        rw [hfb] at hin'
        exact (hframe hin').elim
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp (arg_mem hr) with hr | hr
        · unfold argW at hr
          rw [regions_end a.rsp h160] at hr
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact (hframe (hF.inFrag_slot (o := 960) (n := 288) (by decide) hin)).elim
          · exact (a.new hH hin).elim
          · exact (hself _ List.mem_cons_self hin).elim
          · exact (hframe (hF.inFrag_slot (o := 2360) (n := 56) (by decide) hin)).elim
          · exact (hself _ (List.mem_cons_of_mem _ List.mem_cons_self) hin).elim
        · exact hr
      · obtain ⟨s, hs, rfl⟩ := slot_end a.rsp hr
        exact (hframe (hF.inFrag_slot (slots_ok s hs).1.2.2 hin)).elim
    · -- the threads stay ready to start
      have hst : StartReady σ0 T sc.tbs m'.dmem := hsh.2.2.2.2.2.of_agree
        (fun hT q hq _ => a.some (held_shared h e (.inr (.inr ⟨hT, hq⟩)))) fun hT q hq => by
          obtain ⟨hs, -, -, -, hrg⟩ := hsh.2.2.2.2.1 hT q hq
          refine a.get (held_thread e hT hq) ⟨hs, fun hp => ?_, fun hf =>
            argRo_size (hrg _ List.mem_cons_self hf) rfl⟩
          obtain ⟨h1, h2⟩ := (h.2.2.2.2.1.2.2.2 hT).2.2 q hq
          exact hp.elim h1 fun hl => h2 hl.2
      have hst' : StartReady σ' T sc.tbs m'.dmem := by
        unfold StartReady StartApart StartMem at hst ⊢
        rwa [a.rt.2.2.2.2.2.2.2.2]
      exact hst' hT
  · show GotApart (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    exact hF.gotApart
  · show StackOffLive σ' (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    refine hF.stackOffLive.of_dispatchRt a.rt (Nat.succ_pos _) hF.noWrap fun i hi => ?_
    have := (hfr i hi).1
    exact ⟨fun h => this (.inl h), fun h => this (.inr h)⟩

/-- **`ood_sample`'s regions at the end** (`RegionsRo`). -/
theorem regions_ro_end (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (ptr, cap) m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hl : 1 ≤ msg.length)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (h160 : frameWord m' 160 = frameWord m0 1832) :
    RegionsRo σ' m' S (argW m' ptr cap msg.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)) oodRo := by
  have key : ∀ r, Kind sc m0 msg (ptr, cap) r → OffStack m' S r.1 r.2 ∧ (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧
      GotApart r.1 r.2 := fun r hr => by
    obtain ⟨-, h2, h3, h4⟩ := hr.facts a hS h hl e
    refine ⟨?_, fun i hi => (h4 _ (inRange_add _ hi)).1, h3⟩
    unfold OffStack at h2 ⊢
    rwa [a.rsp]
  exact ⟨⟨fun r hr => key r (kind_rw (sc := sc) a.rsp h160 hr), pairwise_end a hS h hl e h160⟩,
    fun t ht => key t (.held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))),
    fun t ht r hr => cross_end a h e h160 ht hr⟩

/-- **`ood_sample`'s precondition at 3677**: from `CommitPre` and `OodEntry` at 3267, what the way leaves (`After`),
the registers and frame words at the end, the `ProverState` and `IN_TASK`'s two words there (`Left.inTask`, then
`root_inTask`). -/
theorem oodPre_of_after {pv' : VecHdr} {sponge' : Sponge} {proof' : List UInt8}
    (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (pv'.ptr, pv'.cap.toNat) m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hdf : m'.df = false)
    (hbp : reg m' .rbp = BitVec.ofNat 64 (frameWord m0 1696)) (h13 : reg m' .r13 = BitVec.ofNat 64 (frameWord m0 136))
    (h14 : reg m' .r14 = BitVec.ofNat 64 (frameWord m0 1840)) (h1696 : frameWord m' 1696 = frameWord m0 1696)
    (h136 : frameWord m' 136 = frameWord m0 136) (h120 : frameWord m' 120 = frameWord m0 1992)
    (h160 : frameWord m' 160 = frameWord m0 1832) (hg : sponge'.ground = none)
    (hps : ProverAsm.Statement.TranscriptTier.ProverStateAt σ' m'.dmem (frameAt m0 960) sponge' proof' []
      ⟨pv', ⟨0, p⟩, []⟩)
    (hit : WordAt m'.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) :
    OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc sponge' proof' pv'.ptr pv'.cap.toNat msg
      m' := by
  have hl := msg_pos h
  obtain ⟨-, hal, -, hRt, -, -, -, -, -, hrc, hks, hlen, hN6, hρ, hNρ, ⟨nL, hnL, -, hnL64⟩, -, -, -, -, -, hpf, -⟩ := id h
  have hstk := hRt.1
  have hfa : ∀ o, frameAt m' o = frameAt m0 o := fun o => by unfold frameAt; rw [a.rsp]
  have hpsl : proveOodLoc.ps m' = frameAt m0 960 := hfa 960
  have hst : proveOodLoc.stack m' = proveCommitLoc.msg m0 := by
    show BitVec.ofNat 64 (frameWord m' 160) = BitVec.ofNat 64 (frameWord m0 1832)
    rw [h160]
  have hlogN : proveOodLoc.logN m' = proveCommitLoc.logN m0 := h120
  have hO : ∀ {x : BitVec 64} {n : Nat}, OffStack m0 S x n → OffStack m' S x n := fun h => by
    unfold OffStack at h ⊢
    rwa [a.rsp]
  have hsr : ∀ q, scratchRet m' S q → scratchRet m0 S q := fun q hq => by
    unfold scratchRet at hq ⊢
    rwa [a.rsp] at hq
  have hin : ∀ {r : BitVec 64 × Nat}, r ∈ oodRo → r ∈ heldR sc m0 msg := fun hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have hF' := frame_end a hS h e h160
  have hla := a.rt.1.2.1
  obtain ⟨-, hnwB, hB0, hB63, hBpos, -⟩ := hla.2.2 _ a.live
  -- the read-only data
  have safe : ∀ r ∈ heldR sc m0 msg, Mapped m'.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σ'.own (r.1 + BitVec.ofNat 64 i) ∧
      ¬ PoolMem pool wp T m'.dmem (r.1 + BitVec.ofNat 64 i) := fun r hr =>
    ⟨fun i hi => a.some (held_reg h e hr (inRange_add _ hi)), fun i hi =>
      ⟨a.own (held_reg h e hr (inRange_add _ hi)), a.not_pool (reg_off hstk hS e hr (inRange_add _ hi)).2.1⟩⟩
  have keep : ∀ r ∈ heldR sc m0 msg, ∀ o n v : Nat, o + n ≤ r.2 →
      WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v → WordAt m'.dmem (r.1 + BitVec.ofNat 64 o) n v :=
    fun r hr o n v hon hw => hw.of_agree fun i hi => by
      rw [addr_add]
      exact a.get_reg hS h e hr (by omega)
  have htb : ∀ t ∈ oodTables, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ (oodRo : List (BitVec 64 × Nat)) :=
    fun t ht => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have hrcM : rcR ∈ (oodRo : List (BitVec 64 × Nat)) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hvt : ∀ v ∈ mleEvalVtables ++ fillEqVtables, (addrOf v.1, vtableCall + 8) ∈ (oodRo : List (BitVec 64 × Nat)) :=
    fun v hv => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)))
  have htlI : (addrOf inTaskTlsIndexLabel, 16) ∈ (oodRo : List (BitVec 64 × Nat)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
  have htlW : (addrOf workerIdTlsIndexLabel, 16) ∈ (oodRo : List (BitVec 64 × Nat)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
  -- the panic counter, which a dispatch reads
  have hpanic : ∀ q, InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q →
      DispatchReads pool wp T cell m0.dmem q := fun q hq => by
    rw [panicCountAddr_eq] at hq
    exact .inr (.inr (.inr (.inr hq)))
  -- the `ProverState`'s fields
  obtain ⟨hfs, ⟨⟨hc, hptr, hln, hle⟩, -, hby⟩, ⟨hc0, hp0, hl0, -⟩, -⟩ := hps
  have w8 : ∀ (x : BitVec 64) (k : Nat), x + BitVec.ofNat 64 k + 8#64 = x + BitVec.ofNat 64 (k + 8) := fun x k =>
    addr_add x k 8
  have w16 : ∀ (x : BitVec 64) (k : Nat), x + BitVec.ofNat 64 k + 16#64 = x + BitVec.ofNat 64 (k + 16) := fun x k =>
    addr_add x k 16
  rw [w8] at hptr hp0
  rw [w16] at hln hl0
  have hlen64 : proof'.length < 2 ^ 64 := Nat.lt_of_le_of_lt hle pv'.cap.isLt
  have hcap : UsizeAt m'.dmem (off (proveOodLoc.ps m') 240) pv'.cap.toNat := by
    rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hc pv'.cap.isLt
  refine ⟨hdf, by rw [a.rsp]; exact hal, hF', ⟨⟨?_, ?_, fun i hi => ?_⟩, a.rt.1.1, hla, fun q hq =>
      a.own (held_scr hRt e (hsr q hq)), a.rt.1.2.2, fun l hl i hi hs => hRt.2.2.2.2.2 l hl i hi (hsr _ hs)⟩,
    a.rt.2.2.1, ⟨?_, ?_⟩, fun t ht => ⟨⟨fun i hi => ?_, (e.tables t ht).1.2⟩,
      (safe _ (hin (htb t ht))).1, (e.tables t ht).2.2.1, ?_⟩,
    fun v hv => ⟨keep _ (hin (hvt v hv)) vtableCall 8 _ (Nat.le_refl _) (e.vtables v hv).1, (e.vtables v hv).2⟩,
    fun i hi => (a.get_reg hS h e (hin hrcM) hi).trans (hrc i hi), by rw [hpsl]; exact hfs, hg,
    ⟨pv'.cap.toNat, hcap, ?_, ?_, hle, hB63, hB0, ?_, hby⟩, hcap, ?_, ⟨p.toNat, ?_⟩, ?_, a.live, hle, ?_, ?_, hl, ?_,
    ?_, ?_, fun i hi => ?_, regions_ro_end (sc := sc) a hS h hl e h160, fun r hr => ?_,
    slots_apart_end (sc := sc) a hS h e h160,
    fun q hs ⟨r, hr, hq⟩ => (((kind_all (sc := sc) a.rsp h160 hr).facts a hS h hl e).2.2.2 q hq).2 hs, ⟨hO hpf.1, ?_⟩, ?_,
    ⟨fun r hr => ?_, fun q hq hs => a.regions (held_scr hRt e (hsr q hs)) hq, (safe _ (hin htlI)).1, ?_, ?_⟩,
    fun r hr => ?_, (safe _ (hin htlW)).1, e.worker.2.1, ?_⟩
  · rw [a.rsp]; exact hstk.1
  · rw [a.rsp]; exact hstk.2.1
  · rw [a.rsp]
    exact a.some (held_scr hRt e (inRange_add _ hi))
  · show reg m' .rbp = BitVec.ofNat 64 (frameWord m' 1696)
    rw [hbp, h1696]
  · show reg m' .r13 = BitVec.ofNat 64 (frameWord m' 136)
    rw [h13, h136]
  · exact (a.get_reg hS h e (hin (htb t ht)) hi).trans ((e.tables t ht).1.1 i hi)
  · have := (e.tables t ht).2.2.2
    unfold ProverAsm.Statement.stackOf at this ⊢
    rwa [a.rsp]
  · rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hptr pv'.ptr.isLt
  · rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hln hlen64
  · have hnw : pv'.ptr.toNat + pv'.cap.toNat ≤ 2 ^ 64 := hnwB
    show pv'.ptr.toNat + proof'.length ≤ 2 ^ 64
    have hle' : proof'.length ≤ pv'.cap.toNat := hle
    omega
  · rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hc0 (by decide)
  · rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hp0 p.isLt
  · rw [hpsl]
    exact Bus.X64.usizeAt_of_wordAt hl0 (by decide)
  · -- the message
    rw [hst]
    refine ⟨hks.1, fun i hi => (a.get_reg hS h e (r := msgR m0 msg) List.mem_cons_self ?_).trans (hks.2 i hi)⟩
    rw [ks_length] at hi
    exact hi
  · have hnw : (proveCommitLoc.msg m0).toNat + 8 * msg.length ≤ 2 ^ 64 := hks.1
    show (reg m' .r14).toNat = msg.length
    rw [h14, show frameWord m0 1840 = msg.length from hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [hlogN, hnL, show proveCommitLoc.logN m0 = 6 + (proveCommitLoc.logN m0 - 6) by omega, Nat.add_sub_cancel_left,
      Nat.pow_add]
    exact Nat.mul_le_mul_right _ hnL64
  · rw [hlogN]; omega
  · rw [hlogN]; omega
  · -- the claim
    show (m'.dmem.get? (frameAt m' 2360 + BitVec.ofNat 64 i)).isSome
    rw [hfa]
    exact a.some (held_frag hRt hS e (e.frame.inFrag_slot (o := 2360) (n := 56) (by decide) (inRange_add _ hi)))
  · -- the slots
    obtain ⟨s, hs, rfl⟩ := slot_end a.rsp hr
    exact fun i hi => a.some (held_frag hRt hS e (e.frame.inFrag_slot (slots_ok s hs).1.2.2 (inRange_add _ hi)))
  · -- the panic counter is off the regions
    rintro q ⟨x, hx, hq⟩ ⟨r, hr, hq'⟩
    rw [List.mem_singleton] at hx
    subst hx
    have hrd := hpanic q hq
    have hH := held_shared h e (.inl hrd)
    rcases List.mem_append.mp hr with hr | hr
    · exact (kind_all (sc := sc) a.rsp h160 hr).not_in a e hH (fun ⟨r, hr, h1⟩ =>
        (e.frame.sharedApart.2.2.2.1 q (.inl hrd)).2.2.2 ⟨r, List.mem_append_right _ hr, h1⟩) hq'
    · exact a.regions hH ⟨r, hr, hq'⟩
  · -- the tables, the panic counter, the round constants
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact safe r (hin (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))))
    rcases List.mem_cons.mp hr with rfl | hr
    · have hH : ∀ i < 8, Held σ0 T sc pv m0 (ProverAsm.Statement.TranscriptTier.panicCountAddr + BitVec.ofNat 64 i) :=
        fun i hi => held_shared h e (.inl (hpanic _ (inRange_add _ hi)))
      refine ⟨fun i hi => a.some (hH i hi), fun i hi => ⟨a.own (hH i hi), fun hp => a.statics h e hp ?_⟩⟩
      have hq := inRange_add ProverAsm.Statement.TranscriptTier.panicCountAddr hi
      rw [panicCountAddr_eq] at hq ⊢
      exact .inr (.inr (.inr hq))
    · obtain rfl := List.mem_singleton.mp hr
      exact safe _ (hin hrcM)
  · -- the vtables and `IN_TASK`'s `tls_index`
    rcases List.mem_append.mp hr with hr | hr
    · exact safe r (hin (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain rfl := List.mem_singleton.mp ht
      exact safe _ (hin htlI)
  · exact hit.1
  · exact hit.2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact safe _ (hin htlW)
  · exact keep _ (hin htlW) 8 8 _ (Nat.le_refl 16) e.worker.2.2

end

end

#guard_axioms oodPre_of_after

end ProverAsm.Commit.X64.Ood.Entry
