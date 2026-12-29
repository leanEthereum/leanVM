module

public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverAsm.Runtime.BarFix

/-!
# A quiet piece of `prove_execution` before the commitment

A piece of the code before `commit_keeping`'s start that dispatches nothing changes little: the runtime (a call of the
allocator), the stack below RSP, some slots of the frame, and at most one new heap block. `Quiet` states this. The
pool,
the workers' scratches, the message and the read-only data are as before it.

- `Quiet.byte`: a byte that was data memory and not the runtime's (`Safe`) stays both, and is in no new block;
  `Quiet.get`: it keeps its value off the stack and the written slots.
- `Quiet.dispatchRt`: the pool ready and the runtime as after one call that dispatches (`DispatchRt`), so the lemmas
  on
such calls hold.
- `Quiet.frame`: the enclosing frame (`FragmentFrame`) after it, for the same regions and the new block.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a quiet piece keeps**, from `m` with the runtime at `σ` to `m'` with the runtime at `σ'`, `S` bytes of
stack
below RSP: `slots` the frame's slots it writes, `pv` the header of the one `Vec` of bytes it may allocate. -/
structure Quiet (rt : Runtime) (S : Nat) (σ : RtState) (slots : List (Nat × Nat)) (pv : VecHdr) (m : MachineData)
    (σ' : RtState) (m' : MachineData) : Prop where
  rsp : rspOf m' = rspOf m
  inv : rt.Inv σ' m'.dmem
  liveApart : LiveApart σ' m'.dmem
  got : GotSlots σ' m'.dmem
  threads : SameThreads σ σ'
  live : KeepsLive σ σ'
  newLive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ pv.block 1
  blkLive : ∀ b ∈ pv.block 1, b ∈ σ'.live
  own : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone
  block : ∀ b ∈ pv.block 1, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone
  kept : KeptOff σ.own m.dmem m'.dmem
  hole : HoleKept m m'
  same : SameOutside m.dmem m'.dmem fun q ↦ σ.own q ∨ (m.dmem.get? q).isNone ∨ scratchRet m S q ∨
    InRegions (slots.map fun s ↦ (frameAt m s.1, s.2)) q

/-- A byte of data memory that the runtime does not own. -/
def Safe (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop := (m.dmem.get? q).isSome ∧ ¬ σ.own q

variable {rt : Runtime} {S : Nat} {σ σ' : RtState} {slots : List (Nat × Nat)} {pv : VecHdr} {m m' : MachineData}

omit [Kraken.Labels] in
theorem Safe.not_new {q : BitVec 64} (h : Safe σ m q) : ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun hn =>
  hn.elim h.2 (not_none_of_some h.1)

/-- **A safe byte stays safe, and is in no new block.** -/
theorem Quiet.byte (a : Quiet rt S σ slots pv m σ' m') {q : BitVec 64} (h : Safe σ m q) :
    Safe σ' m' q ∧ ¬ InRegions (pv.block 1) q :=
  ⟨⟨a.kept q h.2 h.1, fun ho => h.not_new (a.own q ho)⟩, fun ⟨b, hb, hq⟩ => h.not_new (a.block b hb q hq)⟩

omit [Kraken.Labels] in
/-- A slot's bytes are frame bytes. -/
theorem slots_frag (hnw : NoWrap (rspOf m) 2888) (h8 : 8 ≤ (rspOf m).toNat)
    (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) {q : BitVec 64}
    (hq : InRegions (slots.map fun s ↦ (frameAt m s.1, s.2)) q) :
    ∃ s ∈ slots, (rspOf m).toNat + s.1 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + s.1 + s.2 := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hr
  have h1 := hs s hs'
  have hn : 0 < s.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  unfold NoWrap at hnw
  have ho : (frameAt m s.1).toNat = (rspOf m).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at hq
  exact ⟨s, hs', hq⟩

/-- **A safe byte off the stack and the frame keeps its value.** -/
theorem Quiet.get (a : Quiet rt S σ slots pv m σ' m') (hnw : NoWrap (rspOf m) 2888) (h8 : 8 ≤ (rspOf m).toNat)
    (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) {q : BitVec 64} (h : Safe σ m q) (hst : ¬ scratchRet m S q)
    (hf : ¬ Fragment.InFrag m 2888 q) : m'.dmem.get? q = m.dmem.get? q := a.same q (by
  rintro (h1 | h1 | h1 | h1)
  · exact h.2 h1
  · exact not_none_of_some h.1 h1
  · exact hst h1
  · obtain ⟨s, hs', h2, h3⟩ := slots_frag hnw h8 hs h1
    have h4 := hs s hs'
    unfold NoWrap at hnw
    refine hf ?_
    unfold Fragment.InFrag
    rw [inRange_iff (by rw [Fragment.fragBase_toNat h8]; omega), Fragment.fragBase_toNat h8]
    omega)

/-- **A frame word off the stack and the written slots keeps its value.** -/
theorem Quiet.word (a : Quiet rt S σ slots pv m σ' m') (hstk : StackOk m S) (hnw : NoWrap (rspOf m) 2888)
    (h8 : 8 ≤ (rspOf m).toNat) (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888)
    (hsf : ∀ i < 2888, Safe σ m (frameAt m i)) {o : Nat} (ho : 8 ≤ o ∧ o + 8 ≤ 2888)
    (hoff : ∀ s ∈ slots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o) : frameWord m' o = frameWord m o := by
  have hnw' : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  show wordOf m'.dmem (off (rspOf m') o) 8 = wordOf m.dmem (off (rspOf m) o) 8
  rw [a.rsp]
  unfold wordOf
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  have he : off (rspOf m) o + BitVec.ofNat 64 i = frameAt m (o + i) := addr_add _ _ _
  have hN : (frameAt m (o + i)).toNat = (rspOf m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
  have h := hsf (o + i) (by omega)
  rw [he, a.same _ ?_]
  rintro (h1 | h1 | h1 | h1)
  · exact h.2 h1
  · exact not_none_of_some h.1 h1
  · have hsub := Fragment.sub_toNat hstk.1
    have := hstk.1
    unfold scratchRet at h1
    rw [inRange_iff (by rw [hsub]; omega), hsub, hN] at h1
    omega
  · obtain ⟨s, hs', h2, h3⟩ := slots_frag hnw h8 hs h1
    have := hoff s hs'
    rw [hN] at h2 h3
    omega

/-- The runtime's precondition after it. -/
theorem Quiet.rtPre (a : Quiet rt S σ slots pv m σ' m') (h : RtPre rt S σ m) : RtPre rt S σ' m' := by
  obtain ⟨hstk, -, -, hno, -, hoff⟩ := h
  have hsf : ∀ i < S + 8, Safe σ m (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := fun i hi =>
    ⟨hstk.2.2 i hi, hno _ (inRange_add _ hi)⟩
  refine ⟨⟨by rw [a.rsp]; exact hstk.1, by rw [a.rsp]; exact hstk.2.1, fun i hi => ?_⟩, a.inv, a.liveApart,
    fun q hq => ?_, a.got, fun l hl i hi hq => hoff l hl i hi ?_⟩
  · rw [a.rsp]
    exact (a.byte (hsf i hi)).1.1
  · unfold scratchRet at hq
    rw [a.rsp] at hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (a.byte (hsf i hi)).1.2
  · unfold scratchRet at hq ⊢
    rwa [a.rsp] at hq

/-! ## The pool -/

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {rs ro : List (BitVec 64 × Nat)}

/-- What the pool reads and its threads use is safe, off the stack and the frame, at the frame's start. -/
theorem shared_safe (hP : PoolReady σ T pool wp cell sc m.dmem) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    {q : BitVec 64} (hq : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) :
    Safe σ m q ∧ ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q := by
  obtain ⟨hs, ho, -, hin⟩ := hF.sharedApart.2.2.2.1 q hq
  refine ⟨⟨?_, ho⟩, hs, fun hf => hin ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩⟩
  have hst := hF.sharedApart.2.2.2.2.2
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho', hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact PoolReady.reads_mapped hP (.inl hq)
  · rw [((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho'] at hq
    exact (hst hT).1 q (.inl (.inl ⟨i, h0, hi, .inl hq⟩))
  · exact (PoolReady.tlsByte hP hi (.inr (.inl hq))).1
  · exact (hst hT).1 q (.inl hq)

/-- The bytes of the workers' scratches are safe. -/
theorem scratch_safe (hla : LiveApart σ m.dmem) (hP : PoolReady σ T pool wp cell sc m.dmem) {q : BitVec 64}
    (hq : InRegions (sc.regions T) q) : Safe σ m q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact PoolReady.tlsByte hP hi (.inl hin)
  · rw [List.mem_singleton.mp hr] at hin
    have hpos : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 => by
      have : InRange (sc.lines i).1 (lineBytes * (sc.lines i).2) q := hin
      rw [h0, Nat.mul_zero] at this
      exact Nat.not_lt_zero _ this
    have hl := (hP.1.2.2.2.1 i hi).2.1 hpos
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact ⟨(hla.2.2 _ hl).1 j hj, hla.1 _ hl j hj⟩

/-- A byte of a worker's thread-local storage is off the stack and the frame. -/
theorem tls_off (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q := by
  have hr : InRegions (sc.regions T) q := inScratch_regions hi (.inl hq)
  exact ⟨fun hs => hF.stackScratch hs hr, fun hf => (hF.byte hf).2 hr⟩

/-- **The bytes the pool reads keep their values.** -/
theorem Quiet.reads (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off m.dmem q) : m'.dmem.get? q = m.dmem.get? q := by
  rcases hq with hq | ⟨i, hi, hq⟩
  · obtain ⟨h1, h2, h3⟩ := shared_safe hP hF (.inl hq)
    exact a.get hF.2.1 hF.1 hs h1 h2 h3
  · obtain ⟨h2, h3⟩ := tls_off hF hi hq
    exact a.get hF.2.1 hF.1 hs (PoolReady.tlsByte hP hi (.inl hq)) h2 h3

/-- **The pool's memory is the same.** -/
theorem Quiet.poolMem (a : Quiet rt S σ slots pv m σ' m') (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    {q : BitVec 64} : PoolMem pool wp T m'.dmem q ↔ PoolMem pool wp T m.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT _ hq => a.reads hs hP hF (.inl (.inl ⟨hT, .inr (.inl hq)⟩))) q

/-- **The runtime and the pool after a quiet piece**, as after a call that dispatches and moves no scratch. -/
theorem Quiet.dispatchRt (a : Quiet rt S σ slots pv m σ' m')
    (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) :
    DispatchRt rt σ σ' pool wp cell T sc [] sc.lines m m' := by
  have hP' : PoolReady σ' T pool wp cell sc m'.dmem :=
    PoolReady.of_agree_lines hP a.threads a.liveApart
      (fun i hi q hq => (a.byte (PoolReady.tlsByte hP hi (.inr hq))).1.1)
      (fun q hq _ => a.reads hs hP hF hq)
      (fun _ _ _ hb => a.live _ hb) (fun b hb _ => a.live b hb) (fun q _ ho => a.own q ho)
      fun b hb => (a.newLive b hb).imp_right fun hb i hi q hq hin =>
        (a.byte (PoolReady.tlsByte hP hi hq)).2 ⟨b, hb, hin⟩
  refine ⟨⟨a.inv, a.liveApart, a.got⟩, fun b hb _ _ => a.live b hb, hP', fun q hq => ?_, fun i hi q hq => ?_,
    fun b hb hnb q hq => ?_, fun q hq => ?_, a.threads⟩
  · exact .inl ((a.poolMem hs hP hF).mp hq)
  · exact .inl (.inr (.inr ⟨i, hi, hq⟩))
  · rcases a.newLive b hb with hb | hb
    · exact absurd hb hnb
    · rcases a.block b hb q hq with h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
  · exact (a.own q hq).imp_right .inl

/-- **The enclosing frame after a quiet piece**, for the regions `rs` and new blocks `bs` among its own. -/
theorem Quiet.frame (a : Quiet rt S σ slots pv m σ' m') (hRt : RtPre rt S σ m) (hS : 8 ≤ S)
    (hs : ∀ s ∈ slots, s.1 + s.2 ≤ 2888) (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {bs : List (BitVec 64 × Nat)}
    (hbs : ∀ b ∈ bs, b ∈ pv.block 1)
    (hnr : (Fragment.fragBase m, 2888 + 8) ∉ ro) :
    FragmentFrame σ' pool wp cell T sc S 2888 (bs ++ rs) m' ro := by
  have h8 := hF.1
  have hnw := hF.2.1
  have hD := a.dispatchRt hs hP hF
  have hsh := hF.sharedApart
  have hfb : Fragment.fragBase m' = Fragment.fragBase m := by
    show rspOf m' - BitVec.ofNat 64 8 = rspOf m - BitVec.ofNat 64 8
    rw [a.rsp]
  have hfs : ∀ q, Fragment.InFrag m 2888 q → Safe σ m q := fun q hq => ⟨hF.isSome hRt.1 hS hq, (hF.byte hq).1⟩
  have hfr : ∀ i < 2888 + 8, Safe σ m (Fragment.fragBase m + BitVec.ofNat 64 i) := fun i hi =>
    hfs _ (inRange_add _ hi)
  have hsr : ∀ q, scratchRet m' S q → scratchRet m S q := fun q hq => by
    unfold scratchRet at hq ⊢
    rwa [a.rsp] at hq
  -- a safe byte in one of the end's regions is in one of the start's
  have back : ∀ q, Safe σ m q → InRegions ((Fragment.fragBase m', 2888 + 8) :: (bs ++ rs)) q →
      InRegions ((Fragment.fragBase m, 2888 + 8) :: rs) q := fun q hq ⟨r, hr, hin⟩ => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self, by rw [← hfb]; exact hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact absurd ⟨r, hbs r hr, hin⟩ (a.byte hq).2
    · exact ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  have hsz : ∀ q, 2 ≤ T → ThreadRo q → ¬ Fragment.InFrag m 2888 q := fun q hT hq hf =>
    hnr ((hsh.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self hf)
  have hthr : 2 ≤ T → ∀ q, ThreadRo q → Safe σ m q := fun hT q hq =>
    ⟨(hsh.2.2.2.2.2 hT).1 q (.inr hq), (hsh.2.2.2.2.1 hT q hq).2.1⟩
  refine ⟨by rw [a.rsp]; exact h8, by rw [a.rsp]; exact hnw, fun i hi => ?_, fun i hi => ?_, ?_, ?_,
    fun q hq => hF.stackScratch (hsr q hq), ?_⟩
  · have := (a.byte (hfr (i + 8) (by omega))).1.1
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel, ← a.rsp] at this
  · show ¬ σ'.own (Fragment.fragBase m' + _) ∧ ¬ InRegions _ (Fragment.fragBase m' + _)
    rw [hfb]
    exact ⟨(a.byte (hfr i hi)).1.2, (hF.byte (inRange_add _ hi)).2⟩
  · refine ⟨fun q hp => ?_, hsh.2.1, hsh.2.2.1, fun q hq => ?_, fun hT q hq => ?_, fun hT => ?_⟩
    · exact hsh.1 q ((a.poolMem hs hP hF).mp hp)
    · have hq0 := shared_back hD hq
      obtain ⟨h1, -, h2, h3⟩ := hsh.2.2.2.1 q hq0
      have hH := (shared_safe hP hF hq0).1
      refine ⟨fun hq => h1 (hsr q hq), (a.byte hH).1.2, h2, fun ⟨r, hr, hin⟩ => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact h3 ⟨r, List.mem_append_left _ hr, hin⟩
      · obtain ⟨r, hr, hin⟩ := back q hH ⟨r, hr, hin⟩
        exact h3 ⟨r, List.mem_append_right _ hr, hin⟩
    · obtain ⟨h1, -, h2, h3, h4⟩ := hsh.2.2.2.2.1 hT q hq
      have hH := hthr hT q hq
      refine ⟨fun hq => h1 (hsr q hq), (a.byte hH).1.2, h2, h3, fun r hr hin => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · have hin' : InRange (Fragment.fragBase m') (2888 + 8) q := hin
        rw [hfb] at hin'
        exact absurd hin' (hsz q hT hq)
      rcases List.mem_append.mp hr with hr | hr
      · exact absurd ⟨r, hbs r hr, hin⟩ (a.byte hH).2
      · exact h4 r (List.mem_cons_of_mem _ hr) hin
    · have hst : StartReady σ T sc.tbs m'.dmem := hsh.2.2.2.2.2.of_agree
        (fun hT q hq _ => (a.byte (shared_safe hP hF (.inr (.inr ⟨hT, hq⟩))).1).1.1) fun hT q hq =>
          a.get hnw h8 hs (hthr hT q hq) (hsh.2.2.2.2.1 hT q hq).1 (hsz q hT hq)
      have hst' : StartReady σ' T sc.tbs m'.dmem := by
        unfold StartReady StartApart StartMem at hst ⊢
        rwa [a.threads.2]
      exact hst' hT
  · show GotApart (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    exact hF.gotApart
  · show StackOffLive σ' (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    refine hF.stackOffLive.of_dispatchRt hD (Nat.succ_pos _) hF.noWrap fun i hi => ?_
    refine ⟨?_, fun ⟨_, hr, _⟩ => by cases hr⟩
    rintro (h | h | ⟨j, hj, h⟩)
    · exact (hfr i hi).2 h
    · exact not_none_of_some (hfr i hi).1 h
    · exact (hF.byte (inRange_add _ hi)).2 (inScratch_regions hj (.inr h))

end

end

end ProverAsm.Commit.X64.Ood.Entry
