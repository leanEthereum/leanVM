module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop
public import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: `observe` of a job's value

After `mle_eval_par` (`cJm s`) the code observes the job's value at `1248` on the `ProverState`'s sponge (the
ghost 30, the eighth stack argument) and returns at `cJo s`. `cJo_obs` takes `observe`'s contract
(`ObserveSpec`, with `observeStack` bytes of stack) as the hypothesis `hobs`; `cJm_walk` bundles the walk's one
leaf.

At `cJo s` the transcript holds the value observed and not yet sent: `PJo s j` is `PJm s j`'s facts with the
`ProverState`'s sponge `obsJ`, the script's sponge with job `j`'s value (`jobVal`) observed.

What the call needs that the side's facts do not carry is the entry's (`ps_facts`, `rc_facts`): the `ProverState`
off the stack, apart from the result, the stack arguments, the GOT slots and the round constants, its bytes outer
memory (`ps_out`); the round constants in place (`PsPre`), off the stack and not outer memory, so kept at every cut
(`byte_kept`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript ProverAsm.Transcript.X64Tier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- **Job `j`'s value** on the claims `cs` after the first `j` jobs: its column's multilinear at `ζ`'s first `κ`,
the side having started from the claims but the last `j`. -/
def jobVal (a : BalanceArgs) (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) : E :=
  mleK (a.colsA.getD (jobOf a r s (cs.take (cs.length - j)) j).1 #[])
    (r.2.2.take (jobOf a r s (cs.take (cs.length - j)) j).2)

/-- **Job `j`'s value observed and not yet sent.** -/
abbrev obsJ (a : BalanceArgs) (s j : Nat) : TrMod :=
  fun r cs x => (observed x.1 (jobVal a s j r cs), x.2)

/-- Job `j`'s value is its column's multilinear, the side started from `cs0`. -/
theorem jobVal_eq {a : BalanceArgs} {s j : Nat} {r : List E × E × List E} {cs cs0 : List ColumnClaim}
    (h : cs = cs0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s cs0).take j)) (hj : j < (sideJobs a r s cs0).length) :
    jobVal a s j r cs = mleK (a.colsA.getD (jobOf a r s cs0 j).1 #[]) (r.2.2.take (jobOf a r s cs0 j).2) := by
  have hl : (jobClaims a.colsA r.2.2 ((sideJobs a r s cs0).take j)).length = j := by
    simp only [jobClaims, List.length_map, List.length_take]
    omega
  have ht : cs.take (cs.length - j) = cs0 := by
    subst h
    rw [List.length_append, hl, Nat.add_sub_cancel]
    exact List.take_left' rfl
  simp only [jobVal, ht]

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **After `observe`** (`cJo s`): `PJm s j`'s facts, job `j`'s value observed on the `ProverState`'s sponge and not
yet sent. -/
def PJo (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jobsW (obsJ a s j) (JmF m0 a s j)

end

/-! ## The `ProverState` and the round constants -/

/-- The `n` bytes from `a` within `[a', a' + n')`, `n ≤ n'`, are apart from what `a'` is apart from. -/
theorem apart_mono {a b : BitVec 64} {n n' m : Nat} (h : Apart a n' b m) (hn : n ≤ n') : Apart a n b m := by
  unfold Apart at *
  omega

theorem apart_mono_r {a b : BitVec 64} {n m m' : Nat} (h : Apart a n b m') (hm : m ≤ m') : Apart a n b m := by
  unfold Apart at *
  omega

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := h.symm

/-- **A `ProverState` across a step that writes its sponge's bytes**: the new sponge's, the rest kept. -/
theorem ProverStateAt.keepFs {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64}
    {sp sp' : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hfs : FsAt d' a sp')
    (hl : ∀ b ∈ h.blocks, b ∈ σ.live → b ∈ σ'.live) (hk : Kept d d') (hs : SameOutside d d' R)
    (hps : ∀ i, stateSize ≤ i → i < psSize → ¬R (a + BitVec.ofNat 64 i))
    (hblk : ∀ b ∈ h.blocks, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) :
    ProverStateAt σ' d' a sp' proof openings h := by
  obtain ⟨-, hpr, hoh, hol, hsl, hslots, hdis⟩ := hP
  have hlive : ∀ {bs}, (∀ b ∈ bs, b ∈ h.blocks) → BlocksLive σ d bs → BlocksLive σ' d' bs := fun hs hb =>
    BlocksLive.keep (fun b hb' => ⟨hl _ (hs b hb') (hb b hb').1, (hb b hb').2⟩) hk
  have hcap : ∀ {hv : VecHdr} {n i : Nat}, i < n → n ≤ hv.cap.toNat → hv.cap ≠ 0 := fun hi hn h0 => by
    rw [h0] at hn
    exact absurd (Nat.lt_of_lt_of_le hi hn) (Nat.not_lt_zero _)
  have hvec : ∀ x hv bytes, BytesVecAt σ d x hv bytes → (∀ i < vecSize, ¬R (x + BitVec.ofNat 64 i)) →
      hv.block 1 ⊆ h.blocks → BytesVecAt σ' d' x hv bytes := by
    intro x hv bytes ⟨hh, hlv, hby⟩ hx hsub
    refine ⟨VecHdrAt.keep hh hs hx, hlive (fun b hb => hsub hb) hlv, BytesAt.keep hby hs fun i hi => ?_⟩
    have hne := hcap hi hh.2.2.2
    exact hblk (hv.ptr, 1 * hv.cap.toNat) (hsub (by simp [VecHdr.block]; exact hne)) i (by have := hh.2.2.2; omega)
  refine ⟨hfs, hvec _ _ _ hpr (fun i hi => by
      rw [off_off]; exact hps _ (by simp only [stateSize, vecSize, proofOff] at hi ⊢; omega) (by simp only [vecSize, proofOff, psSize] at hi ⊢; omega))
      (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)),
    VecHdrAt.keep hoh hs (fun i hi => by
      rw [off_off]
      exact hps _ (by simp only [stateSize, vecSize, openingsOff] at hi ⊢; omega)
        (by simp only [vecSize, openingsOff, psSize] at hi ⊢; omega)),
    hlive (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) hol, hsl,
    fun i hi hi' => hvec _ _ _ (hslots i hi hi') (fun j hj => ?_)
      (fun b hb => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hb⟩)), hdis⟩
  have hne := hcap hi hoh.2.2.2
  rw [off_off]
  exact hblk (h.openings.ptr, vecSize * h.openings.cap.toNat)
    (List.mem_append_left _ (List.mem_append_right _ (by simp [VecHdr.block]; exact hne)))
    _ (by have := hoh.2.2.2; simp only [vecSize] at hj ⊢; omega)

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Kraken.Labels] in
/-- The round constants' 192 bytes. -/
theorem rcBytes_len : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp only [NativeRustc.length_wordBytes]
  rfl

/-- The `ProverState`'s address, the eighth stack argument. -/
abbrev psOf (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 8)

/-- The entry's regions, the stack arguments and the result first. -/
theorem pre_regs' (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: (a.ps.regions (psOf m0) ++
      (balanceBlocks m0 a ++ (ProverAsm.Statement.tableRegions balanceRodata ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])))) := by
  simpa [preRs, balanceArgs, List.append_assoc] using pre_regsRc h

/-- **The `ProverState`'s facts at the entry**: off the stack, none of the runtime's, apart from the GOT slots, the
stack arguments, the result and the round constants. -/
theorem ps_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    OffStack m0 S (psOf m0) psSize ∧ (∀ i < psSize, ¬σ0.own (off (psOf m0) i)) ∧ GotApart (psOf m0) psSize ∧
      Apart (off (rspOf m0) 8) 64 (psOf m0) psSize ∧ Apart (reg m0 .rdi) 120 (psOf m0) psSize ∧
      Apart (psOf m0) psSize ProverAsm.Statement.TranscriptTier.rcAddr rcSize := by
  have hr := pre_regs' h
  have hin : (psOf m0, psSize) ∈ a.ps.regions (psOf m0) ++
      (balanceBlocks m0 a ++ (ProverAsm.Statement.tableRegions balanceRodata ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])) :=
    List.mem_append_left _ List.mem_cons_self
  obtain ⟨h1, h2, h3⟩ := hr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
  exact ⟨h1, h2, h3, (List.pairwise_cons.mp hr.2).1 _ (List.mem_cons_of_mem _ hin),
    (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).1 _ hin,
    (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).2).2.2 _ List.mem_cons_self _
      (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩

/-- **The round constants' facts at the entry**: in place, off the stack, none of the runtime's, apart from the
stack arguments and the result, not outer memory. -/
theorem rc_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    RcAt m0.dmem ∧ OffStack m0 S ProverAsm.Statement.TranscriptTier.rcAddr rcSize ∧ (∀ i < rcSize, ¬σ0.own (off ProverAsm.Statement.TranscriptTier.rcAddr i)) ∧
      Apart (off (rspOf m0) 8) 64 ProverAsm.Statement.TranscriptTier.rcAddr rcSize ∧ Apart (reg m0 .rdi) 120 ProverAsm.Statement.TranscriptTier.rcAddr rcSize ∧
      ∀ i < rcSize, ¬Out σ0 S pool wp T sc a m0 (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := by
  have hr := pre_regs' h
  have hin : (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) ∈ a.ps.regions (psOf m0) ++
      (balanceBlocks m0 a ++ (ProverAsm.Statement.tableRegions balanceRodata ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨h1, h2, -⟩ := hr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hps, -, -, -, hscp, -, -, hsafe, -⟩ := id h
  have hrc : RcAt m0.dmem := hps.2.2
  have hlen := rcBytes_len
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h).1.1
  have hnw := h1.1
  have hstk := h1.2
  unfold NoWrap at hnw
  unfold Apart at hstk
  rw [toNat_sub_ofNat hS0] at hstk
  have hP : ∀ x ∈ a.ps.regions (psOf m0), Apart x.1 x.2 ProverAsm.Statement.TranscriptTier.rcAddr rcSize := fun x hx =>
    (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).2).2.2 x hx _
      (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  have hPnw : ∀ x ∈ a.ps.regions (psOf m0), NoWrap x.1 x.2 := fun x hx =>
    (hr.1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))).1.1
  refine ⟨hrc, h1, h2, (List.pairwise_cons.mp hr.2).1 _ (List.mem_cons_of_mem _ hin),
    (List.pairwise_cons.mp (List.pairwise_cons.mp hr.2).2).1 _ hin, fun i hi => ?_⟩
  have hown : ¬σ0.own (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) ∧ ¬PoolMem pool wp T m0.dmem (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
    hsafe (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)
      (List.mem_append_right _ (by simp [ProverAsm.Statement.Bus.X64.busShared])) i hi
  have hmap : (m0.dmem.get? (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i)).isSome := by
    rw [hrc i (by rw [hlen]; exact hi)]; rfl
  refine not_out_of hown.1 (fun hsc => hscp _ hsc ⟨_, List.mem_append_right _ List.mem_cons_self, inRange_off hi⟩)
    hown.2 (fun ⟨x, hx, hq⟩ => ProverAsm.Runtime.Fragment.not_apart (hPnw x hx) hnw hq (inRange_off hi) (hP x hx))
    (fun hs => ?_) hmap
  dsimp only at hnw hstk hi
  unfold scratchRet at hs
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; have := (pre_rt h).1.2.1; omega), toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by omega)] at hs
  omega

/-- **The `ProverState`'s bytes are outer memory**: the transcript's, none of the start's regions. -/
theorem ps_out (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {i : Nat} (hi : i < psSize) :
    Out σ0 S pool wp T sc a m0 (psOf m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, -, hgot, hargs, hres, -⟩ := ps_facts h
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h).1.1
  have h72 := (pre_frame h).2.2.2.1
  have hfz : fsz = 2464 := rfl
  have hnw := hoff.1
  have hstk := hoff.2
  unfold NoWrap at hnw
  unfold Apart at hstk hargs hres
  rw [toNat_sub_ofNat hS0] at hstk
  have hargs8 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  rw [hargs8] at hargs
  have hp : (psOf m0 + BitVec.ofNat 64 i).toNat = (psOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine .inr (.inr ⟨.inr ⟨_, List.mem_cons_self, inRange_off hi⟩, fun ⟨x, hx, hq⟩ => ?_⟩)
  simp only [startRegions, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨l, hl, rfl⟩ <;> dsimp only at hq
  · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), hp] at hq
    omega
  · have hnwR := ((pre_frame h).2.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    unfold NoWrap at hnwR
    rw [inRange_iff hnwR, hp] at hq
    dsimp only at hnwR hq
    omega
  · have hgl := (pre_got h).1.1 l hl
    obtain ⟨-, hnwg, -, -⟩ := hgl
    unfold NoWrap at hnwg
    rw [inRange_iff hnwg] at hq
    obtain ⟨t, ht, he⟩ := addr_of_range hq.1 hq.2
    refine hgot l (List.Sublist.subset (by decide) hl) t ht ?_
    rw [← he]
    exact inRange_off hi

end

/-! ## The side's facts across `observe` -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across a step that writes the entry's stack and the `ProverState`'s sponge**: the facts give
the script's run `r`, `cs`, its transcript `x`, the blocks `L` and the sponge `(O r cs x).1` at ghost 30 with no
grind's challenge waiting; across such a step to a memory with the sponge `(O' r cs x).1` at ghost 30, the bytes
the same, the facts hold with `O'`. -/
theorem PSideG.observe (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat}
    {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSideG rt S σ0 m0 a s R C W O Q g d) :
    ∃ r cs x L, FsAt d.dmem (g 30) (O r cs x).1 ∧ (O r cs x).1.ground = none ∧ Q r cs L g d ∧
      (∀ x ∈ W g ++ C g ++ L, NoWrap x.1 x.2) ∧ ∀ (O' : TrMod)
        (Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
          Prop) (d' : MachineData),
        d'.df = false → InputsKept a m0 d'.dmem → (∀ σ, RtAt rt σ0 m0 σ d → RtAt rt σ0 m0 σ d') →
        Kept d.dmem d'.dmem →
        (∀ p, d'.dmem.get? p ≠ d.dmem.get? p → scratchRet m0 S p ∨ InRange (g 30) stateSize p) →
        (O' r cs x).2 = (O r cs x).2 → FsAt d'.dmem (g 30) (O' r cs x).1 → (O' r cs x).1.ground = none →
        ((∀ q, InBlk (W g ++ C g ++ L) q → d'.dmem.get? q = d.dmem.get? q) → Q' r cs L g d') →
        PSideG rt S σ0 m0 a s R C W O' Q' g d' := by
  obtain ⟨-, -, hag, σ, hrt0, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', hrun,
    ⟨pv, hps, hgr, hpb, hpr⟩, hWf, L, hB, hC, hF, hO, hq⟩ := hP
  refine ⟨(w, beta, zeta), cs, (sp', bytes'), L, hps.1, hgr, hq, hB.nw,
    fun O' Q' d' hdf hin hrt hk hchg hby hfs hgr' hQ' => ?_⟩
  have h30 : g 30 = psOf m0 := args_ofNat h hag (k := 7) (by decide)
  obtain ⟨-, hown, -, -, -, -⟩ := ps_facts h
  have hfsm : Mapped m0.dmem (psOf m0) stateSize := FsAt.mapped (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1)
  -- a byte handed out since the entry is kept: neither the stack's nor the sponge's
  have hsrc : ∀ q, (σ0.own q ∨ Unm m0 q) → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    Classical.byContradiction fun hne => (hchg q hne).elim
      (fun hs => not_src (stack_entry h hs).1 (stack_entry h hs).2 hq) fun hr => by
        rw [h30] at hr
        have hnw : NoWrap (psOf m0) stateSize := by
          have := (ps_facts h).1.1
          unfold NoWrap at this ⊢
          simp only [stateSize, psSize] at this ⊢
          omega
        rw [inRange_iff hnw] at hr
        obtain ⟨t, ht, rfl⟩ := addr_of_range hr.1 hr.2
        exact not_src (hfsm t ht) (hown t (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize] at *; omega))) hq
  have hB' : Blocks σ0 m0 σ d (W g ++ (C g ++ L)) := by rw [← List.append_assoc]; exact hB
  have hall : ∀ q, InBlk (W g ++ C g ++ L) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hsrc q (blk_byte hB hq).1
  have hBCL : Blocks σ0 m0 σ d (C g ++ L) := hB'.right
  have hCLk : ∀ q, InBlk (C g ++ L) q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hall q (by
    obtain ⟨x, hx, h1, h2⟩ := hq
    exact ⟨x, by rw [List.append_assoc]; exact List.mem_append_right _ hx, h1, h2⟩)
  have hLk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hCLk q hq.right
  have hnw := hBCL.right.nw
  have hS' : DecStatic a σ0 m0 w beta zeta σ g d' := hS.frame (fun _ _ _ _ h _ => h) hk
    (fun _ _ _ _ _ hnb i hi => (hnb.2.2 i hi).2) fun x hx i hi => by
      rcases hS.held x hx with h0 | ⟨k, hn, -, -, -, hnew⟩
      · omega
      · exact hsrc _ (hnew i (by omega)).1
  have hsame : SameOutside d.dmem d'.dmem fun p => scratchRet m0 S p ∨ InRange (g 30) stateSize p := fun p hp =>
    Classical.byContradiction fun hne => hp (hchg p hne)
  -- the `ProverState`'s blocks and the bytes past its sponge: neither the stack's nor the sponge's
  have hdis := hps.2.2.2.2.2.2
  have hnwP : NoWrap (g 30) psSize := hdis.1 _ List.mem_cons_self
  have hpsR : ∀ i, stateSize ≤ i → i < psSize → ¬(scratchRet m0 S (g 30 + BitVec.ofNat 64 i) ∨
      InRange (g 30) stateSize (g 30 + BitVec.ofNat 64 i)) := fun i h1 h2 hc => by
    rcases hc with hc | hc
    · exact (hpr _ ⟨_, List.mem_cons_self, inRange_off h2⟩).2.1 hc
    · unfold InRange at hc
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        simp only [psSize] at h2; omega)] at hc
      omega
  have hblkR : ∀ b ∈ ({ a.ps.heap with proof := pv } : PsHeap).blocks, ∀ i < b.2,
      ¬(scratchRet m0 S (b.1 + BitVec.ofNat 64 i) ∨ InRange (g 30) stateSize (b.1 + BitVec.ofNat 64 i)) :=
    fun b hb i hi hc => by
      rcases hc with hc | hc
      · exact (hpr _ ⟨b, List.mem_cons_of_mem _ hb, inRange_off hi⟩).2.1 hc
      · have hap := (List.pairwise_cons.mp hdis.2).1 b hb
        have hnwb := hdis.1 b (List.mem_cons_of_mem _ hb)
        unfold NoWrap at hnwb hnwP
        unfold Apart at hap
        rw [inRange_iff (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize] at *; omega)),
          toNat_add_ofNat _ _ (by omega)] at hc
        (simp (config := { failIfUnchanged := false }) only [stateSize, psSize] at *; omega)
  refine ⟨hdf, hin, hag, σ, hrt σ hrt0, hk0.trans hk, w, beta, zeta, sp, bytes, hM, hS', fun j hj => ?_, fs, cs,
    sp', bytes', hrun, ⟨pv, by rw [hby]; exact ProverStateAt.keepFs hps hfs (fun _ _ h => h) hk hsame hpsR hblkR,
      hgr', hpb, fun p hp => ?_⟩, hWf, L,
    hB.step (fun _ h => h) hk fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2,
    (ClaimsIn.keep hBCL.nw hCLk hC), fun l hl => (hF l hl).keep hnw hLk,
    fun l h1 h2 => SideOk.keep hnw hLk (hO l h1 h2), hQ' hall⟩
  · obtain ⟨n, hn, hlv, hnb⟩ := hL j hj
    exact ⟨n, hn, hlv, hnb.kept hk⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    exact ⟨h1, h2, hk _ h3, h4⟩

end

/-! ## The call -/

/-- `JmF` in a memory that agrees on the jobs' and claims' blocks and `L`. -/
theorem JmF.frame [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jobsW g ++ claimsW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jobsW g ++ claimsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (h : JmF m0 a s j r cs L g d) : JmF m0 a s j r cs L g d' := by
  obtain ⟨cs0, ⟨⟨hcs, hj, hF, hJ, h143, hmu⟩, h142, h141, hc, hk, h148⟩, hv⟩ := h
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hnw x (List.mem_append_right _ hx)
  exact ⟨cs0, ⟨⟨hcs, hj, hF.keep hnwL fun q hq => hag q hq.right, JobsAt.keep hnw hag
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hJ, h143, hmu⟩, h142, h141, hc, hk, h148⟩, hv⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
theorem cJm_rs0 (s : Nat) : (cJm s).rs[0]? = some (17, fsz + 72) := rfl

omit [Host] in
/-- `cJm s`'s dirty ranges: the frame and the result. -/
theorem cJm_dirty (s : Nat) : ∀ q ∈ (cJm s).dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
    (q.1 ∈ (cJm s).born ∧ ∃ j n, (cJm s).rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := by
  intro q hq
  simp only [cJm, jCut, cD, dirtyF, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨rfl, by decide⟩
  · exact .inr (.inl ⟨rfl, le_refl _⟩)

/-- **The round constants at a call from `cJm s`**, the leaf writing the frame below the pushes. -/
theorem rc_at (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g st) {Sy : SState}
    (hm : Match ((cJm s).envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, fsz)] = true) :
    RcAt st1.data.dmem := by
  obtain ⟨hrc, hoff, hown, hargs, hres, hout⟩ := rc_facts h
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h).1.1
  have hnw := hoff.1
  have hstk := hoff.2
  unfold NoWrap at hnw
  unfold Apart at hstk
  rw [toNat_sub_ofNat hS0] at hstk
  intro i hi
  have hi' : i < rcSize := by rw [rcBytes_len] at hi; exact hi
  have hret : ¬scratchRet m0 S (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := fun hs => by
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; have := (pre_rt h).1.2.1; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hmap : (m0.dmem.get? (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i)).isSome := by rw [hrc i hi]; rfl
  rw [leaf_kept h hS hA rfl hm hw hret, byte_kept h hS hA (rest := []) rfl rfl (cJm_dirty s) (fun ⟨x, hx, hq⟩ => ?_)
    (hown i hi') hret (hout i hi') hmap]
  · exact hrc i hi
  · have h72 := (pre_frame h).2.2.2.1
    have hnwR := ((pre_frame h).2.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
    unfold Apart at hargs hres
    unfold NoWrap at hnwR
    have hp : (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i).toNat = ProverAsm.Statement.TranscriptTier.rcAddr.toNat + i := toNat_add_ofNat _ _ (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hargs8 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      rw [hargs8] at hargs
      rw [inRange_iff (by dsimp only; rw [hargs8]; omega), hp] at hq
      dsimp only at hq
      rw [hargs8] at hq
      omega
    · rw [inRange_iff hnwR, hp] at hq
      (simp (config := { failIfUnchanged := false }) only [rcSize] at *; omega)

/-- **`observe` of job `j`'s value** (5276): from `cJm s`, the value at `1248`, after the call at `cJo s` with the
value observed on the `ProverState`'s sponge; `PJm s j` to `PJo s j`. -/
theorem cJo_obs (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSo : observeStack + fsz ≤ S)
    (hobs : ObserveSpec) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g st)
    {lf : Leaf} (hok : leafOk (cJm s) (.callTo (cbO s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJm s).envAt k g st.data) k st1) (hstop : lf.stop = .call observeSym 5277) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJo s) (PJo rt S σ0 m0 a s j) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hos : observeStack = 48 + duplexStack := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbO s) rfl hok
  have hσ := leafOk_call_sigma (c := cbO s) rfl hok
  have hm := hl.1
  have h0 : (cJm s).rs[0]? = some (17, fsz + 72) := rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S [(0, 0, fsz)] = true := by unfold writesWithin; rw [hws]; decide
  have hchg1 : ∀ p, st1.data.dmem.get? p ≠ st.data.dmem.get? p → scratchRet m0 S p := fun p hne =>
    (frame_lim h hS hA h0 (Classical.byContradiction fun hn => hne (hm.sameOutside_within hA.wf hw p hn))).1
  -- the side's facts after the leaf, which writes only the return address
  have hP1 : PJm rt S σ0 m0 a s j g st1.data :=
    PSideG.keep h (by omega) hA.p (by rw [hm.df]; exact hA.p.1)
      (fun p hp => (leaf_kept h hS hA h0 hm hw (input_facts h hp).2.1).trans (hA.p.2.1 p hp))
      (fun σ hrt => rtAt_leaf h hS hA h0 hm hw hrt) hk1 hchg1 (fun _ _ => rfl) rfl rfl
      fun _ _ _ _ _ hB hLk hq => JmF.frame hB.nw hLk hq
  have hag : ArgsG g m0 := hP1.2.2.1
  have h30 : g 30 = psOf m0 := args_ofNat h hag (k := 7) (by decide)
  obtain ⟨hdf1, hin1, -, σ1, hrt1, hk01, -⟩ := id hP1
  -- the arguments
  have hrdi : reg st1.data .rdi = g 30 :=
    (hm.regs .rdi (.var 30) (leafOk_call_arg hok (c := cbO s) (by simp [cbO]))).trans rfl
  have hrsi : reg st1.data .rsi = fb + BitVec.ofNat 64 1256 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 1256) (leafOk_call_arg hok (c := cbO s) (by simp [cbO]))]
    show ((cJm s).envAt k g st.data).base 0 + BitVec.ofInt 64 1256 = _
    rw [Env.base_eq hb0]
    rfl
  -- the value's three words at `1256`
  have hnone : ∀ o, 8 ≤ o → ∀ t < 8, findWrite 0 (o + t) lf.S.mem = none := fun o ho t ht => by
    rw [hws]
    simp only [findWrite]
    split
    · rename_i hc
      omega
    · rfl
  have hw0 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1256) (g 144).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1256) (v := .var 144)
    (List.mem_append_right _ (by simp [valW, slotW])) hb0 (by omega) (hnone 1256 (by omega))
  have hw1 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1264) (g 145).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1264) (v := .var 145)
    (List.mem_append_right _ (by simp [valW, slotW])) hb0 (by omega) (hnone 1264 (by omega))
  have hw2 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1272) (g 146).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1272) (v := .var 146)
    (List.mem_append_right _ (by simp [valW, slotW])) hb0 (by omega) (hnone 1272 (by omega))
  have hval : BytesAt st1.data.dmem (fb + BitVec.ofNat 64 1256) (wordsBytes [g 144, g 145, g 146]) := by
    have e : ∀ o, fb + BitVec.ofNat 64 1256 + BitVec.ofNat 64 o = fb + BitVec.ofNat 64 (1256 + o) := fun o =>
      off_off _ _ _
    refine BytesAt.append hw0.2 (BytesAt.append ?_ (BytesAt.append ?_ fun i hi => absurd hi (by simp)))
    · simpa [e, LeanVM.Protocol.KeccakHash.wordBytes] using hw1.2
    · simpa [e, LeanVM.Protocol.KeccakHash.wordBytes, off_off] using hw2.2
  -- the facts the call reads, and the continuation
  obtain ⟨r, cs, x, L, hfs, hgr, hq, hLnw, hcont⟩ := PSideG.observe h hP1
  obtain ⟨cs0, hjc, hv⟩ := hq
  have hjv : jobVal a s j r cs = mleK (a.colsA.getD (jobOf a r s cs0 j).1 #[]) (r.2.2.take (jobOf a r s cs0 j).2) :=
    jobVal_eq hjc.1.1 hjc.1.2.1
  have hcallee := callee_rtPre h hSo hrsp1 hk01 hrt1
  obtain ⟨hpoff, hpown, hpgot, -, -, hprc⟩ := ps_facts h
  obtain ⟨-, hrcoff, -, -, -, -⟩ := rc_facts h
  have hpnw := hpoff.1
  unfold NoWrap at hpnw
  have hpre : ObservePre x.1 (jobVal a s j r cs) st1.data := by
    refine ⟨hdf1, hcallee.1, rc_at h hS hA hm hw, by rw [hrdi]; exact hfs, hgr, ?_, ?_⟩
    · rw [hrsi, hjv, ← hv]
      exact hval
    · rw [hrdi, hrsi, h30]
      have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := observeStack) (by rw [hrsp1, hlf]; omega)
      have hstk : ∀ {b : BitVec 64} {n : Nat}, OffStack m0 S b n →
          Apart (stackRegion st1.data observeStack).1 (stackRegion st1.data observeStack).2 b n := fun ho =>
        apart_symm (offStack_callee h hSo hrsp1 ho).2
      refine ⟨fun x hx => ?_, .cons (fun x hx => ?_) (.cons (fun x hx => ?_) (.cons (fun x hx => ?_) (.cons (fun _ h => nomatch h) .nil)))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · unfold stackRegion NoWrap; dsimp only; rw [hst, hrsp1, hlf]; omega
        · exact hrcoff.1
        · unfold NoWrap; (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega)
        · unfold NoWrap; dsimp only; rw [toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
          simp only [scalarSize]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hstk hrcoff
        · exact apart_mono_r (hstk hpoff) (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))
        · unfold stackRegion Apart; dsimp only
          rw [hst, hrsp1, hlf, toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact apart_symm (apart_mono hprc (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega)))
        · exact apart_mono (offStack_slot h hS hrcoff (o := 1256) (w := 24) (by omega)) le_rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        exact apart_mono (offStack_slot h hS hpoff (o := 1256) (w := 24) (by omega))
          (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))
  have he : callEntry ((cJm s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! observeSym) := by
    rw [hstop]; rfl
  -- the gift: the sponge's bytes, outer memory, and the callee's stack
  have hRc : ∀ q, (InRange (reg st1.data .rdi) stateSize q ∨ scratch st1.data observeStack q) →
      Out σ0 S pool wp T sc a m0 q := fun q hq => by
    rcases hq with hq | hq
    · rw [hrdi, h30, inRange_iff (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))] at hq
      obtain ⟨t, ht, rfl⟩ := addr_of_range hq.1 hq.2
      exact ps_out h hS (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))
    · exact callee_out h hSo hrsp1 hq
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (fun m hm' => (hobs x.1 (jobVal a s j r cs) m hm').mono fun _ h => .inl h) hpre
    (Rc := fun q => InRange (reg st1.data .rdi) stateSize q ∨ scratch st1.data observeStack q)
    (H' := Hp σ0 m0) (P' := PJo rt S σ0 m0 a s j) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨hfs2, hso2, hsv2, hdf2⟩ := hq2
  set g' := (cbO s).ghosts (cJm s) lf.S ((cJm s).envAt k g st.data) st2.data with hg'
  have gv : g' = g := by
    funext i
    show gC (sigmaOf (cJm s) (cbO s).B lf.S (exOf (cbO s).res (cbO s).resM)) (cbO s).res (cbO s).resM _ _ i = _
    rw [hσ]
    rfl
  have hchg2 : ∀ p, st2.data.dmem.get? p ≠ st1.data.dmem.get? p → scratchRet m0 S p ∨ InRange (g 30) stateSize p :=
    fun p hne => by
      by_contra hc
      refine hne (hso2 p fun hp => hc ?_)
      rcases hp with hp | hp
      · exact .inr (by rw [← hrdi]; exact hp)
      · exact .inl (scratch_below h hSo hrsp1 hp).1
  rw [gv]
  refine ⟨⟨fun p hp => hso2 p fun hr => hp (.inr (.inl hr)), fun q hq => .inl (hRc q hq), fun r b n hr i hi hc =>
      hA.outer r b n hr (by simp [cJm, jCut]) i hi (hRc _ hc), hsv2.2, hsv2.1⟩,
    fun q hq => by simp [cbO] at hq,
    fresh2_none (by show (cJo s).rs.length ≤ 7; rw [show (cJo s).rs = c0.rs ++ [] from rfl, c0_rs]; decide),
    fun q hq => by simp [cbO, cJo, jCut] at hq, fun q hq => ?_, ?_⟩
  · exact alignD_ok h hS (region0 (c := cJo s) rfl (base17 hA)) q hq
  -- the side's facts
  refine hcont (obsJ a s j) (JmF m0 a s j) st2.data hdf2 (fun p hp => ?_) (fun σ hrt => ?_) hsv2.2 hchg2 rfl
    (by rw [← hrdi]; exact hfs2) ((AddRoot.observed_ground _ _).trans hgr) fun hag2 =>
      JmF.frame hLnw hag2 ⟨cs0, hjc, hv⟩
  · -- the inputs: off the stack, none of the `ProverState`'s
    refine (Classical.byContradiction fun hne => ?_ : st2.data.dmem.get? p = st1.data.dmem.get? p).trans (hin1 p hp)
    obtain ⟨hreg, -, -, -, hret, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
    rcases hchg2 p hne with hc | hc
    · exact hret hc
    · rw [h30, inRange_iff (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))] at hc
      exact hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by rw [inRange_iff hpoff.1]; (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega)⟩
  · -- the runtime: its bytes and its GOT slots none of the sponge's or the callee's stack
    refine hrt.frame hso2 hsv2.2 (fun p hp ho => ?_) fun l hl i hi hp => ?_
    · rcases hp with hp | hp
      · rw [hrdi, h30, inRange_iff (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))] at hp
        obtain ⟨t, ht, rfl⟩ := addr_of_range hp.1 hp.2
        have hm0 : (m0.dmem.get? (psOf m0 + BitVec.ofNat 64 t)).isSome :=
          FsAt.mapped (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1) t (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))
        exact entry_not_own hrt hm0 (hpown t (by (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega))) ho
      · have hs := (scratch_below h hSo hrsp1 hp).1
        exact entry_not_own hrt (stack_entry h hs).1 (stack_entry h hs).2 ho
    · rcases hp with hp | hp
      · rw [hrdi, h30] at hp
        refine hpgot l hl i hi ?_
        unfold InRange at hp ⊢
        (simp (config := { failIfUnchanged := false }) only [stateSize, psSize, rcSize] at *; omega)
      · exact (pre_rt h).2.2.2.2.2 l hl i hi (scratch_below h hSo hrsp1 hp).1

/-- **`cJm s`'s walk**: the call of `observe` (`cbO s`), to `cJo s` (`PJo s j`). -/
theorem cJm_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hSo : observeStack + fsz ≤ S) (hobs : ObserveSpec) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJm s) (PJm rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJo s) (PJo rt S σ0 m0 a s j) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cJm s).i (cJm s).S = some
      [⟨[], S0, .call observeSym 5277⟩] → cJmChk s S0 = true → Eventually (step1 Host.exe) (fun st =>
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJo s) (PJo rt S σ0 m0 a s j) g st) st :=
    fun hw hc => At2.walk hp hA hw ⟨rfl, trivial⟩ ⟨fun _ hl => cJo_obs h hSo hobs hs hA hc hl rfl, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJm0 w_cJm0_ok
  · exact go w_cJm1 w_cJm1_ok
  · exact go w_cJm2 w_cJm2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
