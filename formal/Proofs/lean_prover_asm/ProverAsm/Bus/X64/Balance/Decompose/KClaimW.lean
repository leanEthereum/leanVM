module

public import ProverAsm.Bus.X64.Balance.Decompose.KClaimSlot
import ProverAsm.Bus.X64.Balance.Forms.Keep
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA

/-!
# `prove_balance`'s jobs loop: the claim written

At the claim's slot (`cJw s`) the code writes job `j`'s claim, its point's copy, column and value, into the slot at
the claims' end and the claims' new length into the frame (`PSideG.claim`). After it the first `j + 1` jobs are run
(`jobsRun_succ`): the claim appended, job `j`'s value observed and sent; the point's copy's block joins the blocks
`L` the side keeps, the claims' block stays the claims'; the written blocks are the jobs' again (`JdF`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Statement.Transcript

@[expose] public section

/-! ## More blocks -/

section
variable {d : DataMem} {L L' : List (BitVec 64 × Nat)} (hL : ∀ x ∈ L, x ∈ L')
include hL

theorem FormIn.mono {a : BitVec 64} {f : BusForm} (h : FormIn d L a f) : FormIn d L' a f :=
  ⟨h.1.imp fun _ hp => ⟨hp.1, hp.2.mono hL⟩, h.2.1.imp fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.mono hL⟩, h.2.2⟩

theorem FormsIn.mono {b : BitVec 64} {fs : Array BusForm} (h : FormsIn d L b fs) : FormsIn d L' b fs :=
  ⟨hL _ h.1, h.2.1, fun t ht => (h.2.2 t ht).mono hL⟩

theorem SideOk.mono {b : BitVec 64} (h : SideOk d L b) : SideOk d L' b :=
  ⟨hL _ h.1, h.2.1, fun t ht => let ⟨p, hc, hf⟩ := h.2.2 t ht; ⟨p, ⟨hL _ hc.1, hc.2⟩, hf⟩⟩

theorem ClaimIn.mono {a : BitVec 64} {c : ColumnClaim} (h : ClaimIn d L a c) : ClaimIn d L' a c :=
  ⟨h.1.imp fun _ hp => ⟨hp.1, hp.2.mono hL⟩, h.2⟩

end

/-- The claims' block's `56 · n` bytes, `n` its length, the claims, apart from the slot after them. -/
theorem claim_slot_range {b : BitVec 64} {n cap : Nat} (hnw : NoWrap b (56 * cap)) (hn : n < cap) {p : BitVec 64}
    (hp : InRange (off b (56 * n)) 56 p) : (b.toNat + 56 * n ≤ p.toNat ∧ p.toNat < b.toNat + 56 * (n + 1)) := by
  unfold NoWrap at hnw
  have ho : (off b (56 * n)).toNat = b.toNat + 56 * n := toNat_off (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at hp
  omega

section
variable [Kraken.Labels] (a : BalanceArgs)

/-- **After job `j`'s claim**: the claims those of the sides loop's first `s` passes (`sidesVal`) and the first
`j + 1` jobs', `j` a job; side `s`'s forms in a block of `L`, its jobs at ghosts 82 to 84. -/
def JdF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  cs = (sidesVal a r s).2 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s (sidesVal a r s).2).take (j + 1)) ∧
    j < (sideJobs a r s (sidesVal a r s).2).length ∧
    FormsIn d.dmem L (g (78 + s)) (blocksRun a r s (sidesVal a r s).2 (sideBlks a s).length).1 ∧
    JobsAt d.dmem g (sideJobs a r s (sidesVal a r s).2) ∧ r.2.2.length = (sideLay a s).mu

end

/-- `JdF` in a memory that agrees on the jobs' block and `L`, on ghosts that agree at the jobs' and `78 + s`. -/
theorem JdF.frame [Kraken.Labels] {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jobsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (hg : ∀ i, i ∈ [82, 83, 84, 78 + s] → g' i = g i)
    (h : JdF a s j r cs L g d) : JdF a s j r cs L g' d' := by
  obtain ⟨hcs, hj, hF, hJ, hmu⟩ := h
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hnw x (List.mem_append_right _ hx)
  have hJ' := JobsAt.keep hnw hag (fun x hx => List.mem_append_left _ hx) hJ
  refine ⟨hcs, hj, ?_, ?_, hmu⟩
  · rw [hg (78 + s) (by simp)]
    exact hF.keep hnwL fun q hq => hag q hq.right
  · unfold JobsAt at hJ' ⊢
    rw [hg 82 (by simp), hg 83 (by simp), hg 84 (by simp)]
    exact hJ'

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Job `j`'s claim written**: from `PJw s j` at `g`, `d`, a step that writes only the entry's stack and the 56 bytes
of the claim's slot (ghost 149), the claim there (its point's copy's `Vec`: `κ`, the copy, `κ`; the column; the
value's words), the claims' length (ghost 36) one more on the ghosts `g'` (which agree with `g` below 141 but there):
the first `j + 1` jobs run, `JdF`. -/
theorem PSideG.claim (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s j : Nat} (hs : s < 3)
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hP : PJw rt S σ0 m0 a s j g d) (hdf : d'.df = false)
    (hk : Kept d.dmem d'.dmem)
    (hchg : ∀ p, d'.dmem.get? p ≠ d.dmem.get? p → scratchRet m0 S p ∨ InRange (g 149) 56 p)
    (hg : ∀ i < 141, i ≠ 36 → g' i = g i) (h36 : g' 36 = g 36 + 1#64)
    (hw0 : UsizeAt d'.dmem (g 149) (g 141).toNat) (hw8 : UsizeAt d'.dmem (off (g 149) 8) (g 147).toNat)
    (hw16 : UsizeAt d'.dmem (off (g 149) 16) (g 141).toNat) (hw24 : UsizeAt d'.dmem (off (g 149) 24) (g 142).toNat)
    (hw32 : BytesAt d'.dmem (off (g 149) 32) (wordsBytes [g 144, g 145, g 146])) :
    PSideG rt S σ0 m0 a s (fun r => jobsRun a r s (j + 1)) claimsW jobsW noObs (JdF a s j) g' d' := by
  obtain ⟨-, hin, hag, σ, hrt0, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun,
    ⟨pv, hps, hgr, hpb, hpr⟩, hWf, hB, hC, hF, hO, ⟨⟨⟨hJm, hpt⟩, hroom⟩, h149⟩⟩ := hP
  obtain ⟨cs0, ⟨⟨hcs, hj, hFs, hJ, h143, hmu, hsv⟩, h142, h141, hcol, hκ, h148⟩, hv⟩ := hJm
  subst hsv
  set Z : BitVec 64 → Prop := InRange (g 149) 56 with hZ
  -- the claims' block
  have hcap0 : g 34 ≠ 0 := fun he => by rw [he] at hroom; exact absurd hroom (by simp)
  have hcw : claimsW g = [(g 35, 56 * (g 34).toNat)] := by simp only [claimsW, hcap0, ↓reduceIte]
  have hxC : (g 35, 56 * (g 34).toNat) ∈ jpW g ++ claimsW g ++ L :=
    List.mem_append_left _ (List.mem_append_right _ (by rw [hcw]; exact List.mem_singleton_self _))
  obtain ⟨-, hnbC, -⟩ := hB.2 _ hxC
  have hnwC : NoWrap (g 35) (56 * (g 34).toNat) := hnbC.2.1
  have hnwC' : (g 35).toNat + 56 * (g 34).toNat ≤ 2 ^ 64 := hnwC
  have hlen : (g 36).toNat = cs.length := hC.1
  have hroom' : cs.length < (g 34).toNat := hlen ▸ hroom
  have hslot : g 149 = off (g 35) (56 * cs.length) := by rw [h149, hlen]
  have hZC : ∀ p, Z p → InBlk (claimsW g) p := fun p hp => by
    have hp' : InRange (off (g 35) (56 * cs.length)) 56 p := hslot ▸ hp
    have := claim_slot_range hnwC hroom' hp'
    rw [hcw]
    exact ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
  have hZB : ∀ p, Z p → InBlk (jpW g ++ claimsW g ++ L) p := fun p hp =>
    InBlk.mono (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)) (hZC p hp)
  -- a byte of the other blocks is none of the slot's
  have hB' : Blocks (widen a σ0) m0 σ d (claimsW g ++ (jpW g ++ L)) := hB.perm
    (List.perm_iff_count.mpr fun _ => by simp only [List.count_append]; omega)
  have hnZ : ∀ q, InBlk (jpW g ++ L) q → ¬Z q := fun q hq hz => hB'.not_left hq (hZC q hz)
  -- a byte off the stack and off the slot is kept
  have hkeep : ∀ q, ¬scratchRet m0 S q → ¬Z q → d'.dmem.get? q = d.dmem.get? q := fun q h1 h2 =>
    Classical.byContradiction fun hne => (hchg q hne).elim h1 h2
  have hsrc : ∀ q, ((widen a σ0).own q ∨ Unm m0 q) → ¬Z q → d'.dmem.get? q = d.dmem.get? q := fun q hq hz =>
    hkeep q (fun hs => stack_srcW h hs hq) hz
  have hZsrc : ∀ q, Z q → (widen a σ0).own q ∨ Unm m0 q := fun q hq => (blk_byte hB (hZB q hq)).1
  have hLk : ∀ q, InBlk (jpW g ++ L) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hsrc q (blk_byte hB'.right hq).1 (hnZ q hq)
  have hLk' : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hLk q hq.right
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hB.nw x (List.mem_append_right _ hx)
  have hnwJP : ∀ x ∈ jpW g ++ L, NoWrap x.1 x.2 := hB'.right.nw
  -- the ghosts
  have hgs : ∀ i, 37 ≤ i → i < 78 → g' i = g i := fun i h1 h2 => hg i (by omega) (by omega)
  have h34 : g' 34 = g 34 := hg 34 (by decide) (by decide)
  have h35 : g' 35 = g 35 := hg 35 (by decide) (by decide)
  have hcw' : claimsW g' = claimsW g := claimsW_ghosts h34 h35
  have hjw' : jobsW g' = jobsW g := jobsW_ghosts (hg 82 (by decide) (by decide)) (hg 84 (by decide) (by decide))
  have hperm : (jobsW g' ++ claimsW g' ++ (ptW g ++ L)).Perm (jpW g ++ claimsW g ++ L) := by
    rw [hjw', hcw', jpW]
    exact List.perm_iff_count.mpr fun _ => by simp only [List.count_append]; omega
  have hinB : ∀ q, InBlk (jobsW g' ++ claimsW g' ++ (ptW g ++ L)) q → InBlk (jpW g ++ claimsW g ++ L) q :=
    fun q hq => InBlk.mono (fun x hx => hperm.mem_iff.mp hx) hq
  -- the model's step
  have hj' : j < (sideJobs a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2).length := hj
  have hrun' := jobsRun_succ hrun hj'
  have hjv := jobVal_eq hcs hj
  -- the claim
  have hjo : jobOf a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2 j =
      (sideJobs a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2)[j] := by
    simp [jobOf, List.getElem?_eq_getElem hj]
  have hzl : (g 141).toNat ≤ zeta.length := by rw [h141]; exact hκ
  have hpl : (zeta.take (g 141).toNat).length = (g 141).toNat := by rw [List.length_take]; omega
  have hκ63 : (g 141).toNat < 2 ^ 63 := by
    have := hS.1.1
    unfold NoWrap at this
    omega
  have hpt' : PtF (w, beta, zeta) g d' := PtF.frame (fun x hx => hnwJP x (List.mem_append_left _
    (List.mem_append_right _ hx))) (fun q hq => hLk q (InBlk.mono (fun x hx => List.mem_append_left _
    (List.mem_append_right _ hx)) hq)) hpt
  set c : ColumnClaim := ⟨(jobOf a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2 j).1,
        zeta.take (jobOf a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2 j).2,
        mleK (a.colsA.getD (jobOf a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2 j).1 #[])
          (zeta.take (jobOf a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2 j).2)⟩ with hcdef
  have hnew : ClaimIn d'.dmem (ptW g ++ L) (off (g 35) (56 * cs.length)) c := by
    rw [← hslot, hcdef, ← h141, ← h142]
    refine ⟨⟨g 147, ⟨⟨(g 141).toNat, hw0, hw8, by rw [hpl]; exact hw16, by rw [hpl], hκ63, ?_, ?_⟩, ?_⟩, ?_⟩,
      hw24, ?_⟩
    · rcases hpt' with ⟨-, h8⟩ | ⟨-, h0, -⟩
      · rw [h8]; decide
      · exact h0
    · rcases hpt' with ⟨-, h8⟩ | ⟨-, -, h8, -⟩
      · rw [h8]; rfl
      · exact h8
    · rcases hpt' with ⟨h0, h8⟩ | ⟨-, -, -, hes⟩
      · rw [h0, h8]
        exact ⟨by unfold NoWrap; simp, fun i hi => by simp at hi⟩
      · exact hes
    · rcases hpt' with ⟨h0, -⟩ | ⟨h0, -⟩
      · exact .inl (by rw [hpl, h0]; rfl)
      · rw [hpl, ptW_pos h0]
        exact .inr ⟨_, List.mem_append_left _ (List.mem_singleton_self _), le_rfl, le_rfl⟩
    · have hv' := hv
      rw [← h141, ← h142] at hv'
      dsimp only at hv'
      rw [← hv']
      exact hw32
  have hsent : sentJ a s j (w, beta, zeta) cs (sp', bytes') = (observed sp' c.value, bytes' ++ c.value.toBytes) := by
    simp only [sentJ, hjv, hcdef]
  -- the claims
  have hC' : ClaimsInP d'.dmem (claimsW g' ++ (ptW g ++ L)) (ptW g ++ L) g' (cs ++ [c]) := by
    obtain ⟨-, -, -, hci, -⟩ := hC
    have hn56 : 56 * (cs.length + 1) ≤ 56 * (g 34).toNat := by omega
    refine ⟨?_, by rw [h34, List.length_append, List.length_singleton]; omega, ?_, fun i hi => ?_,
      fun h0 => absurd (h34 ▸ h0) hcap0⟩
    · rw [h36, List.length_append, List.length_singleton, BitVec.toNat_add, hlen]
      have : (1#64).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by unfold NoWrap at hnwC; omega)]
    · rw [hcw', hcw, h35, List.length_append, List.length_singleton]
      exact .inr ⟨_, List.mem_append_left _ (List.mem_singleton_self _), le_rfl,
        show _ ≤ (g 35).toNat + 56 * (g 34).toNat by omega⟩
    · rw [h35]
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i cs.length with hi' | hi'
      · rw [List.getElem_append_left hi']
        have hb0 : InBlks ((g 35, 56 * cs.length) :: L) (g 35) (56 * cs.length) :=
          .inr ⟨_, List.mem_cons_self, le_rfl, le_rfl⟩
        have hnw0 : ∀ x ∈ (g 35, 56 * cs.length) :: L, NoWrap x.1 x.2 := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · show (g 35).toNat + 56 * cs.length ≤ 2 ^ 64
            omega
          · exact hnwL x hx
        have hag0 : ∀ q, InBlk ((g 35, 56 * cs.length) :: L) q → d'.dmem.get? q = d.dmem.get? q := by
          rintro q ⟨x, hx, h1, h2⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · refine hsrc q (blk_byte hB (InBlk.mono (fun y hy => List.mem_append_left _
              (List.mem_append_right _ hy)) (by rw [hcw]; exact ⟨_, List.mem_singleton_self _, h1, by
                dsimp only at h2 ⊢; omega⟩))).1 fun hz => ?_
            have hz' : InRange (off (g 35) (56 * cs.length)) 56 q := hslot ▸ hz
            have := claim_slot_range hnwC hroom' hz'
            have h2' : q.toNat < (g 35).toNat + 56 * cs.length := h2
            omega
          · exact hLk' q ⟨x, hx, h1, h2⟩
        exact (ClaimIn.keep hnw0 hag0 (fun x hx => List.mem_cons_of_mem _ hx) hb0
          (toNat_off (by unfold NoWrap at hnwC; omega)) (by omega) (hci i hi')).mono
          fun x hx => List.mem_append_right _ hx
      · obtain rfl : i = cs.length := by omega
        rw [List.getElem_append_right (by omega)]
        simpa using hnew
  refine ⟨hdf, fun p hp => ?_, fun k hk8 => (hg _ (by omega) (by omega)).trans (hag k hk8), σ, ⟨?_, ?_, ?_⟩,
    hk0.trans hk, w, beta, zeta, sp, bytes, hM, ?_, fun i hi => ?_, fs, _, _, _, ptW g ++ L, hrun',
    ⟨pv, ?_, ?_, hpb, fun p hp => ?_⟩, ⟨fun x hx i hi => ?_, fun i hi => ?_⟩, ?_, hC', fun l hl => ?_,
    fun l h1 h2 => ?_, ?_⟩
  · -- the inputs
    obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
    exact (hkeep p hsc fun hz => input_srcW h hp (hZsrc p hz)).trans (hin p hp)
  · exact rt.inv_frame σ _ _ hrt0.1 fun q ho => hkeep q (fun hs => stack_srcW h hs (hrt0.2.2 q ho))
      fun hz => (blk_byte hB (hZB q hz)).2.1 ho
  · exact ⟨LibcWitness.LiveApart.kept hrt0.2.1.1 hk, LibcWitness.GotSlots.frame hrt0.2.1.2 fun l hl i hi =>
      hkeep _ ((pre_rt h).2.2.2.2.2 l hl i hi) fun hz => got_srcW h hl hi (hZsrc _ hz)⟩
  · exact hrt0.2.2
  · -- the data
    refine (hS.frame (fun _ _ _ _ h _ => h) hk (fun _ _ _ _ _ hnb i hi => (hnb.2.2 i hi).2)
      fun x hx i hi => ?_).ghosts hgs
    rcases hS.held x hx with h0 | ⟨k, hn, -, -, -, hnew⟩
    · omega
    · exact hsrc _ (hnew i (by omega)).1 fun hz => hWf.1 x hx i hi (hZC _ hz).right
  · obtain ⟨n, hn, hlv, hnb⟩ := hL i hi
    have hi36 : i < 141 ∧ i ≠ 36 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    exact ⟨n, hn, by rw [hg i hi36.1 hi36.2]; exact hlv, by rw [hg i hi36.1 hi36.2]; exact hnb.kept hk⟩
  · -- the `ProverState`
    rw [hg 30 (by decide) (by decide)]
    have hps' := ProverStateAt.keep (R := fun q => scratchRet m0 S q ∨ Z q) hps (fun _ _ h => h) hk
      (fun q hq => hkeep q (fun h => hq (.inl h)) fun h => hq (.inr h))
      fun q hq hR => hR.elim (hpr q hq).2.1 fun hz => (hpr q hq).2.2.2 (.inl (hZB q hz))
    rw [hsent] at hps'
    simpa only [List.append_assoc] using hps'
  · rw [hsent] at hgr
    exact hgr
  · rw [hg 30 (by decide) (by decide)] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    refine ⟨h1, h2, hk _ h3, fun hc => h4 (hc.imp (hinB p) fun hA => ?_)⟩
    rwa [decAvoid_ghosts fun i _ hi h1 h2 h3 => hg i (by omega) h3] at hA
  · rw [staticRegs_ghosts hgs] at hx
    rw [hjw', hcw']
    exact hWf.1 x hx i hi ∘ InBlk.mono fun y hy => (List.mem_append.mp hy).elim
      (fun hy => List.mem_append_left _ (List.mem_append_left _ hy)) (List.mem_append_right _)
  · have hi36 : i < 141 ∧ i ≠ 36 := by
      simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    rw [hg i hi36.1 hi36.2, hjw', hcw']
    exact hWf.2 i hi ∘ InBlk.mono fun y hy => (List.mem_append.mp hy).elim
      (fun hy => List.mem_append_left _ (List.mem_append_left _ hy)) (List.mem_append_right _)
  · -- the blocks
    exact (hB.perm hperm.symm).step (fun _ h => h) hk fun x hx i hi => ((hB.2 x (hperm.mem_iff.mp hx)).2.1.2.2 i hi).2
  · rw [hg (78 + l) (by omega) (by omega)]
    exact ((hF l hl).keep hnwL hLk').mono fun x hx => List.mem_append_right _ hx
  · rw [hg (78 + l) (by omega) (by omega)]
    exact Decompose.SideOk.mono (fun x hx => List.mem_append_right _ hx) (SideOk.keep hnwL hLk' (hO l h1 h2))
  · -- the jobs after job `j`
    have ht : (sideJobs a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2).take (j + 1) =
        (sideJobs a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2).take j ++
          [(sideJobs a (w, beta, zeta) s (sidesVal a (w, beta, zeta) s).2)[j]] := List.take_succ_eq_append_getElem hj
    refine ⟨?_, hj, ?_, ?_, hmu⟩
    · rw [hcs, ht, jobClaims_append, List.append_assoc]
      simp only [jobClaims, List.map_cons, List.map_nil, hcdef, hjo]
    · rw [hg (78 + s) (by omega) (by omega)]
      exact (hFs.keep hnwL hLk').mono fun x hx => List.mem_append_right _ hx
    · have hJ' := JobsAt.keep (L := jobsW g) (fun x hx => hnwJP x (List.mem_append_left _ (List.mem_append_left _ hx)))
        (fun q hq => hLk q (InBlk.mono (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hq))
        (fun x hx => hx) hJ
      unfold JobsAt at hJ' ⊢
      rw [hg 82 (by decide) (by decide), hg 83 (by decide) (by decide), hg 84 (by decide) (by decide)]
      exact hJ'

end

end

end ProverAsm.Bus.X64.Balance.Decompose
