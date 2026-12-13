/-
  Guest.Functions.VerifySub.CompleteFs

  `verify_sub` complete on an honest child at the deployed frame sizes and certificates, by a node popping its
  hints and exact at every node.
-/

module

public import Guest.Functions.Whir.CRecHosPE
public import Guest.Functions.VerifySub.CompleteHon
public import Guest.Functions.VerifySub.FsMono
public import Guest.Functions.VerifySub.ChildPopsHon
public import Guest.Functions.VerifySub.CompletePops
public import Guest.Functions.VerifySub.Completeness.TargetHon
public import Guest.Functions.VerifySub.Honest.VtSlot
public import Guest.Functions.VerifySub.Honest.VkSlot
public import Guest.Functions.KeccakGkr.VkCWE
public import Guest.Count.VsWordsOs
public import Guest.BytecodeLevel.RunsFit
public import Guest.BytecodeLevel.RunsInj
public import Guest.BytecodeLevel.RunsConsec
public import Guest.BytecodeLevel.VsRunsApart
public import Guest.BytecodeLevel.VtRunsApart
import Guest.Count.Fast
import Guest.Functions.VerifySub.Honest.Vt
import Guest.Functions.VerifySub.Sizes

/-!
# `verify_sub` at the deployed frame sizes

`ChildSegs.ownW_le`: the own buffers' honest words within their sizes. `ChildSegs.fresh_eq`: the deferred claim's
words are the bus point's first `19` coordinates, the slot point and `verify_tables`' bytecode value. `vsSlotB`,
`vsSlotP`: the slots' and `verify_keccak`'s bounds and predicates at the deployed instance. `verify_sub_completeFs`:
`verify_sub_completeHon` on the segments whose bus challenges end at `busEnd` (`ChildSegs.canon`), its callees'
names, bounds and predicates to `vsTsAny` within `vsBoundAt` (`vs_tsAny_of`, `vs_bound_le`), its entries the child's
hints (`vs_childPops_hon`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.KeccakHash
open Common Common.Parameters Iop Pcs.Verifier

@[expose] public section

/-! ## The honest child's words -/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The own buffers' honest words within their sizes.** -/
theorem ownW_le (hbl : bytecode.length = 2 ^ 23)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap) :
    List.Forall₂ (fun c s => c.length ≤ s) S.ownW vsSizes := by
  have F := S.vsSigFacts hbl
  have O := S.vsOwnShape hbl
  have hd := S.d_bounds hbl
  have hτ := S.tau_bounds hbl
  have hn : S.nT ≤ 30 := S.nT_le hbl
  have hcap : Coverage.childStreamCap = 8192 := by decide +kernel
  have hq : qkeccakSlotBits = 6 := by decide +kernel
  have hct : S.ctab.length = 64 := by
    rw [ChildSegs.ctab, ringCoefficients_length (by simp [S.rchs_length, ringMapWidth])
      (by simp [S.rchs_length, ringMapWidth])]
  simp only [ChildSegs.ownW, vsSizes]
  refine .cons O.pool.le <| .cons ?_ <| .cons ?_ <| .cons ?_ <| .cons ?_ <| .cons ?_ <| .cons ?_ <|
    .cons le_rfl <| .cons (S.wb_length hbl).le <| .cons ?_ <| .cons ?_ <| .cons O.slots.le <| .cons ?_ <|
    .cons S.kcS_length.le <| .cons ?_ <| .cons ?_ <| .cons S.rchs_length.le <| .cons hct.le .nil
  · simp only [vsStreamW, List.length_append, List.length_replicate]; omega
  · rw [List.length_map, S.hrowsL]
  · simp [vsDimsW, S.hs_length]
  · simp [vsKbW, S.hs_length]
  · rw [F.hzl]; omega
  · rw [S.oodZ_length]; exact S.hmu30
  · rw [Tables.VtHonest.chiW_length]; show S.nT ≤ 34; omega
  · simp [Tables.vtIdxcW]
  · rw [S.kc_point_length]; omega
  · simp only [ChildSegs.rhoW, List.length_append, List.length_take, vs_squeezeN_length]; omega
  · simp only [ChildSegs.kcWs, List.length_append, kcCs_length, kcEs_length]; decide +kernel

/-- **The deferred claim's words**: the bus point's first `logBytecode` coordinates, then the slot point and
`verify_tables`' bytecode value. -/
theorem fresh_eq (hbl : bytecode.length = 2 ^ 23) :
    BytecodeClaim.toWords c.freshClaim = S.rG.2.1.take 19 ++ S.H.slots ++ [S.H.bv] := by
  obtain ⟨hok, -⟩ := S.H_run (S.s4_pend hbl)
  have h := hok.hbv ⟨⟨default, [], none⟩, [], [], []⟩
  have hlb : S.H.L.logBytecode = 19 := logBytecode_eq hbl _ _
  rw [hlb] at h
  simp only [ChildSegs.H, ChildSegs.H0, claimedBytecodeValue, VerifierProgram.require] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    have e1 : c.freshClaim.bytecodePoint = S.rG.2.1.take 19 ++ S.H.slots := h1.symm
    have e2 : c.freshClaim.bytecodeValue = S.H.bv := h2.symm
    rw [BytecodeClaim.toWords, e1, e2]
  · simp [Tables.tbRun, runTyped] at h

theorem canon_μs (hd : 20 ≤ S.d) : (S.canon hd).μs = S.μs := by
  simp only [ChildSegs.μs, ChildSegs.canon]

theorem canon_rate (hd : 20 ≤ S.d) : (S.canon hd).rate = S.rate := by
  simp only [ChildSegs.canon]

theorem canon_segSteps (hd : 20 ≤ S.d) (hS : SegSteps S) : SegSteps (S.canon hd) := by
  simpa only [SegSteps, ChildSegs.canon] using hS

end ChildSegs

/-! ## The deployed instance -/

theorem vsArgs_pi (iv : Digest256) (c : Child) (sqE outE : ℕ) :
    ((vsArgs iv c sqE outE).getD 0 0, (vsArgs iv c sqE outE).getD 1 0) =
      digestHalves (Node.statementDigest iv c.statement) := by
  simp only [vsArgs, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.eta]

theorem vsArgs_iv (iv : Digest256) (c : Child) (sqE outE : ℕ) :
    ((vsArgs iv c sqE outE).getD 2 0, (vsArgs iv c sqE outE).getD 3 0) = digestHalves iv := by
  simp only [vsArgs, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.eta]

theorem squeeze_fs_le : ∀ f ∈ squeezeNames, BytecodeLevel.fs f ≤ Count.wSB f := by
  rw [← Count.fsFast_eq, ← Count.wSBFast_eq]; decide +kernel

/-- **`squeeze_point_from`'s arm within the dispatch's bound** at the deployed frames. -/
theorem spf_le {μ : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) :
    BytecodeLevel.fs (spfName μ) ≤ armMax Count.vsWordsOs.Kst squeezeNames := by
  rw [spfName_getD h1 h2]
  have hm : squeezeNames.getD (μ - 20) 0 ∈ squeezeNames := by
    rw [List.getD_eq_getElem _ _ (by simp [squeezeNames]; omega)]; exact List.getElem_mem _
  exact (squeeze_fs_le _ hm).trans (le_armMax _ hm)

theorem om_le :
    BytecodeLevel.fs fn_idx% «opening_message__L1_L1» ≤ Count.vsWordsOs.Kst fn_idx% «opening_message__L1_L1» := by
  rw [show Count.vsWordsOs.Kst = Count.wSB from rfl]
  rw [← Count.fsFast_eq, ← Count.wSBFast_eq]; decide +kernel

theorem kc_le : BytecodeLevel.fs fn_idx% «keccak_claims» + 7 ≤ Count.vsWordsOs.Kst fn_idx% «keccak_claims» := by
  rw [show Count.vsWordsOs.Kst = Count.wSB from rfl]
  rw [← Count.fsFast_eq, ← Count.wSBFast_eq]; decide +kernel

/-- **The slots' and `verify_keccak`'s bounds** at the deployed instance, `open_stacked`'s at the stack log `μ`. -/
noncomputable def vsSlotB (μ : ℕ) : ℕ → ℕ
  | 3 => BytecodeLevel.fs fn_idx% «certify_placement» + Tables.cpSizes.sum
  | 9 => Tables.vtMax BytecodeLevel.fs Count.vsWordsOs.vt
  | 12 => vkBound
  | 14 => osBosAt BytecodeLevel.fs Count.vsWordsOs.Bnd μ
  | _ => termBound BytecodeLevel.fs Count.vsWordsOs.Beqc Count.vsWordsOs.K15 Count.vsWordsOs.Bcs Count.vsWordsOs.Brs

/-- **The slots' and `verify_keccak`'s predicates** at the deployed instance: `certify_placement` pops its group
order, `verify_tables` within its weights popping its entries, `open_stacked` popping the child's Merkle hints
within its callees' bounds, the terminal within its weights; every tree exact. -/
noncomputable def vsSlotP {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) :
    ℕ → Reader → Tree → Prop
  | 3 => fun rd t ↦ vsPcp S.logMem S.hs rd t ∧ ExE rd t
  | 9 => fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (Count.vsWordsOs.ωv op)
      (vtWB Count.vsWordsOs.toVsWords op) t) ∧ Tables.VtPops S.H rd t) ∧ ExE rd t
  | 12 => ExE
  | 14 => fun rd t ↦ (vsPos bytecode iv c S.layout.stackLanes rd t ∧
      OsWithin BytecodeLevel.fs Count.vsWordsOs.Bnd (S.μs - Whir.minOpenLog) t) ∧ ExE rd t
  | _ => fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (Count.vsWordsOs.ωv op)
      (termWB Count.vsWordsOs.toVsWords op) t) ∧ ExE rd t

/-- **The slots and `verify_keccak` on an honest child at the deployed instance**, within `vsSlotB` by trees of
`vsSlotP`. -/
theorem vs_slotsKidOk {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (T : ChildSegs bytecode iv c) (hS : SegSteps T)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true) (sqE : ℕ) :
    ∀ fp, ∀ j ∈ vsSlotKids, KidOk LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert 16
      ((vsKidsAt T LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert sqE
        (T.honQAt LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert sqE) fp).getD j noKid) (vsSlotB T.μs j) (vsSlotP T j) := by
  have hvk := verify_keccak_completeAtBE_fs (κ := 16) (by norm_num) LeanVM.Guest.BytecodeLevel.runsFit
    LeanVM.Guest.BytecodeLevel.runsInj LeanVM.Guest.BytecodeLevel.fs_tailKey_le
  intro fp j hj
  simp only [vsSlotKids, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact T.cp_kidOkP hbl (by norm_num) (vsBases LeanVM.Guest.BytecodeLevel.fs fp) sqE (vsRunsAt LeanVM.Guest.BytecodeLevel.cert fp)
  · exact T.vt_kidOk hbl (by norm_num) LeanVM.Guest.BytecodeLevel.runsFit LeanVM.Guest.BytecodeLevel.vtRunsApart
      Count.vsWordsOs.vt Count.vsWordsOs.vtW (vsBases LeanVM.Guest.BytecodeLevel.fs fp) sqE
      (vsRunsAt LeanVM.Guest.BytecodeLevel.cert fp)
  · exact T.vk_kidOk hbl hvk _ sqE _ _
  · exact ChildSegs.os_kidOk hbl T hS hvd (by norm_num) LeanVM.Guest.BytecodeLevel.runsFit LeanVM.Guest.BytecodeLevel.runsConsec
      LeanVM.Guest.BytecodeLevel.runsInj Count.vsWordsOs (vsBases LeanVM.Guest.BytecodeLevel.fs fp) sqE
      (vsRunsAt LeanVM.Guest.BytecodeLevel.cert fp)
  · exact T.term_kidOk hbl (by norm_num) Count.vsWordsOs (vsBases LeanVM.Guest.BytecodeLevel.fs fp) sqE
      (vsRunsAt LeanVM.Guest.BytecodeLevel.cert fp)

/-- Every slot's and `verify_keccak`'s tree is exact. -/
theorem vs_slotsPE {bytecode : List K} {iv : Digest256} {c : Child} (T : ChildSegs bytecode iv c) :
    ∀ j ∈ vsSlotKids, ∀ rd t, vsSlotP T j rd t → ExE rd t := by
  intro j hj rd t h
  simp only [vsSlotKids, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact h.2
  · exact h.2
  · exact h
  · exact h.2
  · exact h.2

/-- `verify_sub_completeFs` on segments whose bus challenges end at `busEnd`. -/
theorem verify_sub_completeFsC {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (T : ChildSegs bytecode iv c) (hS3 : T.s3.state = T.busEnd) (hS : SegSteps T)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true)
    (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert 16 fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE)
      (Returns [])
      (fun rd t ↦ (vsTsAny LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.Count.vsWordsOs vkBound T.μs T.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound T.μs T.rate) := by
  have hd := T.d_bounds hbl
  have hτ := T.tau_bounds hbl
  obtain ⟨-, hxsT, -, hlT⟩ := T.H_run (T.s4_pend hbl)
  have hwl : T.H.words.length = T.xsT.length := by rw [hxsT]
  have hcew : T.H.cewAt + Tables.nColEvals = T.xsT.length := by
    have hCE : Tables.nColEvals = Tables.vtNW := by decide +kernel
    have hn : T.H.n = T.nT := rfl
    unfold Tables.VtHonest.cewAt
    omega
  have hout' : ∃ x ws, (vsArgs iv c sqE outE).getD 5 0 = ptr x ∧ (x, ws) ∈ Lin ∧ 24 ≤ ws.length := by
    refine ⟨outE, _, rfl, hout, ?_⟩
    have hsl : T.H.slots.length = 4 := (T.vsOwnShape hbl).slots
    have hz : T.rG.2.1.length = T.d := (T.vsSigFacts hbl).hzl
    rw [T.fresh_eq hbl]
    simp only [List.length_append, List.length_take, List.length_singleton, hsl, hz]
    omega
  have hk := vs_slotsKidOk hbl T hS hvd sqE
  have hPE := vs_slotsPE T
  have h1 : 20 ≤ T.μs := T.hmu20
  have h2 : T.μs ≤ 30 := T.hmu30
  have hdd : T.d - 20 < 14 := by omega
  have hτ32 : T.τ ≤ 32 := by omega
  refine (verify_sub_completeHon hbl (S := T) hS3 LeanVM.Guest.BytecodeLevel.runsFit LeanVM.Guest.BytecodeLevel.vsRunsApart
    LeanVM.Guest.BytecodeLevel.runsInj (κ := 16) (by norm_num) sqE (T.ownW_le hbl hst) hwl hcew Lin hexp
    (vsArgs iv c sqE outE) rfl (vsArgs_pi iv c sqE outE) (vsArgs_iv iv c sqE outE) rfl hout' Count.vsWordsOs.vbg
    Count.vsWordsOs.hg Count.vsWordsOs.hl14 Count.vsWordsOs.hrho (LeanVM.Guest.BytecodeLevel.fs_tailKey_le _)
    (T.kPt_length hbl).ge
    (lt_of_le_of_lt hτ.2 (by norm_num)) (vsSlotB T.μs) (vsSlotP T) hk hPE
    (fun fp outs ho ↦ vs_hkr T hbl hexp fp outs ho)
    (fun fp outs ho rd _ hB hLin hO ↦ vs_hkm T hbl hexp fp outs ho hB hLin hO)
    (fun fp outs hlen ho rd _ hB hLin hLo ↦
      ⟨vs_targetHon hbl T hS3 ho hlen hLo (fun i hi ↦ (Main.memL_append.mp hB).2 _ (vs_own_memV rfl hi)) rfl
        rfl rfl, by
          rw [vs_vtBv T ho hlen]
          have h := hLin _ hout
          rwa [T.fresh_eq hbl] at h⟩)).monoV
    (vs_bound_le Count.vsWordsOs (b := vsSlotB T.μs) le_rfl le_rfl le_rfl le_rfl le_rfl (spf_le h1 h2) om_le kc_le hdd
      hτ32) ?_
  rintro rd t rets hv ⟨⟨hF, σ, ks, e, hq⟩, hE⟩
  exact ⟨⟨vs_tsAny_of Count.vsWordsOs (b := vsSlotB T.μs) (P := vsSlotP T) h1 h2 le_rfl le_rfl le_rfl le_rfl le_rfl
      (spf_le h1 h2) om_le kc_le hdd hτ32 (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.2) (fun _ h ↦ h.1) hF,
    vs_childPops_hon hbl hst (T.vsOwnShape hbl) rfl e hq hF hv (fun _ h ↦ h.1) (fun _ h ↦ h.1.2)
      (fun _ h ↦ h.1.1)⟩, hE⟩


/-- **`verify_sub` is complete on an honest child at the deployed instance** within `vsBoundAt` at its stack log and
rate, by a node popping `childHints` and exact at every node, on segments whose query steps are the child's. -/
theorem verify_sub_completeFs {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true)
    (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert 16 fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE)
      (Returns [])
      (fun rd t ↦ (vsTsAny LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound S.μs S.rate) := by
  have hd := (S.vsRunFacts hbl).hd.1
  have h := verify_sub_completeFsC hbl (S.canon hd) (S.canon_hs3 hd) (S.canon_segSteps hd hS) hvd sqE outE Lin hst
    hexp hout
  rw [S.canon_μs hd, S.canon_rate hd] at h
  exact h

end
end LeanVM.Guest.Functions.VerifySub
