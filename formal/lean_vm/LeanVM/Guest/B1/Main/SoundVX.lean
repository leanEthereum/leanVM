/-
  LeanVM.Guest.B1.Main.SoundVX

  `main`, soundly, its witness decoded from the frame map, for any reader of the leanXMSS
  signature off `main_loop2`'s frames whose segment statement holds.
-/

module

import LeanVM.Guest.B1.Sig.Interface
public import LeanVM.Guest.B1.Sig.XmssSound
public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.B1.Da.Verify
import LeanVM.Guest.B1.Sig.SphincsSound
public import LeanVM.Guest.B1.VerifySub.Interface
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Holders
import LeanVM.Guest.Batch.Node
import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Main.World
public import LeanVM.Guest.B1.Sig.SphincsSig
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Verifier.DeferredShape

/-!
# `main`, its witness decoded from the frame map, the leanXMSS reader a parameter

`decWitVX sigOf σ rd V piOf` is `SoundV`'s `decWitV` with the leanXMSS signature of raw iteration
`j` read by `sigOf` off `main_loop2`'s frame at its arguments (`V "main_loop2" args []`: the
leanXMSS check is inline in `main_loop2` at 40f877dc). `main_sound_VX`: given the segment's
statement for `sigOf` (`Sig.verify_lean_xmss_sound_Spec sigOf`) and `verify_sub`'s (`SubSoundW`), a
run of `main`'s body gives the statement of the public input's digest, held by `decWitVX sigOf σ rd
V piOf`. `SoundV` instantiates it with the xmss family's reader and proof.
-/

/-!
# `main`, soundly

`main_sound_C`: on a memory image whose public input cells hold `D`, under a call relation `C` that
unfolds and lies below `coreProgram.Rel`, given the callees' contracts on `C`'s calls with witness
functions (`CalleesWC`), a run of `main`'s body gives
the decoded IV and statement of digest `D` (`own_digest`), and `NodeRelation` of the decoded witness:
the deferred claim's shape, every child's proof accepted by the deferring verifier for the child's
decoded statement (`kid_sub`, `kid_digest`), every raw signature verifying and every declared
signature claim held (`signatures_held`), the DA digest the direct DA check's, zeros or a child's (`da_rel`), and the
deferred claim the leaf's zero point or the batching of the
children's claims (`aggregate_claims`' contract). `exponent_tables` is B1-a's
(`exponent_tables_holds`); every other deterministic callee is this family's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

theorem deferOfCells_of {d : BytecodeClaim} (hl : d.bytecodePoint.length = bytecodeVars) :
    deferOfCells d.toWords = d := by
  have hb : bytecodeVars = 23 := rfl
  unfold deferOfCells BytecodeClaim.toWords
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp

set_option maxRecDepth 100000 in
/-- `tabs = g_squares · g^236`'s word. -/
theorem word_g236 : word 133823759239872512 0 = gen ^ 236 := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

theorem length_readCells (rd : Reader) (p : E) (n : ℕ) : (readCells rd p n).length = n := by
  rw [readCells_eq_memRun, length_memRun]

theorem log2_bytecode {bytecode : List K} (h : bytecode.length = 2 ^ bytecodeVars) :
    Nat.log2 bytecode.length = bytecodeVars := by
  rw [h, Nat.log2_two_pow]

variable {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

instance : Nonempty KidRec :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => 0, [], fun _ => 0, [], [], false, false⟩⟩

/-- **A child's proof**: its fresh claim at `child_fresh · g^(24c)`, and the deferring verifier
accepts its proof for the decoded child's statement under the decoded IV. -/
theorem kid_sub {bytecode : List K} {wX : List E → LeanXmss.SignatureFields}
    {wS : E → Sphincs.SignatureFields}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) (MF : MainFacts C rd σ)
    (hK : ∀ c < lg σ 6, KidOk C rd σ c (Kr c))
    {rx rs : ℕ → ℕ} (hW : Writers rd (σ (.n (val% «main» "cover"))) (segsOf σ Kr) (LXS σ) (LSS σ) (slOf σ Kr rx rs))
    {c : ℕ}
    (hc : c < lg σ 6) :
    (decKid rd σ wV c).freshClaim.bytecodePoint.length = bytecodeVars ∧
      ReadsAt rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)) (BytecodeClaim.toWords (decKid rd σ wV c).freshClaim) ∧
      verifyDeferred bytecode (decIv σ) (statementDigest (decIv σ) (kidStmt rd σ c))
        (decKid rd σ wV c).freshClaim (decKid rd σ wV c).proof = true := by
  have k := hK c hc
  obtain ⟨pi0, pi1, s0, s1, gsq, out, hargs, iv, pi, fresh, hs, hp, hfl, hfr, hvd⟩ :=
    cw.sub _ _ _ _ _ _ k.sub ⟨MF.exp, MF.win, MF.split⟩
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargs
  have hiv : decIv σ = iv := by
    unfold decIv; rw [show σ (.n (val% «main» "fiat_shamir_iv[0]")) = (digestHalves iv).1 by rw [← hs],
      show σ (.n (val% «main» "fiat_shamir_iv[1]")) = (digestHalves iv).2 by rw [← hs], digestOfCells_scalars]
  have hpi : pi = statementDigest (decIv σ) (kidStmt rd σ c) := by
    apply digestCells_inj
    rw [← kid_digest MF hK hW hc, digestCells, ← hp]
  have hlen : (BytecodeClaim.toWords fresh).length = 24 := by
    simp [BytecodeClaim.toWords, hfl, bytecodeVars]
  have hfresh : (decKid rd σ wV c).freshClaim = fresh := by
    show fixedOfCells (readCells rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)) 24) = fresh
    rw [readCells_of_readsAt hfr hlen, fixedOfCells_cells hfl]
  have hargs : subArgs rd σ c = [(Kr c).p0, (Kr c).p1, σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "g_squares")),
      σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)] := by
    unfold subArgs
    rw [cellAt_eq_memAt, memAt_of_load k.pi0, memAt_of_load k.pi1]
  rw [← hargs] at hvd
  refine ⟨by rw [hfresh]; exact hfl, by rw [hfresh]; exact hfr, ?_⟩
  rw [hfresh, ← hpi, hiv]
  exact hvd

/-- **Every child's `verify_sub` call**, the exponent tables its precondition asks holding. -/
theorem kids_called (hm : MemOk rd) (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hX : ∀ args, C fn_idx% «main_loop2» args [] → ∃ sig, Loop2Out C rd args sig)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) {c : ℕ}
    (hc : c < nKids σ) :
    C fn_idx% «verify_sub» (subArgs rd σ c) [] ∧ ExpTables rd (σ (.n (val% «main» "g_squares"))) ∧
      ExpWinTab rd (σ (.n (val% «main» "g_squares"))) ∧
      ExpSplitTab rd (σ (.n (val% «main» "g_squares"))) := by
  have MF := main_facts hCu hle hm exponent_tables_holds hX (σ := σ) hb
  rw [nKids_eq] at hc
  obtain ⟨k, hk⟩ := kid_rec hm MF c hc
  refine ⟨?_, MF.exp, MF.win, MF.split⟩
  unfold subArgs
  rw [cellAt_eq_memAt, memAt_of_load hk.pi0, memAt_of_load hk.pi1]
  exact hk.sub

/-- **`main`, soundly, its witness decoded, under a call relation `C`** that unfolds and lies
below `coreProgram.Rel`, given the callees' contracts on `C`'s calls: the witness holds the
statement. -/
theorem main_sound_C {bytecode : List K}
    (hbl : bytecode.length = 2 ^ bytecodeVars) (hm : MemOk rd) (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    {wX : List E → LeanXmss.SignatureFields} {wS : E → Sphincs.SignatureFields}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (σ (.n (val% «main» "byte_bits"))) wX wS wD wV wA) {D : Digest256}
    (hp0 : LoadHolds rd 1 0 (digestHalves D).1) (hp1 : LoadHolds rd 1 1 (digestHalves D).2)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) :
    statementDigest (decIv σ) (decStmt σ rd) = D ∧
      NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWit σ rd wX wS wD wV wA) := by
  have MF := main_facts hCu hle hm exponent_tables_holds (fun _ h => ⟨_, cw.xmss _ h⟩) (σ := σ) hb
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 6, KidOk C rd σ c (Kr c) := by
    have hex : ∀ c, c < lg σ 6 → ∃ k : KidRec, KidOk C rd σ c k := kid_rec hm MF
    choose! Kr hK using hex
    exact ⟨Kr, hK⟩
  obtain ⟨rx, rs, hrx, hrs⟩ := raw_slots MF
  have hW := writers MF hK hrx hrs
  have hown := own_digest MF
  have hlog := log2_bytecode hbl
  -- the statement's digest
  have hdig : statementDigest (decIv σ) (decStmt σ rd) = D := by
    apply digestCells_inj
    rw [← hown, loadHolds_unique MF.pub.1 hp0, loadHolds_unique MF.pub.2 hp1]
    rfl
  have hdlen : (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24).length = 24 := length_readCells _ _ _
  refine ⟨hdig, nodeRel_iff.mpr ⟨?_, ?_, signatures_held MF hK hW hm cw, ?_, ?_⟩⟩
  · -- the deferred claim's shape
    show (deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24)).bytecodePoint.length = _
    rw [deferOfCells_point hdlen, hlog]
  · -- the children
    intro ch hch
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
    rw [List.mem_range, nKids_eq] at hc
    exact (kid_sub cw MF hK hW hc).2.2
  · -- the DA digest
    obtain ⟨hsome, hnone⟩ := da_rel MF cw
    cases hd : (decWit σ rd wX wS wD wV wA).daMatrix with
    | none => exact hnone hd
    | some p => exact hsome p.1 p.2 hd
  · -- the deferred claim
    by_cases h6 : lg σ 6 = 0
    · have hnil : (decWit σ rd wX wS wD wV wA).children = [] := by
        show (List.range (nKids σ)).map _ = []
        rw [nKids_eq, h6]; rfl
      rw [ite_pos' hnil]
      show (deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24)).bytecodePoint = _
      rw [hlog]
      unfold deferOfCells
      simp only
      apply List.ext_getElem (by simp [length_readCells, bytecodeVars])
      intro i h1 h2
      simp only [List.getElem_take, List.getElem_replicate]
      simp only [List.length_replicate] at h2
      simp only [readCells, List.getElem_map, List.getElem_range]
      exact memAt_of_load (MF.leaf h6 i (by simp [bytecodeVars] at h2; omega))
    · have hne : (decWit σ rd wX wS wD wV wA).children ≠ [] := by
        show (List.range (nKids σ)).map _ ≠ []
        rw [nKids_eq]
        simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
        exact h6
      rw [ite_neg' hne]
      obtain ⟨htab, hcall⟩ := MF.agg h6
      have hwin : WinTabs rd (σ (.n (val% «main» "s61.e.s0#1"))) := by
        rw [htab, word_g236]; exact winTabs_of_expWinTab MF.win
      obtain ⟨out, hol, hor, hb⟩ := cw.agg _ _ _ _ _ _ hcall hwin (lg σ 6) (by omega) MF.kids.2
        MF.kids.1
      have hdef : (decStmt σ rd).deferredClaim = out := by
        show deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24) = out
        rw [readCells_of_readsAt hor (by simp [BytecodeClaim.toWords, hol, bytecodeVars]),
          deferOfCells_of hol]
      have hch : (decWit σ rd wX wS wD wV wA).children = (List.range (lg σ 6)).map (decKid rd σ wV) := by
        show (List.range (nKids σ)).map _ = _
        rw [nKids_eq]
      rw [hdef]
      have hcs : (decWit σ rd wX wS wD wV wA).childClaims (decIv σ) =
          ((List.range (lg σ 6)).map (decKid rd σ wV)).map fun c ↦
            ⟨statementDigest (decIv σ) c.statement, c.freshClaim, c.statement.deferredClaim⟩ := by
        unfold NodeWitness.childClaims
        rw [hch]
      have hcore : Batch.batchCore ((decWit σ rd wX wS wD wV wA).childClaims (decIv σ))
          (decWit σ rd wX wS wD wV wA).batchingHints = some out := by
        rw [hcs]
        refine hb _ (by simp) fun c hc => ?_
        simp only [List.length_map, List.length_range] at hc
        simp only [List.getElem_map, List.getElem_range]
        obtain ⟨hfl, hfr, -⟩ := kid_sub cw MF hK hW hc
        have k := hK c hc
        have hkd := kid_digest MF hK hW hc
        simp only [digestCells, List.cons.injEq, and_true] at hkd
        refine ⟨hfl, ?_, ?_, ?_, hfr, ?_⟩
        · show (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).bytecodePoint.length = _
          exact deferOfCells_point (length_readCells _ _ _)
        · show LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c)
            (digestHalves (statementDigest (decIv σ) (kidStmt rd σ c))).1
          rw [← hkd.1]; exact k.pi0
        · show LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c + 1)
            (digestHalves (statementDigest (decIv σ) (kidStmt rd σ c))).2
          rw [← hkd.2]; exact k.pi1
        · show ReadsAt rd _ (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).toWords
          rw [readCells_of_readsAt k.defreads k.deflen, deferOfCells_cells k.deflen]
          exact k.defreads
      refine ⟨⟨?_, ?_, ?_⟩, hcore⟩
      · rw [hcs]
        simp only [List.length_map, List.length_range]
        exact MF.kids.2
      · rw [hlog, ← Batch.batch_point_length hcore, hol]
      · rw [hcs]
        intro c hc
        obtain ⟨ch, hch', rfl⟩ := List.mem_map.mp hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hch'
        rw [List.mem_range] at hi
        have hv := (kid_sub cw MF hK hW hi).2.2
        refine ⟨verifyDeferred_shaped hv, ?_⟩
        show (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * i)) 24)).bytecodePoint.length = _
        rw [deferOfCells_point (length_readCells _ _ _), hlog]

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **`main`'s witness, decoded from the frame map `V`**, the leanXMSS reader `sigOf`. -/
noncomputable def decWitVX (sigOf : Val → LeanXmss.SignatureFields) (σ : Val) (rd : Reader)
    (V : FrameMap) (piOf : Reader → Val → FrameMap → Proof) : NodeWitness :=
  decWit σ rd (fun args => sigOf (V fn_idx% «main_loop2» args []))
    (fun p => Sig.sphincsSigOf (V fn_idx% «verify_sig_lean_sphincs» [p, σ (.n (val% «main» "byte_bits"))] []) V)
    (fun args rets => Da.dvWit (V fn_idx% «da_verify» args rets) V)
    (fun args => piOf rd (V fn_idx% «verify_sub» args []) V)
    (fun args => aggHints rd (V fn_idx% «aggregate_claims» args []))

theorem find_verify_sub : coreProgram.find? fn_idx% «verify_sub» = some fn% «verify_sub» :=
  coreProgram_find?_at (j := idx% «verify_sub») rfl

/-- **`verify_sub`'s statement, its proof named by `piOf`**: on a memory image of at most `2^32`
words, under a call relation that unfolds at `V` and lies below `coreProgram.Rel`, a run of its
body whose arguments hold the exponent tables returns nothing, and its proof `piOf L.read σ V` is
accepted for the public input and the IV of its arguments. -/
def SubSoundW (bytecode : List K) (piOf : Reader → Val → FrameMap → Proof) : Prop :=
  bytecode.length = 2 ^ bytecodeVars → ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 →
    ∀ (C : CallRel) (V : FrameMap), UnfoldsV L.read C V → CallRel.Le C (coreProgram.Rel L.read) →
      ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre L.read ((fn% «verify_sub»).params.map σ) →
          rets = [] ∧ VerifySubOut bytecode L.read ((fn% «verify_sub»).params.map σ)
            (piOf L.read σ V)

/-- Child `c`'s `verify_sub` valuation, off the frame map. -/
noncomputable def kidFrame (rd : Reader) (σ : Val) (V : FrameMap) (c : ℕ) : Val :=
  V fn_idx% «verify_sub» (subArgs rd σ c) []

/-- **What every child's `verify_sub` frame gives**: a property `Q` that a run of `verify_sub`'s
body under its precondition has holds at each child's frame of a run of `main`'s body. -/
theorem kids_of_sub {Q : Reader → Val → FrameMap → Prop} {sigOf : Val → LeanXmss.SignatureFields}
    (hx : Sig.verify_lean_xmss_sound_Spec sigOf)
    (hq : ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV L.read C V → CallRel.Le C (coreProgram.Rel L.read) → ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre L.read ((fn% «verify_sub»).params.map σ) → Q L.read σ V)
    (rd : Reader) (hm : MemOk rd) (C : CallRel) (V : FrameMap) (hV : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = [])) {c : ℕ}
    (hc : c < nKids σ) : Q rd (kidFrame rd σ V c) V := by
  obtain ⟨hcall, hexp, hwin, hsplit⟩ := kids_called hm (unfolds_of_V hV) hle (fun args h ↦ by
    obtain ⟨hp, hbx⟩ := body_ofV hV find_loop2 h
    exact ⟨_, loop2Out_of_body hx hp hbx⟩) hb hc
  obtain ⟨κ, -, hκ, L, rfl⟩ := id hm
  obtain ⟨hp, hbv⟩ := body_ofV hV find_verify_sub hcall
  exact hq L hκ C V hV hle _ _ hbv (by unfold kidFrame; rw [hp]; exact ⟨hexp, hwin, hsplit⟩)

/-- **`main` is sound, its witness decoded from the frame map**, the leanXMSS reader `sigOf`,
given the segment's statement and `verify_sub`'s with its proof named. -/
theorem main_sound_VX {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {sigOf : Val → LeanXmss.SignatureFields} (hx : Sig.verify_lean_xmss_sound_Spec sigOf)
    (hv : SubSoundW bytecode piOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) → ∀ (D : Digest256) (σ : Val),
        LoadHolds rd 1 0 (digestHalves D).1 → LoadHolds rd 1 1 (digestHalves D).2 →
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
          statementDigest (decIv σ) (decStmt σ rd) = D ∧
            NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWitVX sigOf σ rd V piOf) := by
  intro hbl rd hm C V hV hle D σ hp0 hp1 hb
  obtain ⟨κ, -, hκ, L, rfl⟩ := id hm
  refine main_sound_C hbl hm (unfolds_of_V hV) hle ⟨?_, ?_, ?_, ?_, ?_⟩ hp0 hp1 hb
  · intro args h
    obtain ⟨hp, hbx⟩ := body_ofV hV find_loop2 h
    exact loop2Out_of_body hx hp hbx
  · intro p h hbb ht
    obtain ⟨hp, hbs⟩ := body_ofV hV Sig.find_verify_sig_lean_sphincs h
    obtain ⟨-, ho⟩ := Sig.verify_sig_lean_sphincs_sound_holdsP coreProgram C V L hκ hV _ _ hbs
    rw [Sig.verify_sig_lean_sphincs_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨e0, e1⟩ := hp
    rw [e0, e1] at ho
    exact ho hbb ht
  · intro rets h hcw
    obtain ⟨hp, hbd⟩ := body_ofV hV Da.find_da_verify h
    have hp0 : V fn_idx% «da_verify» [σ (.n (val% «main» "byte_bits"))] rets (.n 0) = σ (.n (val% «main» "byte_bits")) := by
      have e : (fn% «da_verify»).params.map (V fn_idx% «da_verify» [σ (.n (val% «main» "byte_bits"))] rets) =
          [V fn_idx% «da_verify» [σ (.n (val% «main» "byte_bits"))] rets (.n 0)] := rfl
      rw [e] at hp
      simpa using hp
    exact Da.da_verify_sound_w hV hle hm (by rw [hp0]; exact hcw) hbd
  · intro pi0 pi1 s0 s1 gsq out h hexp
    obtain ⟨hp, hbv⟩ := body_ofV hV find_verify_sub h
    obtain ⟨-, ho⟩ := hv hbl L hκ C V hV hle _ _ hbv (by rw [hp]; exact hexp)
    rw [hp] at ho
    exact ho
  · intro ncg cpi cfresh ccarried dst tabs h hw m hm1 hm16 hN
    obtain ⟨hp, hba⟩ := body_ofV hV find_aggregate_claims h
    exact (aggregate_claims_val hm hle hp hba hw m hm1 hm16 hN).2

end
end LeanVM.Guest.B1.Main
