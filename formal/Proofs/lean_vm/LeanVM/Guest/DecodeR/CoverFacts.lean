module

public import LeanVM.Guest.DecodeR.Main
public import LeanVM.Guest.EndFinal
public import LeanVM.Guest.B1.Main.World
import LeanVM.Guest.B1.Main.SoundVX
import LeanVM.Guest.B1.LeanPcs.MergeStatement
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.Located.ReplayUnfolds
import LeanVM.Core.Value.Bits

/-!
# The marks are small powers of `g`

On a valid execution, every mark the decoder reads is `MARK · g^k`, its low limb the address `g^k`,
with `k` below the memory's size (`mark_gpow_valid`): each slot has its writer (`Writers.onto`,
`writers_mark_gpow`), whose mark is below the table's size, itself an address of the memory
(`n_total_g`, `assert_gpow`). So the lane table answers every logarithm `marksR` takes
(`marksR_words_pow`): its fallback is never called.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Main LeanVM.Guest.B1.Digest LeanVM.Guest.Check LeanVM.Guest.Located LeanVM.Ram
open LeanVM.Protocol.Verifier
open LeanVM.Node (OpenedLeanPcsClaim)

@[expose] public section

/-- **Every slot holds its writer's mark**, `MARK` times a power of `g` below the number of slots. -/
theorem writers_mark_gpow {rd : Reader} {lxt lst lpt : E} {S : Segs} {X Y Z : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd lxt lst lpt S X Y Z sl) {s : ℕ} (hs : s < X + Y + Z) :
    ∃ k < X + Y + Z, markCell rd lxt lst lpt X Y s = markE * gen ^ k := by
  obtain ⟨m, hm, rfl⟩ := W.onto s hs
  exact ⟨S.wmark m, W.wmark_lt hm, markCell_of (W.wr m hm)⟩

/-- **The raw checks' offsets of a run**, at some claims, signatures, opening proofs and merged
hashes of its checks (`raw_slots`). -/
theorem raw_slots_of {C : CallRel} {rd : Reader} {σ : Val} (hm : MemOk rd) (MF : MainFacts C rd σ)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, RawXOut C rd args cl sig)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, RawSOut C rd args cl sig)
    {wP : List E → List OpenedLeanPcsClaim}
    (hP : ∀ slot, C fn_idx% «verify_lean_pcs_statement» [slot, tabsW σ] [] →
      LeanPcs.LeanPcsPre rd [slot, tabsW σ] → LeanPcs.LeanPcsStatementOut rd slot (wP [slot, tabsW σ]))
    {wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash}
    (hM : ∀ slot table last marks, C fn_idx% «merge_lean_pcs_statements» [slot, table, last, marks, tabsW σ] [] →
      LeanPcs.MergePre rd [slot, table, last, marks, tabsW σ] →
      LeanPcs.MergeOut rd slot table last marks (wM [slot, table, last, marks, tabsW σ]).1
        (wM [slot, table, last, marks, tabsW σ]).2) :
    ∃ wX wS rx rs rp, RawSlots rd σ wX wS wP wM rx rs rp := by
  -- a claim and a signature of each scheme, where no check runs
  have : Nonempty Node.LeanXmssClaim := ⟨.ofClaim (.replicate 5 0)⟩
  have : Nonempty Node.LeanSphincsClaim := ⟨.ofClaim (.replicate 5 0)⟩
  have : Nonempty LeanXmss.Signature := ⟨⟨.replicate _ 0⟩⟩
  have : Nonempty Sphincs.Signature := ⟨⟨.replicate _ 0⟩⟩
  choose! clX sigX hwX using hX
  choose! clS sigS hwS using hS
  obtain ⟨rx, rs, rp, hR⟩ := raw_slots (wX := fun args ↦ (clX args, sigX args))
    (wS := fun args ↦ (clS args, sigS args)) hm MF hwX hwS hP hM
  exact ⟨_, _, rx, rs, rp, hR⟩

/-- `main`'s marks: each slot's is `MARK · g^k`, `k` below the number of slots `LXS + LSS + LPS`. -/
theorem mark_gpow {C : CallRel} {rd : Reader} {σ : Val} (hm : MemOk rd)
    (hccl : child_claim_list_digest_sound_Spec) (MF : MainFacts C rd σ)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, RawXOut C rd args cl sig)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, RawSOut C rd args cl sig)
    {wP : List E → List OpenedLeanPcsClaim}
    (hP : ∀ slot, C fn_idx% «verify_lean_pcs_statement» [slot, tabsW σ] [] →
      LeanPcs.LeanPcsPre rd [slot, tabsW σ] → LeanPcs.LeanPcsStatementOut rd slot (wP [slot, tabsW σ]))
    {wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash}
    (hM : ∀ slot table last marks, C fn_idx% «merge_lean_pcs_statements» [slot, table, last, marks, tabsW σ] [] →
      LeanPcs.MergePre rd [slot, table, last, marks, tabsW σ] →
      LeanPcs.MergeOut rd slot table last marks (wM [slot, table, last, marks, tabsW σ]).1
        (wM [slot, table, last, marks, tabsW σ]).2)
    {s : ℕ} (hs : s < LXS σ + LSS σ + LPS σ) :
    ∃ k < LXS σ + LSS σ + LPS σ, markCell rd (σ (.n (val% «main» "lx_table")))
      (σ (.n (val% «main» "lean_sphincs_table"))) (σ (.n (val% «main» "pc_table")))
      (LXS σ) (LSS σ) s = markE * gen ^ k := by
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 10, KidOk C rd σ c (Kr c) := by
    choose! Kr hK using kid_rec hm hccl MF
    exact ⟨Kr, hK⟩
  obtain ⟨_, _, rx, rs, rp, hR⟩ := raw_slots_of hm MF hX hS hP hM
  exact writers_mark_gpow (writers MF hK hR) hs

/-- The table's size is below the memory's: `n_total_g` is an address of it. -/
theorem total_lt {C : CallRel} {κ : ℕ} (hκ : κ ≤ 30) {L : MemoryImage κ} {rd : Reader}
    (hrd : rd = L.read) {σ : Val} (MF : MainFacts C rd σ) : LXS σ + LSS σ + LPS σ < 2 ^ κ := by
  obtain ⟨w, hx, hr⟩ := MF.addr (val% «main» "n_total_g") (by simp)
  rw [Parameters.addressOfIndex, pow_zero, mul_one] at hr
  rw [hrd] at hr
  obtain ⟨i, hi, -⟩ := (read_some_iff (by omega) L _ _).mp hr
  have hpow : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hT := MF.total
  have he : gen ^ (LXS σ + LSS σ + LPS σ) = gen ^ i.val := by
    rw [← hT.1, eq_ofK_limb hx, hi, gen_pow_eq_ofK]
  have := gen_pow_inj (by unfold LXS LSS LPS; omega) (by omega) he
  omega

variable {input : PublicInput} {t : Execution guestProgram}

theorem memOk_valid (hv : ValidExecution guestProgram input t) : MemOk t.memory.read :=
  ⟨t.logMemorySize, hv.1.1, hv.1.2.1.trans (by decide), t.memory, rfl⟩

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

/-- **The raw signatures' checks on a valid execution**, each iteration's claim and signature. -/
theorem rawXOut_valid (hv : ValidExecution guestProgram input t) (args : List E)
    (h : Located.RLg t.memory fn_idx% «main_loop3» args []) :
    ∃ cl sig, RawXOut (Located.RLg t.memory) t.memory.read args cl sig :=
  ⟨_, _, rawXOut_ofV Sig.verify_lean_xmss_sound (Located.unfoldsV_replay Located.placesAgree hv) h⟩

theorem rawSOut_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (args : List E)
    (h : Located.RLg t.memory fn_idx% «main_loop4» args []) :
    ∃ cl sig, RawSOut (Located.RLg t.memory) t.memory.read args cl sig :=
  ⟨_, _, rawSOut_ofV Sig.verify_lean_sphincs_sound (fun _ _ _ _ _ _ _ hV hh ↦ Sig.spLayersAt_of_frames hV hh)
    (Located.unfoldsV_replay Located.placesAgree hv) (hD.layer input t hv) h⟩

/-- The claims and opening proofs of the raw leanPCS check called on `args`, off its frame. -/
noncomputable def leanPcsWitV (t : Execution guestProgram) (args : List E) : List OpenedLeanPcsClaim :=
  LeanPcs.leanPcsWitOf t.memory.read (Located.replayFrameV t.memory fn_idx% «verify_lean_pcs_statement» args [])
    (Located.replayFrameV t.memory)

/-- **A raw leanPCS statement's check on a valid execution**, at the claims and opening proofs its
frame holds. -/
theorem leanPcsOut_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (bb0 slot : E)
    (h : Located.RLg t.memory fn_idx% «verify_lean_pcs_statement» [slot, bb0] [])
    (hpre : LeanPcs.LeanPcsPre t.memory.read [slot, bb0]) :
    LeanPcs.LeanPcsStatementOut t.memory.read slot (leanPcsWitV t [slot, bb0]) :=
  leanPcsOut_ofV hD.leanPcs (memOk_valid hv) (Located.unfoldsV_replay Located.placesAgree hv)
    (Located.rlg_le_rel t.memory) h hpre

/-- The claim hashes of the merge called on `args`, off its frame. -/
noncomputable def mergeWitV (t : Execution guestProgram) (args : List E) :
    List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash :=
  LeanPcs.mergeHashesOf t.memory.read (Located.replayFrameV t.memory fn_idx% «merge_lean_pcs_statements» args [])

/-- **A merge's check on a valid execution**, at the claim hashes its frame holds. -/
theorem mergeOut_valid (hv : ValidExecution guestProgram input t) (bb0 slot table last marks : E)
    (h : Located.RLg t.memory fn_idx% «merge_lean_pcs_statements» [slot, table, last, marks, bb0] [])
    (hpre : LeanPcs.MergePre t.memory.read [slot, table, last, marks, bb0]) :
    LeanPcs.MergeOut t.memory.read slot table last marks (mergeWitV t [slot, table, last, marks, bb0]).1
      (mergeWitV t [slot, table, last, marks, bb0]).2 :=
  mergeOut_ofV LeanPcs.mergeSoundW (memOk_valid hv)
    (Located.unfoldsV_replay Located.placesAgree hv) (Located.rlg_le_rel t.memory) h hpre

/-- **`main`'s facts on a valid execution**, at its valuation (`fp = 1`, `main`'s places), on
its memory, the decoder's obligations holding. -/
theorem mainFacts_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    MainFacts (Located.RLg t.memory) t.memory.read
      (End.mainValWith t.memory.read) :=
  main_facts (unfolds_of_V (Located.unfoldsV_replay Located.placesAgree hv)) (Located.rlg_le_rel t.memory)
    (memOk_valid hv) exponent_tables_holds hD.claimList (rawXOut_valid hv) (rawSOut_valid hD hv)
    (End.mainBodyP_of hv).1

/-- **On a valid execution, every slot's mark is `MARK · g^k`, `k` below the memory's size.** -/
theorem mark_gpow_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t)
    {s : ℕ} (hs : s < lxSlots (End.mainValWith t.memory.read) +
      lsSlots (End.mainValWith t.memory.read) + pcSlots (End.mainValWith t.memory.read)) :
    ∃ k < 2 ^ t.logMemorySize, markCell t.memory.read
      (End.mainValWith t.memory.read (.n (val% «main» "lx_table")))
      (End.mainValWith t.memory.read (.n (val% «main» "lean_sphincs_table")))
      (End.mainValWith t.memory.read (.n (val% «main» "pc_table")))
      (lxSlots (End.mainValWith t.memory.read)) (lsSlots (End.mainValWith t.memory.read)) s = markE * gen ^ k := by
  have MF := mainFacts_valid hD hv
  have hT := total_lt hv.1.2.1 (L := t.memory) rfl MF
  obtain ⟨eX, eS, eP⟩ := slots_eq MF
  rw [eX, eS, eP] at hs
  rw [eX, eS]
  obtain ⟨k, hk, h⟩ := mark_gpow (memOk_valid hv) hD.childClaimList MF (rawXOut_valid hv) (rawSOut_valid hD hv)
    (wP := leanPcsWitV t) (leanPcsOut_valid hD hv _) (wM := mergeWitV t) (mergeOut_valid hv _) hs
  exact ⟨k, by omega, h⟩

omit [Compiled.Cpl.GuestChecks] in
/-- The lane table holds `g^k`, `k` below its size: `dlR`'s table branch. -/
theorem get_lanes_addressOfIndex {d : Dict} {N k : ℕ} (hd : PowsOK d tagLanes N) (hk : k < N) :
    d.get (tagKey tagLanes (laneCode (addressOfIndex k))) = k + 1 :=
  (hd _ k).mpr ⟨hk, rfl⟩

/-- **The lane table answers every logarithm `marksR` takes**, on a valid execution: each word
it logs (the slots' mark cells, `regionsR`'s counts) has the low limb `g^k`, `k` below the
memory's size. -/
theorem marksR_words_pow (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) {d : Dict} {N : ℕ}
    (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    ∀ x ∈ markWordsR cellTabs d t.memory (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lx_slots_g")))
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lean_sphincs_slots_g")))
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "pc_slots_g"))),
      ∃ k < 2 ^ t.logMemorySize, x.limb 0 = addressOfIndex k := by
  have hdR := dlR_spec hd hN hdl
  have hr := rdR_eq hd hN hκ t.memory
  intro x hx
  rw [mw_eq d t.memory, mw_eq d t.memory, mw_eq d t.memory, gLogR_eq hdR, gLogR_eq hdR, gLogR_eq hdR,
    markWordsR_eq, hr] at hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, hk, h⟩ := mark_gpow_valid hD hv (s := s) (List.mem_range.mp hs)
  exact ⟨k, hk, (congrArg (·.limb 0) h).trans (markE_limb k).1⟩

/-- **`marksR`'s logarithms take the lane table's branch**, never the fallback: on a valid
execution, the table holds each word it logs. -/
theorem marksR_words_lane (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) {d : Dict} {N : ℕ}
    (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    ∀ x ∈ markWordsR cellTabs d t.memory (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lx_slots_g")))
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lean_sphincs_slots_g")))
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "pc_slots_g"))),
      ∃ k < 2 ^ t.logMemorySize, d.get (tagKey tagLanes (laneCode (x.limb 0))) = k + 1 := by
  intro x hx
  obtain ⟨k, hk, h⟩ := marksR_words_pow hD hv hd hN hκ hdl x hx
  exact ⟨k, hk, by rw [h, get_lanes_addressOfIndex hd (by omega)]⟩

end

end LeanVM.Guest.DecodeR
