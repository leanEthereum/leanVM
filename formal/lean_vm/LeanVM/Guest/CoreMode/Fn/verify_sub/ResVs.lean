/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.ResVs

  `verify_sub`'s values at its honest frames.
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_sub.Front
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.B1.VerifySub.Sound
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.VerifySub.Body
import Clean.Circuit.Basic

/-!
# `verify_sub`'s values

`vs_valsI`: at an honest instance of `verify_sub`, on the table reader, its front
(`B1.VerifySub.vs_front`) and its calls of `verify_shift` and `verify_keccak` give the tables'
log-heights, the stack's log, the bus depth, the table sumcheck's depth, the cursors past the bus's
GKR walk, the tables' segment, the shift sumcheck and `verify_keccak`, with room for what each next
reads, and `verify_tables`' precondition at its call.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_sub`'s values at an honest instance**: the tables' log-heights `hs` in `dims_g`, the stack's log
`sl`, the bus depth `d`, the table sumcheck's depth `n`, the cursors `cursor@2..5` at `gG ≤ gT ≤ gS ≤ gK` words
into the stream, with room past `cursor@2` for `verify_tables`, past `cursor@4` for `verify_keccak` and past
`cursor@5` for `208` words, and `verify_tables`' precondition at its call. -/
structure VsVals (r : Ref) (σ : Core.Val) : Type where
  hs : List ℕ
  lm : ℕ
  sl : ℕ
  d : ℕ
  n : ℕ
  gG : ℕ
  gT : ℕ
  gS : ℕ
  gK : ℕ
  hsL : hs.length = 6
  hs31 : ∀ h ∈ hs, h < 31
  hτ9 : 9 ≤ hs.getD 5 0
  hτ24 : hs.getD 5 0 ≤ 24
  hdims : ReadsAt r.rdT (σ (.n (val% «verify_sub» "dims_g"))) (gen ^ lm :: hs.map (gen ^ ·))
  hτg : σ (.n (val% «verify_sub» "tau_keccak_g")) = gen ^ hs.getD 5 0
  hsl20 : 20 ≤ sl
  hsl30 : sl ≤ 30
  hsize : σ (.n (val% «verify_sub» "size_sel")) = gen ^ (sl - 20)
  hgmv : σ (.n (val% «verify_sub» "gmv")) = gen ^ sl
  hd20 : 20 ≤ d
  hd34 : d < 34
  hmu : σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ d
  hτn : hs.getD 5 0 ≤ n
  hnd : n ≤ d
  hzc : σ (.n (val% «verify_sub» "g_zc_n")) = gen ^ n
  hc2 : σ (.n (val% «verify_sub» "cursor@2")) = σ (.n (val% «verify_sub» "stream")) * gen ^ gG
  hc3 : σ (.n (val% «verify_sub» "cursor@3")) = σ (.n (val% «verify_sub» "stream")) * gen ^ gT
  hc4 : σ (.n (val% «verify_sub» "cursor@4")) = σ (.n (val% «verify_sub» "stream")) * gen ^ gS
  hc5 : σ (.n (val% «verify_sub» "cursor@5")) = σ (.n (val% «verify_sub» "stream")) * gen ^ gK
  hGT : gG ≤ gT
  hTS : gT ≤ gS
  hSK : gS ≤ gK
  hroomT : gG + 114 + Tables.nColEvals ≤ 8192
  hroomK : gS + vkWords (hs.getD 5 0) ≤ 8192
  hroom : gK + 208 ≤ 8192
  hTP : ∃ pi lm w p v, Tables.TablesPre pi lm w p v r.rdT ([341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344,
    345, 343, 382, 380, 13].map fun i ↦ σ (.n i))

end

public section

variable {r : Ref}

/-- **`verify_sub`'s values at an honest instance.** -/
theorem vs_valsI (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {σ : Core.Val}
    {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node fn_idx% «verify_sub» σ bufs kids) :
    Nonempty (VsVals r σ) := by
  obtain ⟨args, rets, hv⟩ := hr.instValidT hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv VerifySub.find_vs
  rw [VerifySub.vs_body] at hb
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨hexp, hwin, -⟩ := carryQ_all hr I hI _ σ bufs kids hIt _ VerifySub.find_vs
    (fn_idx% «verify_sub», 4, .tab) (by decide) rfl (.n 4) (by rw [VerifySub.vs_params]; rfl)
  have hκw := VerifySub.winTab_kappa (κ := r.κ) (by omega) r.img hwin
  have hcs := VerifySub.vsCallees_of (bytecode := List.replicate (2 ^ 23) 0) List.length_replicate
    (by omega) hκw r.img r.rdT rfl
  obtain ⟨⟨F⟩, -⟩ := VerifySub.vs_front r.rdT_free r.rdT_rows (by omega) r.img rfl
    (fun _ _ _ h ↦ Res.KidRel.rel h) List.length_replicate hcs.cp hcs.bg hcs.vt hexp hwin hb
  generalize (List.replicate (2 ^ 23) 0 : List K) = bc at F hcs
  -- the words before each cursor
  obtain ⟨sp, hsp⟩ := front_carried F
  obtain ⟨hlG, sp', hsp'⟩ := runsTo_reads (reads_gkrPhase _) F.hG hsp
  have hhl : ∀ h ∈ (Tables.layoutOf bc F.logMem F.rowsN).tableLogHeights, h ≤ 30 :=
    fun h hh ↦ by have := F.hh31 h hh; omega
  obtain ⟨hlT, -⟩ := runsTo_reads (reads_tablesSeg _
    (fun w p v ↦ Child.reads_claimedBytecodeValue _ w p v) _ hhl _ _ _ _ _) F.hT hsp'
  -- the tables' context
  have hctx := F.hctx
  obtain ⟨chis, hbpR, hgmu, hchi, hgzc, hle, -, hcol, hpts⟩ := hctx
  have hbusL : F.bus.point.length = VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN) :=
    Value.gen_pow_inj (by have := VerifySub.mem_size_le (by omega) r.img hbpR; omega)
      (by have := F.hdep34; omega) (hgmu.symm.trans F.h192)
  -- the virtual columns' claims
  have hall := VerifySub.allRet_tablesSeg (claimedBytecodeValue ⟨F.bus.bytecodePoint, σ (.n 386)⟩)
    (VerifySub.layoutOf_ok bc F.logMem F.hrowsL) F.pi F.weights (σ (.n 336)) F.r.2.1 F.r.2.2
  obtain ⟨row, hvirt⟩ := VerifySub.RunsTo.allRet F.hT (sp := ⟨F.S3, [], none⟩) ⟨rfl, rfl, rfl⟩ hall
  have hpts' : ∀ j (p : List E), ((Tables.sentClaims F.claims).map (·.point))[j]? = some p →
      (j < Tables.nPooled →
        p.length = Tables.claimLowDim F.logMem (Tables.tableHeightsOf F.rowsN) j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length) :=
    fun j p hp ↦ ⟨(hpts j p hp).1, (hpts j p hp).2.2.1⟩
  obtain ⟨-, -, hlR⟩ := VerifySub.lanes_facts hvirt F.hcl hcol hpts' F.hcew
  have hτc : (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 ≤ chis.length := by
    have h106 : 106 < ((Tables.sentClaims F.claims).map (·.point)).length := by
      rw [List.length_map, F.hcl]; decide
    obtain ⟨hl, -, ht, -⟩ := hpts 106 _ (List.getElem?_eq_getElem h106)
    have e1 := hl (by decide)
    rw [show (Tables.layoutOf bc F.logMem F.rowsN).logMemory = F.logMem from rfl,
      show (Tables.layoutOf bc F.logMem F.rowsN).tableLogHeights =
        Tables.tableHeightsOf F.rowsN from rfl, VerifySub.claimLowDim_lane] at e1
    have e2 := congrArg List.length (ht (by decide) (by decide))
    rw [List.length_take] at e2
    omega
  have hτ9 : 9 ≤ (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 := VerifySub.tau_ge F.hrowsL
  have hτ28 : (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 ≤ 28 := by have := F.hτ24; omega
  -- `verify_shift`
  have hS := hcs.sh _ _ (Res.KidRel.rel F.hshc)
  simp only [List.map_cons, List.map_nil] at hS
  obtain ⟨xsS, ptS, cs, ins, X, I', t5, s5, -, hrunS, hpend5, ht5, hrho, hptL, hwts, hcsL, hinsL,
      hretS⟩ :=
    hS r.rdT_free r.rdT_rows F.S4 F.ht383 _ chis (VerifySub.vsOuts F.claims) (VerifySub.vsIns F.claims)
      (VerifySub.vsPrevs F.claims) (by omega) hτ28 F.h389 hτc hchi (by simp) (by simp) (by simp)
      (by rw [F.h395]; exact hlR)
  simp only [List.cons.injEq, and_true] at hretS
  obtain ⟨e398, e399, e400, -⟩ := hretS
  have hchl : (chis.take ((Tables.tableHeightsOf F.rowsN).getD opKeccak 0)).length ≤ 30 := by
    rw [List.length_take]; omega
  obtain ⟨hlS, sp5, hsp5⟩ := runsTo_reads (Child.reads_verifyShift _ _ _ _ hchl) hrunS
    (sp := ⟨F.S4, [], none⟩) ⟨rfl, rfl, rfl⟩
  -- `verify_keccak`
  obtain ⟨hcsR, hinsR⟩ := VerifySub.readsAt_append.1 hwts
  have hK := hcs.vk _ _ (Res.KidRel.rel F.hvkc)
  simp only [List.map_cons, List.map_nil] at hK
  obtain ⟨xsK, ptK, slK, t6, s6, -, hrunK, -, -, -, -, -, -, hretK⟩ :=
    hK r.rdT_free r.rdT_rows s5.state (by rw [e398]; exact ht5)
      (by rw [F.h403]; exact winTabs_of_expWinTab hwin)
      _ ptS cs ins hτ9 hτ28 F.h389 (le_of_eq hptL.symm) hrho hcsL hcsR hinsL
      (by rw [← hcsL]; exact hinsR)
  simp only [List.cons.injEq, and_true] at hretK
  obtain ⟨-, e405⟩ := hretK
  have hs5 : (⟨s5.state, [(σ (.n 400), dsObserve)]⟩ : Fs) = s5 := by rw [e400, ← hpend5]
  rw [hs5] at hrunK
  obtain ⟨hlK, -⟩ := runsTo_reads (Child.reads_verifyKeccak _ _ _ _
    (by rw [List.length_take]; omega) (by omega)) hrunK hsp5
  -- the room
  have hgk := Child.gkrReads_le (VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN))
    (by have := F.hdep34; omega)
  have hroomK := vk_room F.hdep34 hlG hlT hlS (τ := (Tables.tableHeightsOf F.rowsN).getD opKeccak 0)
    (by show _ ≤ 28; omega)
  have hroomT : 13 + (2 + Child.gkrReadsBound) + 114 + Tables.nColEvals ≤ 8192 := by decide +kernel
  have hroom : 13 + (2 + Child.gkrReadsBound) + (busRestReads + Child.tableReads) + Child.shiftReads 30 +
      Child.keccakReads 27 30 + 208 ≤ 8192 := by decide +kernel
  have e280 : σ (.n 280) = σ (.n 13) * gen ^ 13 := by
    rw [F.h280, F.h276, mul_assoc, ← pow_add]
  refine ⟨{
    hs := Tables.tableHeightsOf F.rowsN, lm := F.logMem,
    sl := (Tables.layoutOf bc F.logMem F.rowsN).stackLog,
    d := VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN), n := chis.length,
    gG := 13 + F.xsG.length, gT := 13 + F.xsG.length + F.xsT.length,
    gS := 13 + F.xsG.length + F.xsT.length + xsS.length,
    gK := 13 + F.xsG.length + F.xsT.length + xsS.length + xsK.length,
    hsL := VerifySub.tableHeights_length F.hrowsL, hs31 := F.hh31, hτ9 := hτ9, hτ24 := F.hτ24,
    hdims := F.hdims, hτg := F.h389, hsl20 := F.hst20, hsl30 := F.hst30, hsize := F.h207,
    hgmv := F.h205, hd20 := F.hdep20, hd34 := F.hdep34, hmu := F.h192, hτn := hτc,
    hnd := by rw [← hbusL]; exact hle,
    hzc := hgzc,
    hc2 := ?_, hc3 := ?_, hc4 := ?_, hc5 := ?_,
    hGT := by omega, hTS := by omega, hSK := by omega,
    hroomT := by omega, hroomK := by
      show 13 + F.xsG.length + F.xsT.length + xsS.length +
        vkWords ((Tables.tableHeightsOf F.rowsN).getD opKeccak 0) ≤ 8192
      omega, hroom := by omega,
    hTP := F.hTP }⟩
  · show σ (.n 342) = σ (.n 13) * _
    rw [F.h342, e280, mul_assoc, ← pow_add]
  · show σ (.n 384) = σ (.n 13) * _
    rw [F.h384, F.h342, e280]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]
  · show σ (.n 399) = σ (.n 13) * _
    rw [e399, F.h384, F.h342, e280]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]
  · show σ (.n 405) = σ (.n 13) * _
    rw [e405, e399, F.h384, F.h342, e280]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]

end

end LeanVM.Guest.EndExec
