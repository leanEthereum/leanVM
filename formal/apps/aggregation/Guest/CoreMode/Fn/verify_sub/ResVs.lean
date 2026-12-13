/-
  Guest.CoreMode.Fn.verify_sub.ResVs

  `verify_sub`'s values at its honest frames.
-/

module

public import Guest.CoreMode.Fn.verify_sub.Front
import Guest.CoreMode.Fam.MonoChain
import Guest.CoreMode.Fam.RefAll
import Guest.EndExecW
import Guest.Functions.VerifySub.Lanes
import Guest.Functions.VerifySub.Sound
import Guest.Functions.VerifySub.SoundOf
import Guest.Functions.KeccakGkr.Lib
import Guest.ValRef
import Guest.Data.ValNames.verify_sub
public import Guest.Data.NameStrings
public import Guest.CoreMode.Fam.RefDefs
public import Guest.Functions.Common.Basic
import Guest.EndExecDefs
import Guest.Functions.VerifySub.Body
import Clean.Circuit.Basic

/-!
# `verify_sub`'s values

`vs_valsI`: at an honest instance of `verify_sub`, on the table reader, its front
(`Functions.VerifySub.vs_front`), its point-copy loop and its calls of `keccak_claims` and `verify_keccak` give the
tables' log-heights, the stack's log, the bus depth, the table sumcheck's depth, the cursors past the bus's GKR
walk, the tables' segment and `verify_keccak`, with room for what each next reads, and `verify_tables`'
precondition at its call.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core
  LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters
open LeanVM.Protocol.KeccakHash Common.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-- **`verify_sub`'s values at an honest instance**: the tables' log-heights `hs` in `dims_g`, the memory's log `lm`,
the stack's log `sl`, the bus depth `d`, the table sumcheck's depth `n`, the cursors `cursor@2..4` (`verify_tables`',
`verify_keccak`'s, past `verify_keccak`) at `gG ≤ gT ≤ gK` words into the stream, with room past `cursor@2` for
`verify_tables`, past `cursor@3` for `verify_keccak` and past `cursor@4` for `208` words, and `verify_tables`'
precondition at its call. -/
structure VsVals (r : Ref) (σ : Core.Val) : Type where
  hs : List ℕ
  lm : ℕ
  sl : ℕ
  d : ℕ
  n : ℕ
  gG : ℕ
  gT : ℕ
  gK : ℕ
  hsL : hs.length = 6
  hs31 : ∀ h ∈ hs, h < 31
  hτ9 : 9 ≤ hs.getD 5 0
  hτ24 : hs.getD 5 0 ≤ 24
  hlm1 : 1 ≤ lm
  hlm30 : lm ≤ 30
  hdims : ReadsAt r.img.read (σ (.n (val% «verify_sub» "dims_g"))) (gen ^ lm :: hs.map (gen ^ ·))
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
  hc4 : σ (.n (val% «verify_sub» "cursor@4")) = σ (.n (val% «verify_sub» "stream")) * gen ^ gK
  hGT : gG ≤ gT
  hTK : gT ≤ gK
  hroomT : gG + 114 + Tables.nColEvals ≤ 8192
  hroomK : gT + vkWords (hs.getD 5 0) ≤ 8192
  hroom : gK + 208 ≤ 8192
  hTP : ∃ pi lm w p v, Tables.TablesPre pi lm w p v r.img.read ([605, 606, 0, 1, 266, 265, 71, 26, 4, 388, 589, 6,
    608, 609, 607, 646, 644, 25].map fun i ↦ σ (.n i))

end

public section

variable {r : Ref}

/-- **`verify_sub`'s values at an honest instance.** -/
theorem vs_valsI (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T) {σ : Core.Val}
    {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node fn_idx% «verify_sub» σ bufs kids) :
    Nonempty (VsVals r σ) := by
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv VerifySub.find_vs
  rw [VerifySub.vs_body] at hb
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨hexp, hwin, -⟩ := carryQ_all hr I hI _ σ bufs kids hIt _ VerifySub.find_vs
    (fn_idx% «verify_sub», 4, .tab) (by decide) rfl (.n 4) (by rw [VerifySub.vs_params]; rfl)
  have hκw := VerifySub.winTab_kappa (κ := r.κ) (by omega) r.img hwin
  have hcs := VerifySub.vsCallees_of (bytecode := List.replicate (2 ^ 23) 0) List.length_replicate
    (by omega) hκw r.img r.img.read rfl
  obtain ⟨⟨F⟩, -⟩ := VerifySub.vs_front (by omega) r.img rfl
    (fun _ _ _ h ↦ Res.KidRel.rel h) List.length_replicate hcs.cp hcs.bg hcs.vt hexp hwin hb
  generalize (List.replicate (2 ^ 23) 0 : List K) = bc at F hcs
  -- the words of the bus's GKR walk and of the tables' segment
  obtain ⟨sp, hsp⟩ := front_carried F
  obtain ⟨hlG, -⟩ := runsTo_reads (reads_gkrPhase _) F.hG hsp
  have hhl : ∀ h ∈ (Tables.layoutOf bc F.logMem F.rowsN).tableLogHeights, h ≤ 30 :=
    fun h hh ↦ by have := F.hh31 h hh; omega
  obtain ⟨hlT, -⟩ := runsTo_reads (reads_tablesSeg _
    (fun w p v ↦ Child.reads_claimedBytecodeValue _ w p v) _ hhl _ _ _ _ _) F.hT
    (sp := ⟨F.S3, [], none⟩) ⟨rfl, rfl, rfl⟩
  -- the tables' context
  obtain ⟨chis, hbpR, hgmu, hchi, hgzc, hle, -, hcol, hpts⟩ := F.hctx
  have hbusL : F.bus.point.length = VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN) :=
    Value.gen_pow_inj (by have := VerifySub.mem_size_le (by omega) r.img hbpR; omega)
      (by have := F.hdep34; omega) (hgmu.symm.trans F.h265)
  -- the virtual columns' claims
  have hall := VerifySub.allRet_tablesSeg (claimedBytecodeValue ⟨F.bus.bytecodePoint, σ (.n 650)⟩)
    (VerifySub.layoutOf_ok bc F.logMem F.hrowsL) F.pi F.weights (σ (.n 589)) F.r.2.1 F.r.2.2
  obtain ⟨row, hvirt⟩ := VerifySub.RunsTo.allRet F.hT (sp := ⟨F.S3, [], none⟩) ⟨rfl, rfl, rfl⟩ hall
  have hpts' : ∀ j (p : List E), (F.claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled →
        p.length = Tables.claimLowDim F.logMem (Tables.tableHeightsOf F.rowsN) j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length) :=
    fun j p hp ↦ ⟨(hpts j p hp).1, (hpts j p hp).2.2.1⟩
  obtain ⟨-, -, hwords⟩ := VerifySub.lanes_facts hvirt F.hcl hcol hpts' F.hcew
  set τ := (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 with hτdef
  have hτc : τ ≤ chis.length := by
    have h106 : 106 < (F.claims.map (·.point)).length := by
      rw [List.length_map, F.hcl]; decide
    obtain ⟨hl, -, ht, -⟩ := hpts 106 _ (List.getElem?_eq_getElem h106)
    have e1 := hl (by decide)
    rw [show (Tables.layoutOf bc F.logMem F.rowsN).logMemory = F.logMem from rfl,
      show (Tables.layoutOf bc F.logMem F.rowsN).tableLogHeights =
        Tables.tableHeightsOf F.rowsN from rfl, VerifySub.claimLowDim_lane] at e1
    have e2 := congrArg List.length (ht (by decide) (by decide))
    rw [List.length_take] at e2
    omega
  have hτ9 : 9 ≤ τ := VerifySub.tau_ge F.hrowsL
  have hτ28 : τ ≤ 28 := by have := F.hτ24; omega
  -- the point-copy loop: the table's point, cut to `τ`, at `rho`
  have hrho : ReadsAt r.img.read (σ (.n 656)) (chis.take τ) := by
    have hne : σ (.n 658) ≠ 0 := by
      rw [F.h658, F.h653]; exact VerifySub.vs_one_add_gpow_ne (by omega) (by omega)
    have hc := Res.KidRel.rel (F.hloop hne)
    simp only [List.map_cons, List.map_nil, F.h659, F.h653] at hc
    exact VerifySub.rho_reads hτc hchi (VerifySub.rho_loop (by omega) (by omega) hc)
  -- `keccak_claims`, then `verify_keccak`
  have hK := hcs.kc _ _ (Res.KidRel.rel F.hkcc)
  simp only [List.map_cons, List.map_nil] at hK
  obtain ⟨cs, es, S5, t5, hcsL, hesL, hwts, -, ht5, hretC⟩ :=
    hK F.S4 F.ht647.ptrOf (VerifySub.vsOuts F.claims) (VerifySub.vsIns F.claims) (by simp) (by simp)
      (by rw [F.h662]; exact hwords)
  simp only [List.cons.injEq, and_true] at hretC
  obtain ⟨e663, -, -⟩ := hretC
  obtain ⟨hcsR, hesR⟩ := VerifySub.readsAt_append.1 hwts
  have hV := hcs.vk _ _ (Res.KidRel.rel F.hvkc)
  simp only [List.map_cons, List.map_nil] at hV
  obtain ⟨xsK, _, _, _, _, -, hrunK, -, -, -, -, -, -, hretK⟩ :=
    hV S5 (by rw [e663]; exact ht5) (by rw [F.h667]; exact winTabs_of_expWinTab hwin)
      τ (chis.take τ) cs es hτ9 hτ28 F.h653 (by rw [List.length_take]; omega) hrho hcsL hcsR hesL
      (by rw [← hcsL]; exact hesR)
  simp only [List.cons.injEq, and_true] at hretK
  obtain ⟨-, e669⟩ := hretK
  obtain ⟨hlK, -⟩ := runsTo_reads (Child.reads_verifyKeccak _ _ _ _
    (by rw [List.length_take]; omega) (by omega)) hrunK (sp := ⟨S5, [], none⟩) ⟨rfl, rfl, rfl⟩
  -- the room
  have hgk := Child.gkrReads_le (VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN))
    (by have := F.hdep34; omega)
  have hroomK := vk_room F.hdep34 hlG hlT (τ := τ) (by show _ ≤ 28; omega)
  have hroomT : 13 + (2 + Child.gkrReadsBound) + 114 + Tables.nColEvals ≤ 8192 := by decide +kernel
  have hroom : 13 + (2 + Child.gkrReadsBound) + (busRestReads + Child.tableReads) + Child.keccakReads 27 30 +
      208 ≤ 8192 := by decide +kernel
  have e378 : σ (.n 378) = σ (.n 25) * gen ^ 13 := by
    rw [F.h378, F.h374, mul_assoc, ← pow_add]
  refine ⟨{
    hs := Tables.tableHeightsOf F.rowsN, lm := F.logMem,
    sl := (Tables.layoutOf bc F.logMem F.rowsN).stackLog,
    d := VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN), n := chis.length,
    gG := 13 + F.xsG.length, gT := 13 + F.xsG.length + F.xsT.length,
    gK := 13 + F.xsG.length + F.xsT.length + xsK.length,
    hsL := VerifySub.tableHeights_length F.hrowsL, hs31 := F.hh31, hτ9 := hτ9, hτ24 := F.hτ24,
    hlm1 := F.hm1, hlm30 := F.hm30,
    hdims := F.hdims, hτg := F.h653, hsl20 := F.hst20, hsl30 := F.hst30, hsize := F.h290,
    hgmv := F.h288, hd20 := F.hdep20, hd34 := F.hdep34, hmu := F.h265, hτn := hτc,
    hnd := by rw [← hbusL]; exact hle,
    hzc := hgzc,
    hc2 := ?_, hc3 := ?_, hc4 := ?_,
    hGT := by omega, hTK := by omega,
    hroomT := by omega, hroomK := by
      show 13 + F.xsG.length + F.xsT.length + vkWords τ ≤ 8192
      omega, hroom := by omega,
    hTP := ⟨_, _, _, _, _, F.hTP⟩ }⟩
  · show σ (.n 606) = σ (.n 25) * _
    rw [F.h606, e378, mul_assoc, ← pow_add]
  · show σ (.n 648) = σ (.n 25) * _
    rw [F.h648, F.h606, e378]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]
  · show σ (.n 669) = σ (.n 25) * _
    rw [e669, F.h648, F.h606, e378]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]

end

end LeanVM.Guest.EndExec
