/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.ResVs

  `verify_sub`'s values at its honest frames.
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_sub.Front
public import LeanVM.Guest.CoreMode.Fn.verify_sub.Fam
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.B1.VerifySub.Sound
import LeanVM.Guest.B1.VerifySub.SoundOf
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakClaims.Weights
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.VerifySub.Body
import Clean.Circuit.Basic
import LeanVM.Guest.LitRef

/-!
# `verify_sub`'s values

`vs_valsI`: at an honest instance of `verify_sub`, on the table reader, its front
(`B1.VerifySub.vs_front`), its point-copy loop and its calls of `keccak_claims` and `verify_keccak` give the
tables' log-heights, the stack's log, the bus depth, the table sumcheck's depth, the cursors past the bus's GKR
walk, the tables' segment and `verify_keccak`, with room for what each next reads, and `verify_tables`'
precondition at its call.
-/

namespace LeanVM.Guest.EndExec

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_sub`'s values at an honest instance**: the tables' log-heights `hs` in `dims_g`, the memory's log `lm`,
the stack's log `sl`, the bus depth `d`, the table sumcheck's depth `n`, the cursors `cursor@1..3` (`verify_tables`',
`verify_keccak`'s, past `verify_keccak`) at `gG ≤ gT ≤ gK` words into the stream, with room past `cursor@1` for
`verify_tables`, past `cursor@2` for `verify_keccak` and past `cursor@3` for `vsCursRoom` words, and `verify_tables`'
precondition at its call. -/
structure VsVals (r : PRef) (σ : Core.Val) : Type where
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
  hτ25 : hs.getD 5 0 ≤ 25
  hlm1 : 1 ≤ lm
  hlm30 : lm ≤ 30
  hdims : ReadsAt r.img.read (σ (.n v% "dims_g")) (gen ^ lm :: hs.map (gen ^ ·))
  hτg : σ (.n v% "tau_keccak_g") = gen ^ hs.getD 5 0
  hsl20 : 20 ≤ sl
  hsl32 : sl ≤ 32
  hsize : σ (.n v% "size_sel") = gen ^ (sl - 20)
  hgmv : σ (.n v% "gmv") = gen ^ sl
  hd20 : 20 ≤ d
  hd34 : d < 34
  hmu : σ (.n v% "g_bus_mu") = gen ^ d
  hτn : hs.getD 5 0 ≤ n
  hnd : n ≤ d
  hzc : σ (.n v% "g_zc_n") = gen ^ n
  hc2 : σ (.n v% "cursor@1") = σ (.n v% "stream") * gen ^ gG
  hc3 : σ (.n v% "cursor@2") = σ (.n v% "stream") * gen ^ gT
  hc4 : σ (.n v% "cursor@3") = σ (.n v% "stream") * gen ^ gK
  hGT : gG ≤ gT
  hTK : gT ≤ gK
  hroomT : gG + 115 + Tables.nColEvals ≤ 4096
  hroomK : gT + vkWords (hs.getD 5 0) ≤ 4096
  hroom : gK + CoreMode.vsCursRoom ≤ 4096
  hTP : ∃ pi lm w p v, Tables.TablesPre pi lm w p v r.img.read
      ([v% "fs0@2", v% "cursor@1", v% "pi_0", v% "pi_1", v% "zeta", v% "g_bus_mu", v% "dims_g", v% "table_rows",
      v% "g_squares", v% "fp_w", v% "beta", v% "claim_pool", v% "chi", v% "idx_tab", v% "gkr_leaves", v% "stream"].map
      fun i ↦ σ (.n i))

end

public section

variable {r : PRef}

/-- **`verify_sub`'s values at an honest instance.** -/
theorem vs_valsI (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Core.Val}
    {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node fn_idx% «verify_sub» σ bufs kids) :
    Nonempty (VsVals r σ) := by
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid hr.fs_pos hv VerifySub.find_vs
  rw [VerifySub.vs_body] at hb
  have hκ : r.κ ≤ 28 := hr.log28
  obtain ⟨hexp, hwin, -⟩ := carryQ_all hr I hI _ σ bufs kids hIt _ VerifySub.find_vs
    (fn_idx% «verify_sub», 4, .tab) (by decide) rfl (.n v% "g_squares") (by rw [VerifySub.vs_params]; rfl)
  have hcs := VerifySub.vsCallees_of (bytecode := List.replicate (2 ^ 23) 0) List.length_replicate
    (by omega) r.img r.img.read rfl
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
      (by have := F.hdep34; omega) (hgmu.symm.trans F.h316)
  -- the virtual columns' claims
  have hall := VerifySub.allRet_tablesSeg (claimedBytecodeValue ⟨F.bus.bytecodePoint, σ (.n v% "bc_value")⟩)
    (VerifySub.layoutOf_ok bc F.logMem F.hrowsL) F.pi F.slots (σ (.n v% "beta")) F.r.2.1 F.r.2.2
  obtain ⟨row, hvirt⟩ := VerifySub.RunsTo.allRet F.hT (sp := ⟨F.S3, [], none⟩) ⟨rfl, rfl, rfl⟩ hall
  have hpts' : ∀ j (p : List E), (F.claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled →
        p.length = Tables.claimLowDim F.logMem (Tables.tableHeightsOf F.rowsN) j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length) :=
    fun j p hp ↦ ⟨(hpts j p hp).1, (hpts j p hp).2.2⟩
  obtain ⟨-, -, hwords⟩ := VerifySub.lanes_facts hvirt F.hcl hcol hpts' F.hcew
  set τ := (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 with hτdef
  have hτc : τ ≤ chis.length := by
    have hlane : lit% Tables.virtAt < (F.claims.map (·.point)).length := by
      rw [List.length_map, F.hcl]; decide
    obtain ⟨hl, -, ht⟩ := hpts lit% Tables.virtAt _ (List.getElem?_eq_getElem hlane)
    have e1 := hl (by decide)
    rw [show (Tables.layoutOf bc F.logMem F.rowsN).logMemory = F.logMem from rfl,
      show (Tables.layoutOf bc F.logMem F.rowsN).tableLogHeights =
        Tables.tableHeightsOf F.rowsN from rfl, VerifySub.claimLowDim_lane] at e1
    have e2 := congrArg List.length (ht (by decide) (by decide))
    rw [List.length_take] at e2
    omega
  have hτ9 : 9 ≤ τ := VerifySub.tau_ge F.hrowsL
  have hτ28 : τ ≤ 28 := by have := F.hτ25; omega
  -- the point-copy loop: the table's point, cut to `τ`, at `rho`
  have hrho : ReadsAt r.img.read (σ (.n v% "rho")) (chis.take τ) := by
    have hne : σ (.n v% "s63#1") ≠ 0 := by
      rw [F.h576, F.h571]; exact VerifySub.vs_one_add_gpow_ne (by omega) (by omega)
    have hc := Res.KidRel.rel (F.hloop hne)
    simp only [List.map_cons, List.map_nil, F.h577, F.h571] at hc
    exact VerifySub.rho_reads hτc hchi (VerifySub.rho_loop (by omega) (by omega) hc)
  -- `keccak_claims`, then `verify_keccak`
  have hK := hcs.kc _ _ (Res.KidRel.rel F.hkcc)
  simp only [List.map_cons, List.map_nil] at hK
  obtain ⟨cs, es, hcs', hes', hwts, -⟩ :=
    hK (VerifySub.vsOuts F.claims) (VerifySub.vsIns F.claims) (by simp) (by simp)
      (by rw [F.h580]; exact hwords)
  have hcsL : cs.length = keccakOutputWords := by
    rw [hcs', List.length_take, VerifySub.kcPowers_length]; decide +kernel
  have hesL : es.length = keccakInputWords := by
    rw [hes', List.length_drop, VerifySub.kcPowers_length]; decide +kernel
  obtain ⟨hcsR, hesR⟩ := readsAt_append.1 hwts
  have hV := hcs.vk _ _ (Res.KidRel.rel F.hvkc)
  simp only [List.map_cons, List.map_nil] at hV
  obtain ⟨xsK, _, _, _, _, -, hrunK, -, -, -, -, -, -, hretK⟩ :=
    hV F.S4 F.ht565.ptrOf τ (chis.take τ) cs es hτ9 hτ28 F.h571 (by rw [List.length_take]; omega) hrho
      hcsL hcsR hesL (by rw [← hcsL]; exact hesR)
  simp only [List.cons.injEq, and_true] at hretK
  obtain ⟨-, e585, -⟩ := hretK
  obtain ⟨hlK, -⟩ := runsTo_reads (Child.reads_verifyKeccak _ _ _ _
    (by rw [List.length_take]; omega) (by omega)) hrunK (sp := ⟨F.S4, [], none⟩) ⟨rfl, rfl, rfl⟩
  -- the room
  have hgk := Child.gkrReads_le (VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN))
    (by have := F.hdep34; omega)
  have hroomK := vk_room F.hdep34 hlG hlT (τ := τ) (by show _ ≤ 28; omega)
  have hroomT : 11 + (2 + Child.gkrReadsBound) + 115 + Tables.nColEvals ≤ 4096 := by decide +kernel
  have hroom : 11 + (2 + Child.gkrReadsBound) + (busRestReads + Child.tableReads) + Child.keccakReads 27 30 +
      CoreMode.vsCursRoom ≤ 4096 := by decide +kernel
  refine ⟨{
    hs := Tables.tableHeightsOf F.rowsN, lm := F.logMem,
    sl := (Tables.layoutOf bc F.logMem F.rowsN).stackLog,
    d := VerifySub.busDepth (Tables.layoutOf bc F.logMem F.rowsN), n := chis.length,
    gG := 11 + F.xsG.length, gT := 11 + F.xsG.length + F.xsT.length,
    gK := 11 + F.xsG.length + F.xsT.length + xsK.length,
    hsL := VerifySub.tableHeights_length F.hrowsL, hs31 := F.hh31, hτ9 := hτ9, hτ25 := F.hτ25,
    hlm1 := F.hm1, hlm30 := F.hm30,
    hdims := F.hdims, hτg := F.h571, hsl20 := F.hst20, hsl32 := F.hst32, hsize := F.h341,
    hgmv := F.h339, hd20 := F.hdep20, hd34 := F.hdep34, hmu := F.h316, hτn := hτc,
    hnd := by rw [← hbusL]; exact hle,
    hzc := hgzc,
    hc2 := ?_, hc3 := ?_, hc4 := ?_,
    hGT := by omega, hTK := by omega,
    hroomT := by omega, hroomK := by
      show 11 + F.xsG.length + F.xsT.length + vkWords τ ≤ 4096
      omega, hroom := by omega,
    hTP := ⟨_, _, _, _, _, F.hTP⟩ }⟩
  · show σ (.n v% "cursor@1") = σ (.n v% "stream") * _
    rw [F.h525, F.h523, mul_assoc, ← pow_add]
  · show σ (.n v% "cursor@2") = σ (.n v% "stream") * _
    rw [F.h566, F.h525, F.h523]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]
  · show σ (.n v% "cursor@3") = σ (.n v% "stream") * _
    rw [e585, F.h566, F.h525, F.h523]
    simp only [mul_assoc, ← pow_add, Nat.add_assoc]

end

end LeanVM.Guest.EndExec
