/-
  LeanVM.Guest.B1.Tables.VtC.AMain

  **`verify_tables` is complete at the `Rel` level**: on the honest memory and oracle, every
  statement holds, its loads read inside the layout, its allocations are the allocator's and it
  returns the honest words; before it, what the honest valuation's equations give between its
  ranges: the pull side's selectors, `ξ`'s powers, the GKR leaf values read, the sponge after the
  evaluations.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ADefs
public import LeanVM.Guest.B1.Tables.VtC.AOracle
public import LeanVM.Guest.B1.Tables.VtC.SLoads
public import LeanVM.Guest.B1.Tables.VtC.ZTail
public import LeanVM.Guest.B1.Tables.VtC.ZInBuf
public import LeanVM.Guest.B1.Tables.VtC.FComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.Tables.VtC.BMain
public import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Guest.B1.Tables.VtC.BBc
public import LeanVM.Guest.B1.Tables.VtC.InBuf
public import LeanVM.Guest.B1.Tables.VtC.ZSetup
public import LeanVM.Guest.B1.Tables.Vt.AsmFinal
public import LeanVM.Guest.B1.Tables.VtC.FData

/-!
# Between the ranges

`vt_pull_good`: the pull side's selectors are the push side's. `vt_xi_good`: `ξ`'s powers.
`vt_leaves_good`: the three GKR leaf values are `gkr_leaves`' words. `vt_evalFs_good`: the
sponge after the `153` evaluations is the last permutation's capacity with the last evaluation
waiting, its rate cells `σ4688`, `σ4689`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The pull side's selectors are the push side's**, honestly. -/
theorem vt_pull_good (hl : args.length = 21) : VtPullSelsH (vtσ rd w args) := by
  have g1334 := (vt_goodL (rd := rd) (w := w) hl 1236 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[57]")) (.n (val% «verify_tables» "block_eq_hi[3]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1336 := (vt_goodL (rd := rd) (w := w) hl 1238 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[58]")) (.n (val% «verify_tables» "block_eq_hi[4]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1338 := (vt_goodL (rd := rd) (w := w) hl 1240 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[59]")) (.n (val% «verify_tables» "block_eq_hi[5]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1340 := (vt_goodL (rd := rd) (w := w) hl 1242 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[60]")) (.n (val% «verify_tables» "block_eq_hi[6]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1342 := (vt_goodL (rd := rd) (w := w) hl 1244 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[61]")) (.n (val% «verify_tables» "block_eq_hi[7]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1344 := (vt_goodL (rd := rd) (w := w) hl 1246 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[62]")) (.n (val% «verify_tables» "block_eq_hi[8]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1346 := (vt_goodL (rd := rd) (w := w) hl 1248 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[63]")) (.n (val% «verify_tables» "block_eq_hi[9]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1348 := (vt_goodL (rd := rd) (w := w) hl 1250 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[64]")) (.n (val% «verify_tables» "block_eq_hi[10]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1350 := (vt_goodL (rd := rd) (w := w) hl 1252 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[65]")) (.n (val% «verify_tables» "block_eq_hi[11]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1352 := (vt_goodL (rd := rd) (w := w) hl 1254 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[66]")) (.n (val% «verify_tables» "block_eq_hi[12]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1354 := (vt_goodL (rd := rd) (w := w) hl 1256 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[67]")) (.n (val% «verify_tables» "block_eq_hi[13]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1356 := (vt_goodL (rd := rd) (w := w) hl 1258 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[68]")) (.n (val% «verify_tables» "block_eq_hi[14]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1358 := (vt_goodL (rd := rd) (w := w) hl 1260 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[69]")) (.n (val% «verify_tables» "block_eq_hi[15]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1360 := (vt_goodL (rd := rd) (w := w) hl 1262 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[70]")) (.n (val% «verify_tables» "block_eq_hi[16]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1362 := (vt_goodL (rd := rd) (w := w) hl 1264 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[71]")) (.n (val% «verify_tables» "block_eq_hi[17]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1364 := (vt_goodL (rd := rd) (w := w) hl 1266 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[72]")) (.n (val% «verify_tables» "block_eq_hi[18]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1366 := (vt_goodL (rd := rd) (w := w) hl 1268 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[73]")) (.n (val% «verify_tables» "block_eq_hi[19]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1368 := (vt_goodL (rd := rd) (w := w) hl 1270 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[74]")) (.n (val% «verify_tables» "block_eq_hi[20]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1370 := (vt_goodL (rd := rd) (w := w) hl 1272 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[75]")) (.n (val% «verify_tables» "block_eq_hi[21]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1372 := (vt_goodL (rd := rd) (w := w) hl 1274 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[76]")) (.n (val% «verify_tables» "block_eq_hi[22]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1374 := (vt_goodL (rd := rd) (w := w) hl 1276 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[77]")) (.n (val% «verify_tables» "block_eq_hi[23]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1376 := (vt_goodL (rd := rd) (w := w) hl 1278 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[78]")) (.n (val% «verify_tables» "block_eq_hi[24]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1378 := (vt_goodL (rd := rd) (w := w) hl 1280 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[79]")) (.n (val% «verify_tables» "block_eq_hi[25]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1380 := (vt_goodL (rd := rd) (w := w) hl 1282 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[80]")) (.n (val% «verify_tables» "block_eq_hi[26]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1382 := (vt_goodL (rd := rd) (w := w) hl 1284 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[81]")) (.n (val% «verify_tables» "block_eq_hi[27]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1384 := (vt_goodL (rd := rd) (w := w) hl 1286 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[82]")) (.n (val% «verify_tables» "block_eq_hi[28]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1386 := (vt_goodL (rd := rd) (w := w) hl 1288 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[83]")) (.n (val% «verify_tables» "block_eq_hi[29]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1388 := (vt_goodL (rd := rd) (w := w) hl 1290 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[84]")) (.n (val% «verify_tables» "block_eq_hi[30]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1390 := (vt_goodL (rd := rd) (w := w) hl 1292 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[85]")) (.n (val% «verify_tables» "block_eq_hi[31]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1392 := (vt_goodL (rd := rd) (w := w) hl 1294 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[86]")) (.n (val% «verify_tables» "block_eq_hi[32]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1394 := (vt_goodL (rd := rd) (w := w) hl 1296 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[87]")) (.n (val% «verify_tables» "block_eq_hi[33]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1396 := (vt_goodL (rd := rd) (w := w) hl 1298 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[88]")) (.n (val% «verify_tables» "block_eq_hi[34]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1398 := (vt_goodL (rd := rd) (w := w) hl 1300 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[89]")) (.n (val% «verify_tables» "block_eq_hi[35]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1400 := (vt_goodL (rd := rd) (w := w) hl 1302 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[90]")) (.n (val% «verify_tables» "block_eq_hi[36]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1402 := (vt_goodL (rd := rd) (w := w) hl 1304 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[91]")) (.n (val% «verify_tables» "block_eq_hi[37]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1404 := (vt_goodL (rd := rd) (w := w) hl 1306 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[92]")) (.n (val% «verify_tables» "block_eq_hi[38]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1406 := (vt_goodL (rd := rd) (w := w) hl 1308 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[93]")) (.n (val% «verify_tables» "block_eq_hi[39]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1408 := (vt_goodL (rd := rd) (w := w) hl 1310 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[94]")) (.n (val% «verify_tables» "block_eq_hi[40]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1410 := (vt_goodL (rd := rd) (w := w) hl 1312 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[95]")) (.n (val% «verify_tables» "block_eq_hi[41]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1412 := (vt_goodL (rd := rd) (w := w) hl 1314 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[96]")) (.n (val% «verify_tables» "block_eq_hi[42]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1414 := (vt_goodL (rd := rd) (w := w) hl 1316 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[97]")) (.n (val% «verify_tables» "block_eq_hi[43]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1416 := (vt_goodL (rd := rd) (w := w) hl 1318 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[98]")) (.n (val% «verify_tables» "block_eq_hi[44]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1418 := (vt_goodL (rd := rd) (w := w) hl 1320 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[99]")) (.n (val% «verify_tables» "block_eq_hi[45]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1420 := (vt_goodL (rd := rd) (w := w) hl 1322 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[100]")) (.n (val% «verify_tables» "block_eq_hi[46]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1422 := (vt_goodL (rd := rd) (w := w) hl 1324 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[101]")) (.n (val% «verify_tables» "block_eq_hi[47]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1424 := (vt_goodL (rd := rd) (w := w) hl 1326 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[102]")) (.n (val% «verify_tables» "block_eq_hi[48]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1426 := (vt_goodL (rd := rd) (w := w) hl 1328 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[103]")) (.n (val% «verify_tables» "block_eq_hi[49]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1428 := (vt_goodL (rd := rd) (w := w) hl 1330 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[104]")) (.n (val% «verify_tables» "block_eq_hi[50]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1430 := (vt_goodL (rd := rd) (w := w) hl 1332 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[105]")) (.n (val% «verify_tables» "block_eq_hi[51]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1432 := (vt_goodL (rd := rd) (w := w) hl 1334 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[106]")) (.n (val% «verify_tables» "block_eq_hi[52]")))] (by rw [vtPre_drop]; decide +kernel)).1
  have g1434 := (vt_goodL (rd := rd) (w := w) hl 1336 [.atom (.copy (.n (val% «verify_tables» "block_eq_hi[107]")) (.n (val% «verify_tables» "block_eq_hi[53]")))] (by rw [vtPre_drop]; decide +kernel)).1
  generalize vtσ rd w args = σ at g1334 g1336 g1338 g1340 g1342 g1344 g1346 g1348 g1350 g1352 g1354 g1356 g1358 g1360 g1362 g1364 g1366 g1368 g1370 g1372 g1374 g1376 g1378 g1380 g1382 g1384 g1386 g1388 g1390 g1392 g1394 g1396 g1398 g1400 g1402 g1404 g1406 g1408 g1410 g1412 g1414 g1416 g1418 g1420 g1422 g1424 g1426 g1428 g1430 g1432 g1434 ⊢
  simp only [GoodS, fixNe, Good] at g1334 g1336 g1338 g1340 g1342 g1344 g1346 g1348 g1350 g1352 g1354 g1356 g1358 g1360 g1362 g1364 g1366 g1368 g1370 g1372 g1374 g1376 g1378 g1380 g1382 g1384 g1386 g1388 g1390 g1392 g1394 g1396 g1398 g1400 g1402 g1404 g1406 g1408 g1410 g1412 g1414 g1416 g1418 g1420 g1422 g1424 g1426 g1428 g1430 g1432 g1434
  simp only [VtPullSelsH, g1334, g1336, g1338, g1340, g1342, g1344, g1346, g1348, g1350, g1352, g1354, g1356, g1358, g1360, g1362, g1364, g1366, g1368, g1370, g1372, g1374, g1376, g1378, g1380, g1382, g1384, g1386, g1388, g1390, g1392, g1394, g1396, g1398, g1400, g1402, g1404, g1406, g1408, g1410, g1412, g1414, g1416, g1418, g1420, g1422, g1424, g1426, g1428, g1430, g1432, g1434, and_self]

/-- **`ξ`'s powers**, honestly. -/
theorem vt_xi_good (hl : args.length = 21) :
    vtσ rd w args (.n (val% «verify_tables» "zc_xi_pows[0]")) = 1 ∧ vtσ rd w args (.n (val% «verify_tables» "zc_xi_pows[1]")) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ∧
      vtσ rd w args (.n (val% «verify_tables» "zc_xi_pows[2]")) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ^ 2 ∧
      vtσ rd w args (.n (val% «verify_tables» "zc_xi_pows[3]")) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ^ 3 ∧
      vtσ rd w args (.n (val% «verify_tables» "zc_xi_pows[4]")) = vtσ rd w args (.n (val% «verify_tables» "nxt[0]@3")) ^ 4 := by
  have g := vt_goodL (rd := rd) (w := w) hl 2327 [.atom (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "nxt[0]@3"))), .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "nxt[0]@3"))), .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "nxt[0]@3")))]
    (by rw [vtPre_drop]; decide +kernel)
  generalize vtσ rd w args = σ at g ⊢
  simp only [GoodL, GoodS, fixNe, Good, Nat.reduceLT, and_self, ↓reduceIte, and_true] at g
  obtain ⟨g0, g1, g2, g3, g4⟩ := g
  rw [word_one] at g0
  refine ⟨g0, ?_, ?_, ?_, ?_⟩
  · rw [g1, g0, one_mul]
  · rw [g2, g1, g0, one_mul, sq]
  · rw [g3, g2, g1, g0, one_mul]; ring
  · rw [g4, g3, g2, g1, g0, one_mul]; ring

/-- **The GKR leaf values** are read from `gkr_leaves` (`args 17`). -/
theorem vt_leaves_good (hl : args.length = 21) {leaves : List E} (hll : leaves.length = 3)
    (h : ReadsAt rd (args.getD 17 0) leaves) :
    vtσ rd w args (.n (val% «verify_tables» "s53.u0.s5#0")) = leaves.getD 0 0 ∧ vtσ rd w args (.n (val% «verify_tables» "s53.u1.s5#0")) = leaves.getD 1 0 ∧
      vtσ rd w args (.n (val% «verify_tables» "s53.u2.s5#0")) = leaves.getD 2 0 := by
  have hp : vtσ rd w args (.n (val% «verify_tables» "gkr_leaves")) = args.getD 17 0 := vt_param hl (by norm_num)
  have rd0 := vt_read (rd := rd) (w := w) hl 2183 (d := .n (val% «verify_tables» "s53.u0.s5#0")) (p := .n (val% «verify_tables» "gkr_leaves")) (off := 0)
    (by rw [vtPre_drop]; decide +kernel) (by decide)
  have rd1 := vt_read (rd := rd) (w := w) hl 2229 (d := .n (val% «verify_tables» "s53.u1.s5#0")) (p := .n (val% «verify_tables» "gkr_leaves")) (off := 1)
    (by rw [vtPre_drop]; decide +kernel) (by decide)
  have rd2 := vt_read (rd := rd) (w := w) hl 2284 (d := .n (val% «verify_tables» "s53.u2.s5#0")) (p := .n (val% «verify_tables» "gkr_leaves")) (off := 2)
    (by rw [vtPre_drop]; decide +kernel) (by decide)
  rw [hp] at rd0 rd1 rd2
  have l0 := h 0 (by omega)
  have l1 := h 1 (by omega)
  have l2 := h 2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [rd0, rdAt, l0.2, Option.getD_some, List.getD_eq_getElem _ _ (by omega)]
  · rw [rd1, rdAt, l1.2, Option.getD_some, List.getD_eq_getElem _ _ (by omega)]
  · rw [rd2, rdAt, l2.2, Option.getD_some, List.getD_eq_getElem _ _ (by omega)]

theorem vtPermCap_38 : vtPermCap 38 = [.n (val% «verify_tables» "nxt[8]@41"), .n (val% «verify_tables» "nxt[9]@41"), .n (val% «verify_tables» "nxt[10]@41"), .n (val% «verify_tables» "nxt[11]@41"), .n (val% «verify_tables» "nxt[12]@41")] := by
  decide +kernel

theorem vtEvB_152 : vtEvB 152 = 4372 := by decide +kernel

/-- **The sponge after the evaluations**, from the evaluations' sponge facts: the last
permutation's capacity and the last evaluation waiting, its rate cells `σ4688`, `σ4689`. -/
theorem vt_evalFs_good (hl : args.length = 21)
    (hF : ∀ j < 38, (⟨vtCapV (vtσ rd w args) 0, []⟩ : Fs).absorbAll
        ((vtEvs (vtσ rd w args)).take (4 * (j + 1))) dsObserve =
      ⟨vtCapV (vtσ rd w args) j,
        (((vtEvs (vtσ rd w args)).drop (4 * j)).take 4).map (·, dsObserve)⟩ ∧
      vtCapV (vtσ rd w args) (j + 1) = capOf (Fs.perm ⟨vtCapV (vtσ rd w args) j,
        (((vtEvs (vtσ rd w args)).drop (4 * j)).take 4).map (·, dsObserve)⟩)) :
    rateOf (vtEvalFs (vtσ rd w args)).pend =
        [vtσ rd w args (.n (val% «verify_tables» "rate[0]@42")), vtσ rd w args (.n (val% «verify_tables» "rate[1]@42")), 0, 0, 0, 0, 0, 0] ∧
      (vtEvalFs (vtσ rd w args)).cap = [vtσ rd w args (.n (val% «verify_tables» "nxt[8]@41")), vtσ rd w args (.n (val% «verify_tables» "nxt[9]@41")),
        vtσ rd w args (.n (val% «verify_tables» "nxt[10]@41")), vtσ rd w args (.n (val% «verify_tables» "nxt[11]@41")), vtσ rd w args (.n (val% «verify_tables» "nxt[12]@41"))] := by
  have g := vt_goodL (rd := rd) (w := w) hl 3948 [.atom (.copy (.n (val% «verify_tables» "rate[0]@42")) (.n (val% «verify_tables» "x@161"))),
    .atom (.const (.n (val% «verify_tables» "rate[1]@42")) (word 0 1))] (by rw [vtPre_drop]; decide +kernel)
  generalize vtσ rd w args = σ at g hF ⊢
  simp only [GoodL, GoodS, fixNe, Good, and_true] at g
  obtain ⟨g0, g1⟩ := g
  obtain ⟨h37, hp37⟩ := hF 37 (by norm_num)
  have hr : vtEvs σ = (List.range 152).map (fun k ↦ σ (.n (vtEvB k))) ++
      [σ (.n (vtEvB 152))] := by
    show (List.range (152 + 1)).map _ = _
    rw [List.range_succ, List.map_append, List.map_singleton]
  have ht : (vtEvs σ).take (4 * (37 + 1)) = (List.range 152).map fun k ↦ σ (.n (vtEvB k)) := by
    rw [hr, List.take_left' (by simp)]
  rw [ht] at h37
  have hE : vtEvalFs σ = ⟨vtCapV σ 38, [(σ (.n (vtEvB 152)), dsObserve)]⟩ := by
    rw [vtEvalFs, hr, fs_absorbAll_append, h37, tb_absorbAll_full' _ (by simp [vtEvs]) _
      (by simp) (by simp), ← hp37]
    rfl
  rw [hE, rateOf_eq_cells _ (by simp), vtEvB_152]
  refine ⟨?_, ?_⟩
  · simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil, Keccak.scalarCells, g0, g1]
    rfl
  · simp [vtCapV, vtPermCap_38]

end

end
end LeanVM.Guest.B1.Tables

/-!
# Assembly

`VtShape`: the deployed shapes the ranges need. `vt_rel_complete`: from the specification's
accepting run (`VtHonest.Ok`), on a memory defined below `2^14` (the rank keys' range check
against `g^8397`) holding the caller's buffers (`linL`) and the own buffers at the allocator's
positions (`ownL`), with the oracle's answers (`VtWOk`), the honest valuation satisfies every
statement of `verify_tables` (`vtS_complete`, `vtB_complete`,
`vtZ_complete`, `vtF_complete`, `vtZt_complete`),
its loads read inside the layout, and it returns the honest words. The bus sides' slot sumcheck
takes its honest rounds from the specification's run (`vt_bc_honest`, `vt_spec`).
`vt_rel_complete_vtW`: the same with the explicit oracle `vtW`.
-/

/-!
# The window's loads, inside buffers

`BufWin σ bufs p len`: the pointer `σ p` starts a run of `len` words inside one of the buffers
`bufs`. `vtF_loadsInBuf`: given such runs for `fp_w` (16 words read), the cursor (the 153
evaluations) and the challenges' products and equality prefix (`n + 1` each), every load of the
statements lands in a buffer.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The pointer `σ p` starts a run of `len` words inside one of the buffers. -/
def BufWin (σ : Val) (bufs : List (E × ℕ)) (p : V) (len : ℕ) : Prop :=
  ∃ q ∈ bufs, ∃ j : ℕ, σ p = q.1 * gen ^ j ∧ j + len ≤ q.2

theorem BufWin.inBuf {σ : Val} {bufs : List (E × ℕ)} {p : V} {len : ℕ}
    (h : BufWin σ bufs p len) {off : ℕ} (ho : off < len) : InBuf σ bufs p off := by
  obtain ⟨q, hq, j, e, hj⟩ := h
  exact ⟨q, hq, j, e, by omega⟩

/-- A run at `σ p'·g^m`, `m + 1` inside a run at `σ p'`. -/
theorem BufWin.shift {σ : Val} {bufs : List (E × ℕ)} {p p' : V} {len m : ℕ}
    (h : BufWin σ bufs p' len) (hm : m < len) (e : σ p = σ p' * gen ^ m) : InBuf σ bufs p 0 := by
  obtain ⟨q, hq, j, e', hj⟩ := h
  exact ⟨q, hq, j + m, by rw [e, e', mul_assoc, ← pow_add], by omega⟩

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The window's loads land in buffers.** -/
theorem vtF_loadsInBuf (hl : args.length = 21) {bufs : List (E × ℕ)}
    (h13 : BufWin (vtσ rd w args) bufs (.n (val% «verify_tables» "fp_w")) 16)
    (hcur : BufWin (vtσ rd w args) bufs (.n (val% «verify_tables» "cursor@5")) 153)
    {τs : ℕ → ℕ} (hkbt : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t)
    {n : ℕ} (hgn : vtσ rd w args (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n)
    (hcp : BufWin (vtσ rd w args) bufs (.n (val% «verify_tables» "zc_cprod")) (n + 1))
    (hpe : BufWin (vtσ rd w args) bufs (.n (val% «verify_tables» "zc_peq")) (n + 1)) :
    LoadsInBuf (vtσ rd w args) bufs ((vtPre.drop (pos% «verify_tables» "x@9")).take (pos% «verify_tables» "nxt[0]@42" - pos% «verify_tables» "x@9")) := by
  intro d p off hs
  rw [stmtsEqb_sound vtF_split] at hs
  rcases List.mem_append.mp hs with hs | hs
  swap
  · simp at hs
  cases hr : rdFpw (.atom (.load d p off))
  · have hf : Stmt.atom (.load d p off) ∈ vtFTags.flatMap vtFTagT := by
      rw [← stmtsEqb_sound vtF_cover]
      exact List.mem_filter.mpr ⟨hs, by simp [hr, autoB, Fwd.pureB, hintB]⟩
    obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hf
    rcases vtFTags_spec q hq with ⟨h0, hk⟩ | ⟨h1, hj⟩ | ⟨h3, ht⟩
    · obtain ⟨a, k⟩ := q
      simp only at h0 hk
      subst h0
      simp only [vtFTagT, vtEvRest, List.mem_cons, List.not_mem_nil, or_false,
        Stmt.atom.injEq, Atom.load.injEq] at hsq
      obtain ⟨-, rfl, rfl⟩ := hsq
      exact hcur.inBuf hk
    · obtain ⟨a, j⟩ := q
      simp only at h1
      subst h1
      simp [vtFTagT, vtPermT, keccakA] at hsq
    · obtain ⟨a, t⟩ := q
      simp only at h3 ht
      subst h3
      obtain ⟨e1, e3⟩ := vtF_airVals (w := w) hl hkbt hgn hτn ht
      have hfilt := stmtsEqb_sound (vtAirT_rest t ht)
      simp only [vtFTagT] at hsq
      rw [hfilt] at hsq
      simp only [vtAirRest, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
        Atom.load.injEq, reduceCtorEq, false_or] at hsq
      rcases hsq with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact hcp.shift (by omega) e1
      · exact hpe.shift (by have := hτn t ht; omega) e3
  · match p, hr with
    | .n 13, _ =>
      have hm : Stmt.atom (.load d (.n (val% «verify_tables» "fp_w")) off) ∈ vtEvL :=
        vtEvL_mem (vtF_mem hs) (fun _ _ _ h ↦ by cases h)
      have := List.all_eq_true.mp vtF_loadsBelow _ hm
      simp only at this
      have := List.all_eq_true.mp this (13, 16) (by simp)
      exact h13.inBuf (by simpa using this)

end

end
end LeanVM.Guest.B1.Tables

/-!
# The slot sumcheck, two ways

`vt_bc_sumcheck`: the guest's rounds (`bcRound` on the share's sponge) are a run of the
specification's `sumcheck _ 3`. `vt_bc_honest`: from a carried sponge, by determinism against
`bc_run`, the specification's slot point, final claim and closing sponge are the guest's.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The guest's slot rounds are the specification's sumcheck.** -/
theorem vt_bc_sumcheck (F0 : Fs) (w : List E) (hwl : w.length = 10) :
    RunsTo (sumcheck (w.getD 0 0) 3 (List.replicate busBits none))
      (F0.absorb (w.getD 0 0) dsObserve)
      ([w.getD 1 0, w.getD 2 0] ++ ([w.getD 3 0, w.getD 4 0] ++ ([w.getD 5 0, w.getD 6 0] ++
        ([w.getD 7 0, w.getD 8 0] ++ []))))
      (vtBcPoint F0 w, (vtBcR3 F0 w).2.1) ⟨(vtBcR3 F0 w).1, []⟩ := by
  have sq : ∀ s : Fs, s.squeeze.2 = ⟨s.squeeze.2.cap, []⟩ := fun s ↦ rfl
  have hR4 := runsTo_sumcheck_nil (⟨(vtBcR3 F0 w).1, []⟩ : Fs) (vtBcR3 F0 w).2.1 3
  have hR3 := vt_tail_cons (vtBcR2 F0 w).1 (w.getD 7 0) (w.getD 8 0) (vtBcR2 F0 w).2.1
    (rest := []) (ys := []) (pt := []) (fin := (vtBcR3 F0 w).2.1)
    (s2 := ⟨(vtBcR3 F0 w).1, []⟩) (by rw [sq]; exact hR4)
  have hR2 := vt_tail_cons (vtBcR1 F0 w).1 (w.getD 5 0) (w.getD 6 0) (vtBcR1 F0 w).2.1
    (by rw [sq]; exact hR3)
  have hR1 := vt_tail_cons (vtBcF F0 w).squeeze.2.cap (w.getD 3 0) (w.getD 4 0) (vtBcCl1 F0 w)
    (by rw [sq]; exact hR2)
  have hF : ((F0.absorb (w.getD 0 0) dsObserve).absorb (w.getD 1 0) dsObserve).absorbAll
      [w.getD 2 0] dsObserve = vtBcF F0 w := by
    rw [vtBcF, vt_list10 w hwl]
    simp [Fs.absorbAll]
  have hR0 := runsTo_sumcheck_cons
    (runsTo_roundPolyNone (F0.absorb (w.getD 0 0) dsObserve) (w.getD 0 0) (w.getD 1 0)
      [w.getD 2 0] 3 rfl (by decide))
    (by rw [hF, sq, ← tail_eval]; exact hR1)
  rw [hF] at hR0
  refine RunsTo.of_eq hR0 rfl rfl ?_ rfl
  simp only [vtBcPoint, vtBcR0, vtBcR1, vtBcR2, vtBcR3, bcRound]

theorem bcWs_eq {w : List E} (hwl : w.length = 10) :
    bcWs w = [w.getD 1 0, w.getD 2 0] ++ ([w.getD 3 0, w.getD 4 0] ++ ([w.getD 5 0, w.getD 6 0] ++
      ([w.getD 7 0, w.getD 8 0] ++ []))) := by
  match w, hwl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ => rfl

/-- **The specification's slot sumcheck is the guest's**: its point, final claim and closing
sponge. -/
theorem vt_bc_honest {s : Fs} (hc : ∃ sp, s.Carries sp) {w : List E} (hwl : w.length = 10) :
    bcSlots s w = vtBcPoint s w ∧ bcClaim s w = (vtBcR3 s w).2.1 ∧
      bcEnd s w = (⟨(vtBcR3 s w).1, []⟩ : Fs).absorb (w.getD 9 0) dsObserve := by
  have c1 := RunsTo.carries (runsTo_readE s (w.getD 0 0)) hc
  have h1 := bc_run (bcS0 s w) (w.getD 0 0) (bcWs_length hwl)
  have h2 := vt_bc_sumcheck s w hwl
  rw [← bcWs_eq hwl] at h2
  obtain ⟨e1, e2, -⟩ := runsTo_det h1 h2 c1 (r1 := []) (r2 := []) rfl
  simp only [Prod.mk.injEq] at e1
  refine ⟨e1.1, e1.2, ?_⟩
  unfold bcEnd
  rw [e2]

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure blockSel)
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- **The deployed shapes.** -/
structure VtShape (H : VtHonest) : Prop where
  hlm : H.lm ≤ 32
  hlmμ : H.lm ≤ H.point.length
  h19 : 19 ≤ H.point.length
  hμ33 : H.point.length < 33
  hr : H.rows.length = 6
  hτ31 : ∀ t < 6, vtHt H.rows t < 31
  hτμ : ∀ t < 6, vtHt H.rows t ≤ H.point.length
  hwl : H.weights.length = 16
  hll : H.values.length = 3
  hf : H.f.length = 5
  hfitP : ((vtSizesP H.lm (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hfitC : ((vtSizesC (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hbc : H.bc.length = 2 ^ 23

/-- The heights below `33` (`hτ31` weakened). -/
theorem VtShape.hτ33 {H : VtHonest} (hs : VtShape H) : ∀ t < 6, vtHt H.rows t < 33 :=
  fun t ht ↦ by have := hs.hτ31 t ht; omega

/-! ## Facts of the data -/

theorem vtHt_eq {rows : List ℕ} (hr : rows.length = 6) {t : ℕ} (ht : t < 6) :
    vtHt rows t = max (log2Ceil (vtRw rows t)) (tableLogFloors.getD t 0) := by
  unfold vtHt vtRw tableHeightsOf
  rw [List.getD_eq_getElem _ _ (by simp [hr, tableLogFloors]; omega)]
  simp only [List.getElem_zipWith]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [tableLogFloors]; omega)]

theorem vt_n_ge {H : VtHonest} (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) : H.τ t ≤ H.n := by
  have := (List.foldl_max_ge (tableHeightsOf H.rows) 0).2 (H.τ t) (by
    rw [vt_tableHeights_eq hr]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  exact this

theorem vt_n_ex {H : VtHonest} (hr : H.rows.length = 6) : ∃ t < 6, H.τ t = H.n := by
  rcases List.foldl_max_mem (tableHeightsOf H.rows) 0 with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := vt_n_ge hr (t := 0) (by norm_num)
    unfold VtHonest.n at this ⊢; rw [h] at this ⊢; omega
  · rw [vt_tableHeights_eq hr] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    refine ⟨t, List.mem_range.mp ht, ?_⟩
    show vtHt H.rows t = (tableHeightsOf H.rows).foldl max 0
    rw [vt_tableHeights_eq hr]; exact e

theorem vt_target_eq (H : VtHonest) (ξ T0 T1 T2 : E)
    (h0 : T0 = H.busH.totals.getD 0 0) (h1 : T1 = H.busH.totals.getD 1 0)
    (h2 : T2 = H.busH.totals.getD 2 0) (hξ : ξ = H.ξ) :
    ξ ^ 2 * T0 + ξ ^ 3 * T1 + ξ ^ 4 * T2 = H.target := by
  subst h0 h1 h2 hξ
  simp only [VtHonest.target, VtHonest.busH, vtBus, vt_nConstraints, nTrees, Nat.reduceAdd, vt_powers5,
    dot]
  simp only [List.drop_succ_cons, List.drop_zero, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.foldl_cons, List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem lists_eq_of_flatten : ∀ (l1 l2 : List (List E)), l1.length = l2.length →
    (∀ i, (l1.getD i []).length = (l2.getD i []).length) → l1.flatten = l2.flatten → l1 = l2
  | [], [], _, _, _ => rfl
  | a :: l1, b :: l2, hl, hi, hf => by
    have hab : a.length = b.length := by simpa using hi 0
    simp only [List.flatten_cons] at hf
    have ha : a = b := by
      have := congrArg (List.take a.length) hf
      rwa [List.take_left' rfl, hab, List.take_left' rfl] at this
    subst ha
    rw [lists_eq_of_flatten l1 l2 (by simpa using hl) (fun i ↦ by simpa using hi (i + 1))
      (List.append_cancel_left hf)]
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _ => absurd hl (by simp)

theorem tables_widths : ∀ t < 6, (tables.getD t default).width = vtW6.getD t 0 := by decide

theorem vt_rowsT_length {H : VtHonest} (hr : H.rows.length = 6) : H.rowsT.length = 6 := by
  have hf : H.busH.forms.length = 6 :=
    (vt_forms3_shape H.bc H.lm hr H.weights H.beta H.point (H.xs4.take 2) (H.xs4.getD 2 0)
      (H.xs4.getD 3 0) H.share (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1
  have hh : H.L.tableLogHeights.length = 6 := vt_tableHeightsOf_length hr
  have ht : tables.length = 6 := rfl
  simp only [VtHonest.rowsT, vtRows, List.length_zip, hh, hf, ht,
    LeanVM.Protocol.EndToEnd.Complete.length_tableWeights]
  rfl

theorem vt_evsT_shape {H : VtHonest} (h : H.Ok) (hr : H.rows.length = 6) :
    H.evsT.length = 6 ∧ ∀ t < 6, (H.evsT.getD t []).length = vtW6.getD t 0 := by
  have hl := h.hevl
  rw [vt_rowsT_length hr] at hl
  refine ⟨hl, fun t ht ↦ ?_⟩
  have hz : (H.rowsT[t]'(by rw [vt_rowsT_length hr]; exact ht), H.evsT[t]'(by omega)) ∈
      List.zip H.rowsT H.evsT := by
    rw [List.mem_iff_getElem]
    exact ⟨t, by simp [vt_rowsT_length hr, hl, ht], by simp⟩
  have hw := h.hevw _ hz
  simp only at hw
  have ht1 : (H.rowsT[t]'(by rw [vt_rowsT_length hr]; exact ht)).1 = tables.getD t default := by
    simp [VtHonest.rowsT, vtRows, List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show t < tables.length from ht)]
  rw [List.getD_eq_getElem _ _ (by omega), hw, ht1, tables_widths t ht]

theorem cap0_length (H : VtHonest) : H.cap0.length = 5 := by
  simp [VtHonest.cap0, Fs.squeeze, capOf]

theorem shW_length (H : VtHonest) : H.shW.length = 12 := by
  simp [VtHonest.shW]

theorem ownW_length (H : VtHonest) (B : VtBases) : (H.ownW B).length = 122 := by
  simp [VtHonest.ownW, shW_length]

theorem ownB_length (H : VtHonest) (B : VtBases) : (H.ownB B).length = 122 := by
  simp [VtHonest.ownB, VtHonest.sizes, VtHonest.shSizes, LeanVM.Guest.Memory.length_bases]

/-- The own buffers' honest words fill their allocations. -/
theorem ownW_lengths (H : VtHonest) (B : VtBases) : (H.ownW B).map List.length = H.sizes := by
  have h5 := cap0_length H
  have r : ∀ (m : ℕ) (f : ℕ → List E) (k : ℕ), (∀ i, (f i).length = k) →
      ((List.range m).map f).map List.length = List.replicate m k := fun m f k hf ↦ by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [hf]
  have hsh : H.shW.map List.length = H.shSizes := by
    simp only [VtHonest.shW, VtHonest.shSizes, List.map_flatMap, List.map_cons, List.map_nil,
      vtShEqW_length, vtShGW_length, VtHonest.μ]
  simp only [VtHonest.ownW, VtHonest.sizes, List.map_append, hsh,
    r 3 _ 34 (fun _ ↦ offBits_length _), r 51 _ 9 (fun _ ↦ offDigits_length _ _),
    r 45 _ 9 (fun _ ↦ offDigits_length _ _)]
  rw [show List.replicate 96 9 = List.replicate 51 9 ++ List.replicate 45 9 from
    (List.replicate_add 51 45 9).symm]
  simp [VtHonest.μ, vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW, vtIdxcW,
    vtIdxBufW, zcRoundsW_len h5, zcCprodW, zcRkW]
  omega

/-- Honest words padded to their allocation read their own prefix. -/
theorem tbReads_unpad {rd : Reader} {p : E} {l pad : List E} {m : ℕ} (h : ReadsAt rd p (l.take m ++ pad))
    (hl : l.length ≤ m) : ReadsAt rd p l := by
  rw [List.take_of_length_le hl] at h; exact (tbReadsAt_append.mp h).1

theorem tb_load_of {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) {k : ℕ}
    (hk : k < l.length) : LoadHolds rd p k (l.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem vtAllocVars_F : ∀ b < 3, vtAllocVars.getD (19 + b) 0 = vtFwW b + 6 := by decide
theorem vtAllocVars_P : ∀ i < 51, vtAllocVars.getD (22 + i) 0 = (vtPushSel.getD i default).2.2.1 := by
  decide
theorem vtAllocVars_C : ∀ i < 45, vtAllocVars.getD (73 + i) 0 =
    (vtCountSel.getD i default).2.2.1 := by decide
theorem vtAllocVars_Z : vtAllocVars.getD 118 0 = 2316 ∧ vtAllocVars.getD 119 0 = 2317 ∧
    vtAllocVars.getD 120 0 = 2321 ∧ vtAllocVars.getD 121 0 = 2337 := by decide
theorem vtAllocVars_Sh : ∀ t < 6, vtAllocVars.getD (4 + 2 * t) 0 = vtShV t + 11 ∧
    vtAllocVars.getD (5 + 2 * t) 0 = vtShV t + 15 := by decide

/-- A list index bound, by the lists' lengths. -/
local macro "len_omega" : tactic => `(tactic| (simp (config := { failIfUnchanged := false }) only
  [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, shW_length]; omega))

section
variable (H : VtHonest) (B : VtBases)

theorem ownW_getD_head {j : ℕ} (hj : j < 4) : (H.ownW B).getD j [] =
    [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD j [] := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by len_omega)]

theorem ownW_getD_sh {t : ℕ} (ht : t < 6) : (H.ownW B).getD (4 + 2 * t) [] = vtShEqW H.point H.τ t ∧
    (H.ownW B).getD (5 + 2 * t) [] = vtShGW H.point H.τ t := by
  have e : ∀ k < 12, (H.ownW B).getD (4 + k) [] = H.shW.getD k [] := by
    intro k hk
    unfold VtHonest.ownW
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
    simp
  rw [show 5 + 2 * t = 4 + (2 * t + 1) by omega, e _ (by omega), e _ (by omega)]
  simp only [VtHonest.shW]
  interval_cases t <;> exact ⟨rfl, rfl⟩

theorem ownW_getD_mid {k : ℕ} (hk : k < 3) : (H.ownW B).getD (16 + k) [] =
    [vtIdxcW, H.point.map (1 + ·), vtIdxBufW H.point H.lm].getD k [] := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [shW_length, show 16 + k - 4 - 12 = k by omega]

theorem ownW_getD_F {b : ℕ} (hb : b < 3) : (H.ownW B).getD (19 + b) [] = offBits (H.offP.getD b 0) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 19 + b - 4 - 12 - 3 = b by omega, hb]

theorem ownW_getD_P {i : ℕ} (hi : i < 51) : (H.ownW B).getD (22 + i) [] =
    offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 22 + i - 4 - 12 - 3 - 3 = i by omega, hi]

theorem ownW_getD_C {i : ℕ} (hi : i < 45) : (H.ownW B).getD (73 + i) [] =
    offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, shW_length, show 73 + i - 4 - 12 - 3 - 3 - 51 = i by omega, hi]

theorem ownW_getD_Z {k : ℕ} (_hk : k < 4) : (H.ownW B).getD (118 + k) [] =
    [(zcRoundsW H.cap0 H.target (ofK (addressOfIndex B.cur) * gen ^ 13 * gen) H.xsR H.n).take 245 ++
        List.replicate (245 - 7 * (H.n + 1)) 0,
      (zcCprodW H.cap0 H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.cap0 H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k
      [] := by
  unfold VtHonest.ownW
  rw [List.getD_append_right _ _ _ _ (by len_omega)]
  congr 1
  simp [shW_length]

end

theorem loadsInBuf_mono {σ : Val} {b1 b2 : List (E × ℕ)} {blk : List Stmt}
    (hsub : ∀ q ∈ b1, ∃ q' ∈ b2, q'.1 = q.1 ∧ q.2 ≤ q'.2) (h : LoadsInBuf σ b1 blk) :
    LoadsInBuf σ b2 blk := by
  intro d p off hm
  obtain ⟨q, hq, j, hp, hj⟩ := h d p off hm
  obtain ⟨q', hq', e1, e2⟩ := hsub q hq
  exact ⟨q', hq', j, by rw [e1]; exact hp, by omega⟩

theorem vt_alloc_vals {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 21) :
    ∀ x ∈ vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz, vtσ rd w args x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  cases s with
  | atom a =>
    cases a with
    | hint hk =>
      cases hk with
      | alloc d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | allocDyn d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
    | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
  | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx

theorem vt_alloc_var {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 21) {v : ℕ}
    (hv : v ∈ vtAllocVars) : vtσ rd w args (.n v) = w v := by
  have : V.n v ∈ (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.1) := by
    rw [vt_allocs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  have := vt_alloc_vals (rd := rd) (w := w) hl x hx
  rw [e] at this
  exact this

theorem word_g34 : word 17179869184 0 = gen ^ 34 := by
  rw [word_eOfNat, gen_pow_eq_ofK]
  show ofK (K.ofBits 17179869184) = ofK (Parameters.addressOfIndex 34)
  rw [show K.ofBits 17179869184 = Parameters.addressOfIndex 34 by decide +kernel]

theorem logG_gen_pow {e : ℕ} (he : e < 2 ^ 64 - 1) : LeanVM.Guest.Memory.logG (gen ^ e) = e := by
  rw [gen_pow_eq_ofK]; exact LeanVM.Guest.Memory.logG_spec he

theorem vt_evsT_flat_length {H : VtHonest} (h : H.Ok) (hr : H.rows.length = 6) :
    H.evsT.flatten.length = 153 := by
  obtain ⟨hevT6, hevTw⟩ := vt_evsT_shape h hr
  rw [List.length_flatten]
  match H.evsT, hevT6, hevTw with
  | [a, b, c, d, e, f], _, hw' =>
    have := hw' 0 (by norm_num); have := hw' 1 (by norm_num); have := hw' 2 (by norm_num)
    have := hw' 3 (by norm_num); have := hw' 4 (by norm_num); have := hw' 5 (by norm_num)
    simp_all [vtW6]

theorem forall_slice_split {P : Stmt → Prop} (a l1 l2 : ℕ)
    (h1 : ∀ s ∈ (vtPre.drop a).take l1, P s) (h2 : ∀ s ∈ (vtPre.drop (a + l1)).take l2, P s) :
    ∀ s ∈ (vtPre.drop a).take (l1 + l2), P s := forall_slice_join h1 h2

theorem forall_vtPre {P : Stmt → Prop} (h1 : ∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "block_index_mle"), P s)
    (h2 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "block_index_mle")).take (span% «verify_tables» "block_index_mle" "s57.u0.s1#1"), P s) (h3 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take (span% «verify_tables» "g_zc_n" "x@9"), P s)
    (h4 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "x@9")).take (pos% «verify_tables» "nxt[0]@42" - pos% «verify_tables» "x@9"), P s)
    (h5 : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "nxt[0]@42")).take (span% «verify_tables» "nxt[0]@42" "ret"), P s) : ∀ s ∈ vtPre, P s := by
  have hlen : vtPre.length = pos% «verify_tables» "ret" := by decide +kernel
  have h2' : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "block_index_mle")).take (span% «verify_tables» "block_index_mle" "g_zc_n"), P s := fun s hs ↦ h2 s (by
    rw [show span% «verify_tables» "block_index_mle" "s57.u0.s1#1" = span% «verify_tables» "block_index_mle" "g_zc_n" + span% «verify_tables» "g_zc_n" "s57.u0.s1#1" from rfl, List.take_add]; exact List.mem_append_left _ hs)
  have h := forall_slice_split 0 (pos% «verify_tables» "block_index_mle") (span% «verify_tables» "block_index_mle" "g_zc_n" + (span% «verify_tables» "g_zc_n" "x@9" + (span% «verify_tables» "x@9" "nxt[0]@42" + span% «verify_tables» "nxt[0]@42" "ret"))) h1
    (forall_slice_split (pos% «verify_tables» "block_index_mle") (span% «verify_tables» "block_index_mle" "g_zc_n") (span% «verify_tables» "g_zc_n" "x@9" + (span% «verify_tables» "x@9" "nxt[0]@42" + span% «verify_tables» "nxt[0]@42" "ret")) h2'
      (forall_slice_split (pos% «verify_tables» "g_zc_n") (span% «verify_tables» "g_zc_n" "x@9") (span% «verify_tables» "x@9" "nxt[0]@42" + span% «verify_tables» "nxt[0]@42" "ret") h3
        (forall_slice_split (pos% «verify_tables» "x@9") (span% «verify_tables» "x@9" "nxt[0]@42") (span% «verify_tables» "nxt[0]@42" "ret") h4 h5)))
  intro s hs
  apply h
  rw [List.drop_zero, List.take_of_length_le (by omega)]
  exact hs

set_option maxRecDepth 100000 in
theorem vt_allocSz : (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.2) =
    ([.inl 24, .inl 24, .inl 24, .inl 24] : List (ℕ ⊕ V)) ++
      ((List.range 6).flatMap fun t ↦ ([.inr (.n (vtShV t + 10)), .inr (.n (vtShV t + 14))] : List (ℕ ⊕ V))) ++
      ([.inl 34, .inr (.n (val% «verify_tables» "g_bus_mu")), .inl 153,
      .inr (.n (val% «verify_tables» "offset_bits@1~0")), .inr (.n (val% «verify_tables» "offset_bits@2~0")), .inr (.n (val% «verify_tables» "offset_bits@3~0"))] : List (ℕ ⊕ V)) ++
      List.replicate 96 (Sum.inl 9 : ℕ ⊕ V) ++ ([.inl 245, .inl 35, .inl 34, .inl 35] : List (ℕ ⊕ V)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vt_bits_consts : stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@1~0")) (word 17179869184 0))]
      ((vtPre.drop (pos% «verify_tables» "offset_bits@1~0")).take 1) = true ∧
    stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@2~0")) (word 17179869184 0))] ((vtPre.drop (pos% «verify_tables» "offset_bits@2~0")).take 1) = true ∧
    stmtsEqb [.atom (.const (.n (val% «verify_tables» "offset_bits@3~0")) (word 17179869184 0))] ((vtPre.drop (pos% «verify_tables» "offset_bits@3~0")).take 1) = true := by
  simp only [vtPre_drop]; decide +kernel

section
variable {H : VtHonest} {B : VtBases} {w : ℕ → E} {rd : Reader}

theorem vt_lin_reads (hm : MemLay rd (H.linL B ++ H.ownL B)) {q : ℕ × List E}
    (hq : q ∈ H.linL B) : ReadsAt rd (ofK (addressOfIndex q.1)) q.2 :=
  hm q (List.mem_append_left _ hq)

theorem vt_own_reads (hm : MemLay rd (H.linL B ++ H.ownL B)) (hw : VtWOk H B w) {j : ℕ}
    (hj : j < 122) : ReadsAt rd (w (vtAllocVars.getD j 0)) ((H.ownW B).getD j []) := by
  rw [hw.alloc j hj]
  have hb := ownB_length H B
  have ho := ownW_length H B
  have hmem : ((H.ownB B).getD j 0, (H.ownW B).getD j []) ∈ H.ownL B := by
    rw [VtHonest.ownL, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.mpr ⟨j, by simp [hb, ho]; omega, by simp⟩
  have := hm _ (List.mem_append_right _ hmem)
  exact this

theorem vt_own_reads' (hm : MemLay rd (H.linL B ++ H.ownL B)) (hw : VtWOk H B w) {j v : ℕ}
    (hj : j < 122) (hv : vtAllocVars.getD j 0 = v) {ws : List E} (he : (H.ownW B).getD j [] = ws) :
    ReadsAt rd (w v) ws := hv ▸ he ▸ vt_own_reads hm hw hj

end

/-- The buffers the loads read: the layout's. -/
noncomputable def VtHonest.bufs (H : VtHonest) (B : VtBases) : List (E × ℕ) :=
  (H.linL B ++ H.ownL B).map fun q ↦ (ofK (addressOfIndex q.1), q.2.length)

/-- The honest returns: the capacity, the cursor past the stream, `g^n`, the bytecode value, the
public input's challenge and the evaluations' cursor (`col_eval_words`). -/
noncomputable def VtHonest.retsH (H : VtHonest) (B : VtBases) : List E :=
  H.s3.squeeze.2.cap ++ [ofK (addressOfIndex B.cur) * gen ^ 13 * gen * gen ^ (3 * H.n) * gen ^ 153,
    gen ^ H.n, H.bv, H.rm, ofK (addressOfIndex B.cur) * gen ^ 13 * gen * gen ^ (3 * H.n)]

/-- What the calls' placement reads of the valuation: `kappa_base` and the shared lengths. -/
def VtKbSh (H : VtHonest) (σ : Val) : Prop :=
  (∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, H.lm] ++ vtTauList H.τ).getD i 0) ∧
    ∀ t < 6, σ (.n (vtShLen t)) = gen ^ (H.μ - H.τ t)

/-- One scalar waiting with the observation tag: its two rate cells, then zeros. -/
theorem rateOf_one {x a b : E} (ha : a = x) (hb : b = word 0 1) :
    rateOf [(x, dsObserve)] = [a, b, 0, 0, 0, 0, 0, 0] := by
  rw [rateOf_eq_cells _ (by simp)]
  simp only [pendCells, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.length_nil, Keccak.scalarCells, ha, hb]
  rfl

theorem take2_eq {xs : List E} (h : xs.length = 4) : xs.take 2 = [xs.getD 0 0, xs.getD 1 0] := by
  match xs, h with
  | [a, b, c, d], _ => rfl

theorem list4_eq {xs : List E} (h : xs.length = 4) :
    xs = [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0] := by
  match xs, h with
  | [a, b, c, d], _ => rfl

set_option maxRecDepth 20000 in
/-- **`verify_tables` is complete at the `Rel` level**, with `kappa_base` and the shared
lengths. -/
theorem vt_rel_completeF {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases) {w : ℕ → E}
    (hw : VtWOk H B w) {rd : Reader} (hlow : LowDefB 14 rd)
    (hm : MemLay rd (H.linL B ++ H.ownL B)) :
    ((∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd w (H.args B)) s) ∧
      LoadsInBuf (vtσ rd w (H.args B)) (H.bufs B) vtPre ∧
      (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ LeanVM.Guest.Memory.logG (vtσ rd w (H.args B) s)) = H.sizes ∧
      ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst).map (vtσ rd w (H.args B)) =
        (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ∧
      vtRets.map (vtσ rd w (H.args B)) = H.retsH B) ∧ VtKbSh H (vtσ rd w (H.args B)) := by
  obtain ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hf, hfitP, hfitC, hbc⟩ := hs
  have hτ33 : ∀ t < 6, vtHt H.rows t < 33 := fun t ht ↦ by have := hτ31 t ht; omega
  have hn34 : H.n ≤ 34 := by
    obtain ⟨t, ht, e⟩ := vt_n_ex (H := H) hr; rw [← e]; exact (hτμ t ht).trans (by omega)
  have hl : (H.args B).length = 21 := rfl
  have p : ∀ i < 21, (vtσ rd w (H.args B)) (.n i) = (H.args B).getD i 0 := fun i hi ↦ vt_param hl hi
  have hx4 := h.hx4
  have hbcW := h.hbcW
  -- the caller's buffers
  have mCur : ReadsAt rd (ofK (addressOfIndex B.cur)) H.curW :=
    vt_lin_reads (q := (B.cur, H.curW)) hm (by simp [VtHonest.linL])
  have mZeta : ReadsAt rd (ofK (addressOfIndex B.zeta)) H.point :=
    vt_lin_reads (q := (B.zeta, H.point)) hm (by simp [VtHonest.linL])
  have mDims : ReadsAt rd (ofK (addressOfIndex B.dims)) H.dimsW :=
    vt_lin_reads (q := (B.dims, H.dimsW)) hm (by simp [VtHonest.linL])
  have mRows : ReadsAt rd (ofK (addressOfIndex B.rows)) (H.rows.map eOfNat) :=
    vt_lin_reads (q := (B.rows, H.rows.map eOfNat)) hm (by simp [VtHonest.linL])
  have mSq : ReadsAt rd (ofK (addressOfIndex B.sq)) expTableWordsW :=
    vt_lin_reads (q := (B.sq, expTableWordsW)) hm (by simp [VtHonest.linL])
  have mFpw : ReadsAt rd (ofK (addressOfIndex B.fpw)) H.weights :=
    vt_lin_reads (q := (B.fpw, H.weights)) hm (by simp [VtHonest.linL])
  have mPool : ReadsAt rd (ofK (addressOfIndex B.pool)) H.poolW :=
    vt_lin_reads (q := (B.pool, H.poolW)) hm (by simp [VtHonest.linL])
  have mChi : ReadsAt rd (ofK (addressOfIndex B.chi)) H.chiW :=
    vt_lin_reads (q := (B.chi, H.chiW)) hm (by simp [VtHonest.linL])
  have mLeaves : ReadsAt rd (ofK (addressOfIndex B.leaves)) H.values :=
    vt_lin_reads (q := (B.leaves, H.values)) hm (by simp [VtHonest.linL])
  have mBcp : ReadsAt rd (ofK (addressOfIndex B.bcp)) H.slots :=
    vt_lin_reads (q := (B.bcp, H.slots)) hm (by simp [VtHonest.linL])
  -- the own buffers
  have hd := fun j (hj : j < 4) ↦ ownW_getD_head H B hj
  have hdm := fun k (hk : k < 3) ↦ ownW_getD_mid H B hk
  have o33 : ReadsAt rd (w 34) (vtGKeyW H.lm H.τ) := vt_own_reads' hm hw (j := 0) (by norm_num) rfl (hd 0 (by norm_num))
  have o34 : ReadsAt rd (w 35) (vtGSizeW H.lm H.τ) := vt_own_reads' hm hw (j := 1) (by norm_num) rfl (hd 1 (by norm_num))
  have o35 : ReadsAt rd (w 36) (vtGBaseW H.lm H.τ) := vt_own_reads' hm hw (j := 2) (by norm_num) rfl (hd 2 (by norm_num))
  have o36 : ReadsAt rd (w 37) (vtGOrdW H.lm H.τ) := vt_own_reads' hm hw (j := 3) (by norm_num) rfl (hd 3 (by norm_num))
  have o664 : ReadsAt rd (w 767) vtIdxcW := vt_own_reads' hm hw (j := 16 + 0) (by norm_num) rfl (hdm 0 (by norm_num))
  have o699 : ReadsAt rd (w 802) (H.point.map (1 + ·)) := vt_own_reads' hm hw (j := 16 + 1) (by norm_num) rfl (hdm 1 (by norm_num))
  have oSh : ∀ t < 6, ReadsAt rd (w (vtShV t + 11)) (vtShEqW H.point H.τ t) ∧
      ReadsAt rd (w (vtShV t + 15)) (vtShGW H.point H.τ t) := fun t ht ↦
    ⟨vt_own_reads' hm hw (j := 4 + 2 * t) (by omega) (vtAllocVars_Sh t ht).1 (ownW_getD_sh H B ht).1,
      vt_own_reads' hm hw (j := 5 + 2 * t) (by omega) (vtAllocVars_Sh t ht).2 (ownW_getD_sh H B ht).2⟩
  have o777 : ReadsAt rd (w 822) (vtIdxBufW H.point H.lm) := vt_own_reads' hm hw (j := 16 + 2) (by norm_num) rfl (hdm 2 (by norm_num))
  have oF : ∀ b < 3, ReadsAt rd (w (vtFwW b + 6)) (offBits (H.offP.getD b 0)) := fun b hb ↦
    vt_own_reads' hm hw (j := 19 + b) (by omega) (vtAllocVars_F b hb) (ownW_getD_F H B hb)
  have oP : ∀ i < 51, ReadsAt rd (w (vtPushSel.getD i default).2.2.1)
      (offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1)) := fun i hi ↦
    vt_own_reads' hm hw (j := 22 + i) (by omega) (vtAllocVars_P i hi) (ownW_getD_P H B hi)
  have oC : ∀ i < 45, ReadsAt rd (w (vtCountSel.getD i default).2.2.1)
      (offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1)) := fun i hi ↦
    vt_own_reads' hm hw (j := 73 + i) (by omega) (vtAllocVars_C i hi) (ownW_getD_C H B hi)
  have oZ := fun k (hk : k < 4) ↦ vt_own_reads hm hw (j := 118 + k) (by omega)
  have oR : ReadsAt rd (w 2316)
      (zcRoundsW H.cap0 H.target (ofK (addressOfIndex B.cur) * gen ^ 13 * gen) H.xsR H.n) := by
    have := oZ 0 (by norm_num)
    rw [vtAllocVars_Z.1, ownW_getD_Z H B (by norm_num)] at this
    simp only [List.getD_cons_zero] at this
    exact tbReads_unpad this (by rw [zcRoundsW_len (cap0_length H)]; omega)
  have oCp : ReadsAt rd (w 2317) (zcCprodW H.cap0 H.target H.xsR H.n) := by
    have := oZ 1 (by norm_num)
    rw [vtAllocVars_Z.2.1, ownW_getD_Z H B (by norm_num)] at this
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    exact tbReads_unpad this (by simp [zcCprodW]; omega)
  have oPe : ReadsAt rd (w 2337)
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))) := by
    have := oZ 3 (by norm_num)
    rw [vtAllocVars_Z.2.2.2, ownW_getD_Z H B (by norm_num)] at this
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    exact tbReads_unpad this (by simp; omega)
  have hrows : ∀ t < 6, LoadHolds rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "table_rows"))) t (eOfNat (vtRw H.rows t)) := by
    intro t ht
    rw [p 11 (by norm_num)]
    have := tb_load_of mRows (k := t) (by simp [hr]; omega)
    rwa [List.getD_eq_getElem _ _ (by simp [hr]; omega), List.getElem_map,
      ← List.getD_eq_getElem _ 0 (by omega)] at this
  have hrun : ∀ t < 6, RunTables rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) ((H.point.map (1 + ·)).drop (H.τ t))
      ((gSquaresList.drop (H.τ t)).take (H.point.length - H.τ t)) :=
    fun t ht ↦ vt_runTables hμ33 (oSh t ht).1 (oSh t ht).2
  have hpad : ∀ t < 6, RunPads rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) :=
    fun t ht ↦ vt_runPads hμ33 (oSh t ht).1 (oSh t ht).2
  -- statements `0 ..< block_index_mle`
  obtain ⟨sV, -, skb, s33, sP, sC, sPad, sSh, s664, s699, sSz, sSp⟩ :=
    vtS_complete (rd := rd) (w := w) (args := H.args B) hl hlow hlm H.point hμ33 H.τ (vtRw H.rows)
      (fun t ht ↦ vtHt_eq hr ht) hτ31 hτμ (by rw [p 8 (by norm_num)]; exact mZeta)
      (p 9 (by norm_num)) (by rw [p 10 (by norm_num)]; exact mDims) hrows
      (by rw [p 12 (by norm_num)]; exact vt_expTablesAt mSq) o33 o34 o35 o36 o664 o699 hrun hpad
      hw.pads hw.w700
  rw [vt_sizesP_eq] at sP
  rw [vt_sizesC_eq] at sC
  -- the slot sumcheck, honestly
  have hF0 : vtF0 (H.args B) H.xs4 = H.s1 := by
    have e : [(H.args B).getD 0 0, (H.args B).getD 1 0, (H.args B).getD 2 0, (H.args B).getD 3 0,
        (H.args B).getD 4 0] = H.f := by
      show [H.f.getD 0 0, H.f.getD 1 0, H.f.getD 2 0, H.f.getD 3 0, H.f.getD 4 0] = H.f
      match H.f, hf with
      | [a, b, c, d, e], _ => rfl
    unfold vtF0 VtHonest.s1 VtHonest.s0
    rw [e]
  have hc1 : ∃ sp, H.s1.Carries sp := by
    have := RunsTo.carries (runsTo_readN H.s0 H.xs4) h.hcar
    exact this
  obtain ⟨eSl, eCl, eEnd⟩ := vt_bc_honest hc1 hbcW
  have hreq := (vt_spec h).1
  -- statements `block_index_mle ..< s56.u0.s1#1`
  have hcurs := mCur
  rw [VtHonest.curW, tbReadsAt_append, tbReadsAt_append] at hcurs
  obtain ⟨⟨mXB, mXR⟩, mEv⟩ := hcurs
  have hpool4 : ∀ i < 4, LoadHolds rd ((H.args B).getD 15 0) i (H.xs4.getD i 0) := by
    intro i hi
    have := tb_load_of mPool (k := i) (by simp [VtHonest.poolW, VtHonest.pcW, hx4]; omega)
    rwa [VtHonest.poolW, List.append_assoc, List.getD_append _ _ _ _ (by omega)] at this
  have HB : VtBHyp rd w (H.args B) ⟨H.point, H.lm, H.rows, H.weights, H.xs4, H.bcW, H.values, H.bc⟩ :=
    { hl := hl, hlow := hlow, hml := hμ33, hlmμ := hlmμ, h19 := h19, hr := hr, hτμ := hτμ,
      hmu := rfl, hz := mZeta, hwl := hwl, hW := mFpw, hxl := hx4, hbl := hbcW, hcur := mXB,
      hpool := hpool4, hll := hll, hleaves := mLeaves,
      hpt := by rw [hF0, ← eSl]; exact mBcp,
      ekb := skb, eoP := sP, eoC := sC, eSh := sSh,
      e664 := s664, e699 := s699, eSp := sSp, hpw := sPad, hidxc := o664,
      hz1 := o699, hrun := hrun, hidxB := o777, hfitP := hfitP, hfitC := hfitC, hbitsF := oF,
      hdigP := oP, hdigC := oC, hwF := hw.hwF, hwP := hw.hwP, hwC := hw.hwC, hwI := hw.hwI,
      hw1 := hw.hw1, hw2 := hw.hw2, hw3 := hw.hw3,
      hacc := by rw [hF0, ← eCl, ← eSl]; exact hreq,
      hbc := hbc }
  obtain ⟨bV, bLd, bXs, b1840, b1905, b1892, b1897, b2442, b2488, b2543, -, -, -, -, -, -, bP, bC⟩ :=
    vtB_complete HB
  rw [hF0] at b1892
  -- values the bus fixes
  have e14 : (vtσ rd w (H.args B)) (.n (val% «verify_tables» "beta")) = H.beta := p 14 (by norm_num)
  have hXs := bXs
  rw [list4_eq hx4] at hXs
  simp only [List.cons.injEq, and_true] at hXs
  obtain ⟨e812, e816, e1302, e1316⟩ := hXs
  have eMem : [(vtσ rd w (H.args B)) (.n (val% «verify_tables» "x@1")), (vtσ rd w (H.args B)) (.n (val% «verify_tables» "x@2"))] = H.xs4.take 2 := by
    rw [e812, e816, take2_eq hx4]
  obtain ⟨eL0, eL1, eL2⟩ := vt_leaves_good (rd := rd) (w := w) hl hll
    (by show ReadsAt rd (ofK (addressOfIndex B.leaves)) H.values; exact mLeaves)
  have hzt : zTarget (vtσ rd w (H.args B)) H.ξ = H.target := by
    unfold zTarget
    refine vt_target_eq H _ _ _ _ ?_ ?_ ?_ rfl
    · rw [b2442]; simp only [VtHonest.busH, vtBus, List.getD_cons_zero, take2_eq hx4]; rfl
    · rw [b2488]; simp only [VtHonest.busH, vtBus, List.getD_cons_succ, List.getD_cons_zero,
        take2_eq hx4]; rfl
    · rw [b2543]; simp only [VtHonest.busH, vtBus, List.getD_cons_succ, List.getD_cons_zero,
        take2_eq hx4]; rfl
  -- the sponge before `ξ`
  have gC := vt_goodL (rd := rd) (w := w) (args := H.args B) hl 1641
    [.atom (.copy (.n (val% «verify_tables» "sp[0]@2")) (.n (val% «verify_tables» "bfs0@3"))), .atom (.copy (.n (val% «verify_tables» "sp[1]@2")) (.n (val% «verify_tables» "bfs1@3"))),
      .atom (.copy (.n (val% «verify_tables» "sp[2]@2")) (.n (val% «verify_tables» "bfs2@3"))), .atom (.copy (.n (val% «verify_tables» "sp[3]@2")) (.n (val% «verify_tables» "bfs3@3"))),
      .atom (.copy (.n (val% «verify_tables» "sp[4]@2")) (.n (val% «verify_tables» "bfs4@3")))] (by rw [vtPre_drop]; decide +kernel)
  have gV := vt_goodL (rd := rd) (w := w) (args := H.args B) hl 1647
    [.atom (.copy (.n (val% «verify_tables» "rate[0]@3")) (.n (val% «verify_tables» "x@8"))), .atom (.const (.n (val% «verify_tables» "rate[1]@3")) (word 0 1))]
    (by rw [vtPre_drop]; decide +kernel)
  simp only [GoodL, GoodS, fixNe, Good, and_true] at gC gV
  obtain ⟨c0, c1, c2, c3, c4⟩ := gC
  obtain ⟨v0, v1⟩ := gV
  have hSB : H.sB = ⟨(vtBcR3 H.s1 H.bcW).1, [(H.bv, dsObserve)]⟩ := by
    show bcEnd H.s1 H.bcW = _
    rw [eEnd]
    simp [Fs.absorb, rateScalars]
    rfl
  have hSr : rateOf H.sB.pend = [(vtσ rd w (H.args B)) (.n (val% «verify_tables» "rate[0]@3")), (vtσ rd w (H.args B)) (.n (val% «verify_tables» "rate[1]@3")),
      0, 0, 0, 0, 0, 0] := by
    rw [hSB]; exact rateOf_one (by rw [v0, b1905]; rfl) v1
  have hSc : H.sB.cap = [(vtσ rd w (H.args B)) (.n (val% «verify_tables» "sp[0]@2")), (vtσ rd w (H.args B)) (.n (val% «verify_tables» "sp[1]@2")),
      (vtσ rd w (H.args B)) (.n (val% «verify_tables» "sp[2]@2")), (vtσ rd w (H.args B)) (.n (val% «verify_tables» "sp[3]@2")),
      (vtσ rd w (H.args B)) (.n (val% «verify_tables» "sp[4]@2"))] := by
    rw [hSB, c0, c1, c2, c3, c4, b1892]
  -- statements `g_zc_n ..< x@9`
  have hn := vt_n_ex (H := H) hr
  have hnμ : H.n ≤ H.point.length := by
    obtain ⟨t, ht, e⟩ := hn; rw [← e]; exact hτμ t ht
  have hlow64 : ∀ i < 64, (rd (Parameters.addressOfIndex i)).isSome := fun i hi ↦ hlow i
    (by norm_num; omega)
  have hkbt : ∀ t < 6, (vtσ rd w (H.args B)) (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := by
    intro t ht
    have := skb (2 + t) (by omega)
    rw [show 26 + (2 + t) = 28 + t by omega, show 2 + t = t + 1 + 1 by omega] at this
    rw [this]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  have h1897 : (vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@4")) * gen = ofK (addressOfIndex B.cur) * gen ^ 13 * gen := by
    rw [b1897]; rfl
  have hxs : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@4")) * gen) H.xsR := by
    rw [h1897, mul_assoc, ← pow_succ]
    have := mXR
    rwa [List.length_append, hx4, hbcW] at this
  have oRk : ReadsAt rd (w 2321) (zcRkW H.cap0 H.target H.xsR H.n) := by
    have := oZ 2 (by norm_num)
    rw [vtAllocVars_Z.2.2.1, ownW_getD_Z H B (by norm_num)] at this
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    have hn34 : (zcRkW H.cap0 H.target H.xsR H.n).length ≤ 34 := by simp [zcRkW]; omega
    rw [List.take_of_length_le hn34] at this
    exact fun k hk ↦ by
      have h2 := this k (by simp; omega)
      rwa [List.getElem_append_left hk] at h2
  obtain ⟨zV, zOut⟩ := vtZ_complete (rd := rd) (w := w) hl (m := H.point.length) (n := H.n)
    (τ := H.τ) (fun t ht ↦ vt_n_ge hr ht) hn hnμ (by omega) (p 9 (by norm_num)) hkbt hlow64
    hw.w2544 (S := H.sB) hSr hSc h.hxR hxs
    (by rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt, h1897]; exact oR)
    (by rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt]; exact oCp)
    (by rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt]; exact oRk)
    (by rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt, p 16 (by norm_num)]; exact mChi)
    (zs1 := H.point.map (1 + ·)) (by rw [s699]; exact o699) (by simpa using hnμ)
    (by rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt]; exact oPe)
  obtain ⟨z2544, z2610, -, -, z2627, z2630, z2635, z2651, zRec, z2647, z2648⟩ := zOut
  rw [show H.sB.squeeze.1 = H.ξ from rfl, hzt] at zRec z2648
  change _ = (zcRec H.cap0 H.target H.xsR H.n).1 at zRec
  change _ = (zcRec H.cap0 H.target H.xsR H.n).2 at z2648
  -- statements `x@9 ..< nxt[0]@42`
  obtain ⟨hevT6, hevTw⟩ := vt_evsT_shape h hr
  have hev153 := vt_evsT_flat_length h hr
  have hevC : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "cursor@5"))) H.evsT.flatten := by
    rw [z2647, h1897, show ofK (addressOfIndex B.cur) * gen ^ 13 * gen * gen ^ (3 * H.n) =
      ofK (addressOfIndex B.cur) * gen ^ (13 + 1 + 3 * H.n) by ring]
    have : (H.xs4 ++ H.bcW ++ H.xsR).length = 13 + 1 + 3 * H.n := by
      rw [List.length_append, List.length_append, hx4, hbcW, h.hxR]
    rw [← this]; exact mEv
  have hevs : vtEvs (vtσ rd w (H.args B)) = H.evsT.flatten := by
    apply List.ext_getElem (by rw [vtEvs_length, hev153])
    intro k h1 _
    have hk : k < 153 := by simpa [vtEvs_length] using h1
    have e := (vtF_evRead hl hevC (by omega) hk).2
    simp only [vtEvs, List.getElem_map, List.getElem_range]
    rw [e, List.getD_eq_getElem _ _ (by omega)]
  have hevsT : vtEvsT (vtσ rd w (H.args B)) = H.evsT := by
    apply lists_eq_of_flatten _ _ (by rw [vtEvsT_length, hevT6]) (fun i ↦ ?_)
      (by rw [vt_evsT_flatten, hevs])
    rcases Nat.lt_or_ge i 6 with hi | hi
    · rw [hevTw i hi]; simp [vtEvsT, vtEvT]; interval_cases i <;> rfl
    · rw [List.getD_eq_default _ _ (by simp [vtEvsT]; omega),
        List.getD_eq_default _ _ (by omega)]
  have hpts : H.pts.length = H.n := by simp [VtHonest.pts]
  have hfinσ := (vt_spec h).2.1
  have z1 : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "zeta1"))) (H.point.map (1 + ·)) := by
    rw [s699]; exact o699
  obtain ⟨fV, -, -, fSp, -⟩ := vtF_complete (rd := rd) (w := w) hl H.bc hbc hr hkbt bP bC
    (vt_pull_good hl) z1 (vt_xi_good hl) hwl (by rw [p 13 (by norm_num)]; exact mFpw)
    z2544 (fun t ht ↦ vt_n_ge hr ht) hnμ hpts
    (by
      intro j hj
      rw [z2630]
      have := tb_load_of oCp (k := j) (by simp [zcCprodW]; omega)
      rw [zcCprodW, List.getD_eq_getElem _ _ (by simp; omega)] at this
      simpa [VtHonest.pts, ← List.map_take, List.take_range, min_eq_left hj] using this)
    (by
      refine ⟨H.chiW, (H.point.map (1 + ·)).take H.n, by simp [VtHonest.chiW, zcChis, zcRkW],
        by simp; omega, by rw [p 16 (by norm_num)]; exact mChi,
        tbReadsAt_take z1 _, fun j hj ↦ ?_⟩
      rw [z2651]
      have := tb_load_of oPe (k := j) (by simp; omega)
      simpa [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj] using this)
    (by
      intro i hi
      rw [p 16 (by norm_num)]
      show LoadHolds rd (ofK (addressOfIndex B.chi)) _ _
      have := tb_load_of mChi (k := H.n - 1 - i) (by simp [VtHonest.chiW, zcChis, zcRkW]; omega)
      simpa [VtHonest.chiW, zcChis, zcRkW, VtHonest.pts, List.getD_eq_getElem?_getD, List.getElem?_reverse,
        hi, show H.n - 1 - (H.n - 1 - i) = i by omega, show H.n - 1 - i < H.n by omega] using this)
    hev153 hevC
    (by
      rw [z2610, show H.sB.squeeze.1 = H.ξ from rfl, hevsT, z2648, e14, eMem, e1302, e1316, b1840,
        eL0, eL1, eL2]
      have hf' := hfinσ
      unfold VtHonest.terms VtHonest.nC at hf'
      rw [vt_nConstraints] at hf'
      exact hf')
  -- statements `nxt[0]@42 ..< ret`
  have hcv : vtCapV (vtσ rd w (H.args B)) 0 = (zcRec H.cap0 H.target H.xsR H.n).1 := by
    rw [← zRec]; simp [vtCapV, vtPermCap, List.range_succ]
  have hS3 : vtEvalFs (vtσ rd w (H.args B)) = H.s3 := by
    unfold VtHonest.s3 VtHonest.s2
    rw [vtEvalFs, hcv, hevs]
  obtain ⟨eR, eC⟩ := vt_evalFs_good (rd := rd) (w := w) hl fSp
  rw [hS3] at eR eC
  have hpc : ∀ i < 2, LoadHolds rd (ofK (addressOfIndex B.pool)) (157 + i) (H.pcW.getD i 0) := by
    intro i hi
    have := tb_load_of mPool (k := 157 + i)
      (by simp [VtHonest.poolW, VtHonest.pcW, hx4]; omega)
    rw [VtHonest.poolW, List.getD_append_right _ _ _ _ (by simp [hx4])] at this
    simp only [List.length_append, hx4, List.length_replicate] at this
    rwa [show 157 + i - (4 + 153) = i by omega] at this
  obtain ⟨tV, tOut⟩ := vtZt_complete (rd := rd) (w := w) hl (S2 := H.s3) eR eC
    (by rw [p 15 (by norm_num), p 6 (by norm_num), p 7 (by norm_num)]; exact hpc 0 (by norm_num))
    (by rw [p 15 (by norm_num), p 6 (by norm_num), p 7 (by norm_num)]; exact hpc 1 (by norm_num))
  obtain ⟨-, tCap, t5985, t5986, t5987, t5988, t5989⟩ := tOut
  -- every statement
  refine ⟨⟨forall_vtPre sV bV zV fV tV, ?_, ?_, ?_, ?_⟩, skb, sSh⟩
  rotate_left
  · -- the sizes
    have hm1 : (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) =
        ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.2)).map
          (fun y ↦ y.elim id fun s ↦ LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) := by
      rw [List.map_map]; rfl
    rw [hm1, vt_allocSz]
    obtain ⟨c1', c2', c3'⟩ := vt_bits_consts
    have hb : ∀ (v n : ℕ), stmtsEqb [.atom (.const (.n v) (word 17179869184 0))]
        ((vtPre.drop n).take 1) = true → LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) (.n v)) = 34 := by
      intro v n hc
      have g := (vt_goodL (rd := rd) (w := w) hl _ _ hc).1
      simp only [GoodS, fixNe, Good] at g
      rw [g, word_g34, logG_gen_pow (by norm_num)]
    have hsh : ((List.range 6).flatMap fun t ↦ [(Sum.inr (V.n (vtShV t + 10)) : ℕ ⊕ V),
        Sum.inr (V.n (vtShV t + 14))]).map (fun y ↦ y.elim id fun s ↦
          LeanVM.Guest.Memory.logG ((vtσ rd w (H.args B)) s)) = H.shSizes := by
      rw [List.map_flatMap, VtHonest.shSizes]
      refine List.flatMap_congr fun t ht ↦ ?_
      have ht6 := List.mem_range.mp ht
      obtain ⟨e1, e2⟩ := sSz t ht6
      have h1 := hτμ t ht6
      simp only [List.map_cons, List.map_nil, Sum.elim_inr]
      rw [e1, e2, logG_gen_pow (by omega), logG_gen_pow (by omega)]
      rfl
    simp only [List.map_append, hsh, List.map_cons, List.map_nil, List.map_replicate, Sum.elim_inl,
      Sum.elim_inr, id]
    rw [hb _ _ c1', hb _ _ c2', hb _ _ c3', p 9 (by norm_num)]
    simp only [VtHonest.args, List.getD_cons_succ, List.getD_cons_zero]
    rw [logG_gen_pow (e := H.μ) (by unfold VtHonest.μ; omega)]
    rfl
  · -- the allocations' pointers
    rw [show (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst =
      vtAllocVars.map V.n from vt_allocs]
    apply List.ext_getElem (by simp [vtAllocVars_length, ownB_length])
    intro j h1 h2
    have hj : j < 122 := by simpa [vtAllocVars_length] using h1
    simp only [List.getElem_map]
    rw [vt_alloc_var hl (List.getElem_mem _), ← List.getD_eq_getElem _ 0 (by
      simpa [vtAllocVars_length] using h1), hw.alloc j hj, List.getD_eq_getElem _ _ (by
      rw [ownB_length]; exact hj)]
  · -- the returns
    rw [VtHonest.retsH, ← tCap]
    simp only [vtRets, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [t5985, t5986, t5987, t5988, t5989, z2647, z2544, b1905, h1897]
    rfl
  · -- the loads
    have mem : ∀ q ∈ H.linL B ++ H.ownL B, (ofK (addressOfIndex q.1), q.2.length) ∈ H.bufs B :=
      fun q hq ↦ List.mem_map.mpr ⟨q, hq, rfl⟩
    have lin : ∀ q ∈ H.linL B, (ofK (addressOfIndex q.1), q.2.length) ∈ H.bufs B :=
      fun q hq ↦ mem q (List.mem_append_left _ hq)
    have own : ∀ j < 122, (w (vtAllocVars.getD j 0), ((H.ownW B).getD j []).length) ∈ H.bufs B := by
      intro j hj
      rw [hw.alloc j hj]
      refine mem ((H.ownB B).getD j 0, (H.ownW B).getD j []) (List.mem_append_right _ ?_)
      rw [VtHonest.ownL, List.getD_eq_getElem _ _ (by rw [ownB_length]; omega),
        List.getD_eq_getElem _ _ (by rw [ownW_length]; omega)]
      exact List.mem_iff_getElem.mpr ⟨j, by simp [ownB_length, ownW_length]; omega, by simp⟩
    have own' : ∀ j < 122, ∀ v, vtAllocVars.getD j 0 = v → ∀ ws, (H.ownW B).getD j [] = ws →
        (w v, ws.length) ∈ H.bufs B := fun j hj v e ws e' ↦ e ▸ e' ▸ own j hj
    have conv : ∀ {blk : List Stmt}, LoadsInBuf (vtσ rd w (H.args B)) (H.bufs B) blk →
        ∀ s ∈ blk, ∀ d p' off, s = .atom (.load d p' off) → InBuf (vtσ rd w (H.args B)) (H.bufs B) p' off :=
      fun h s hs d p' off e ↦ h d p' off (e ▸ hs)
    have lens : H.dimsW.length = 7 ∧ (H.rows.map eOfNat).length = 6 ∧
        expTableWordsW.length = 236 + 2 ^ winTabBits ∧ H.weights.length = 16 ∧
        H.poolW.length = 159 ∧ H.curW.length = 13 + 1 + 3 * H.n + 153 ∧ H.values.length = 3 ∧
        H.slots.length = 4 := by
      refine ⟨by simp [VtHonest.dimsW, vtTauList], by simp [hr], length_expTableWordsW, hwl,
        by simp [VtHonest.poolW, VtHonest.pcW, hx4],
        by rw [VtHonest.curW, List.length_append, List.length_append, List.length_append, hx4,
          hbcW, h.hxR, hev153], hll, by simp [VtHonest.slots, bcSlots, busBits]⟩
    obtain ⟨lD, lR, lS, lF, lP, lCu, lL, lB⟩ := lens
    have mD := lin (B.dims, H.dimsW) (by simp [VtHonest.linL])
    have mR := lin (B.rows, H.rows.map eOfNat) (by simp [VtHonest.linL])
    have mS := lin (B.sq, expTableWordsW) (by simp [VtHonest.linL])
    have mF := lin (B.fpw, H.weights) (by simp [VtHonest.linL])
    have mP := lin (B.pool, H.poolW) (by simp [VtHonest.linL])
    have mCu := lin (B.cur, H.curW) (by simp [VtHonest.linL])
    have mL := lin (B.leaves, H.values) (by simp [VtHonest.linL])
    have mB := lin (B.bcp, H.slots) (by simp [VtHonest.linL])
    simp only [lD, lR, lS, lF, lP, lCu, lL, lB] at mD mR mS mF mP mCu mL mB
    have hd' := fun j (hj : j < 4) ↦ ownW_getD_head H B hj
    have hdm' := fun k (hk : k < 3) ↦ ownW_getD_mid H B hk
    have gb : ∀ i < 4, ((vtσ rd w (H.args B)) (.n ((val% «verify_tables» "group_key") + i)), 24) ∈ H.bufs B := by
      intro i hi
      have e : vtAllocVars.getD i 0 = 34 + i := by interval_cases i <;> rfl
      have hlen : ((H.ownW B).getD i []).length = 24 := by
        rw [hd' i (by omega)]; interval_cases i <;> simp [vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW]
      rw [s33 i hi, ← e, ← hlen]; exact own i (by omega)
    have g664 : ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "idxc_tab")), 34) ∈ H.bufs B := by
      have := own' (16 + 0) (by norm_num) 767 rfl _ (hdm' 0 (by norm_num))
      rw [s664]; simpa [vtIdxcW] using this
    have hdimsS : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "dims_g")))
        (gen ^ H.lm :: (vtTauList H.τ).map (gen ^ ·)) := by
      rw [p 10 (by norm_num)]; exact mDims
    have hordS : ReadsAt rd ((vtσ rd w (H.args B)) (.n (val% «verify_tables» "group_order"))) (vtGOrdW H.lm H.τ) := by
      have e := s33 3 (by norm_num)
      rw [show 34 + 3 = 37 from rfl] at e
      rw [e]; exact o36
    have LS0 : LoadsInBuf (vtσ rd w (H.args B))
        (vtBufsSIdx.map fun q ↦ ((vtσ rd w (H.args B)) (.n q.1), q.2)) ((vtPre.drop 0).take (pos% «verify_tables» "block_index_mle")) :=
      vtS_loads sV (fun q hq ↦ List.mem_map_of_mem hq) hlm hτ33 hdimsS hordS
    have LS : LoadsInBuf (vtσ rd w (H.args B)) (H.bufs B) ((vtPre.drop 0).take (pos% «verify_tables» "block_index_mle")) := by
      refine loadsInBuf_mono (fun q hq ↦ ?_) LS0
      simp only [vtBufsSIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, mD, by simp only [p 10 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mR, by simp only [p 11 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mS, by simp only [p 12 (by norm_num)]; rfl, Nat.le_add_right 236 _⟩
      · exact ⟨_, gb 0 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 1 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 2 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, gb 3 (by norm_num), rfl, le_rfl⟩
      · exact ⟨_, g664, rfl, le_rfl⟩
    have LB : LoadsInBuf (vtσ rd w (H.args B)) (H.bufs B) ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take (span% «verify_tables» "block_index_mle" "s57.u0.s1#1")) := by
      refine loadsInBuf_mono (fun q hq ↦ ?_) bLd
      simp only [vtBufsB, vtBufsBIdx, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, mCu, by simp only [p 5 (by norm_num)]; rfl, by simp only; omega⟩
      · exact ⟨_, mF, by simp only [p 13 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mP, by simp only [p 15 (by norm_num)]; rfl, by simp only; omega⟩
      · refine ⟨_, own' (16 + 2) (by norm_num) 822 rfl _ (hdm' 2 (by norm_num)), ?_,
          by simp [vtIdxBufW]⟩
        simp only [vt_alloc_var hl (v := 822) (by unfold vtAllocVars; simp)]
      · exact ⟨_, mL, by simp only [p 17 (by norm_num)]; rfl, le_rfl⟩
      · exact ⟨_, mB, by simp only [p 19 (by norm_num)]; rfl, le_rfl⟩
    have mR108 : (w 2316, 245) ∈ H.bufs B := by
      have := own' 118 (by norm_num) _ vtAllocVars_Z.1 _ (ownW_getD_Z H B (k := 0) (by norm_num))
      have e : min 245 (7 * (H.n + 1)) + (245 - 7 * (H.n + 1)) = 245 := by omega
      simpa [zcRoundsW_len (cap0_length H), List.length_take, e] using this
    have mR109 : (w 2317, 35) ∈ H.bufs B := by
      have := own' 119 (by norm_num) _ vtAllocVars_Z.2.1 _ (ownW_getD_Z H B (k := 1) (by norm_num))
      have e : min 35 (H.n + 1) + (34 - H.n) = 35 := by omega
      simpa [zcCprodW, List.length_take, e] using this
    have mR110 : (w 2321, 34) ∈ H.bufs B := by
      have := own' 120 (by norm_num) _ vtAllocVars_Z.2.2.1 _ (ownW_getD_Z H B (k := 2) (by norm_num))
      have e : min 34 H.n + (34 - H.n) = 34 := by omega
      simpa [zcRkW, List.length_take, e] using this
    have mR111 : (w 2337, 35) ∈ H.bufs B := by
      have := own' 121 (by norm_num) _ vtAllocVars_Z.2.2.2 _ (ownW_getD_Z H B (k := 3) (by norm_num))
      have e : min 35 (H.n + 1) + (34 - H.n) = 35 := by omega
      simpa [List.length_take, e] using this
    have LZ := vtZ_inBuf (rd := rd) hl hw.w2544 hn34 (bufs := H.bufs B) mR108 mR109
    have LF := vtF_loadsInBuf (rd := rd) (w := w) hl (bufs := H.bufs B)
      ⟨_, mF, 0, by rw [p 13 (by norm_num), pow_zero, mul_one]; rfl, by omega⟩
      ⟨_, mCu, 13 + 1 + 3 * H.n, by
        rw [z2647, h1897]; ring, by omega⟩
      hkbt z2544 (fun t ht ↦ vt_n_ge hr ht)
      ⟨_, mR109, 0, by rw [z2630]; simp, by omega⟩ ⟨_, mR111, 0, by rw [z2651]; simp, by omega⟩
    have LT := vtZt_inBuf (rd := rd) (w := w) (args := H.args B) (bufs := H.bufs B)
      (by rw [p 15 (by norm_num)]; exact mP)
    intro d p' off hs
    exact forall_vtPre (P := fun s ↦ ∀ d p' off, s = .atom (.load d p' off) →
      InBuf (vtσ rd w (H.args B)) (H.bufs B) p' off) (conv LS) (conv LB) (conv LZ) (conv LF)
      (conv LT) _ hs d p' off rfl

/-- **`verify_tables` is complete at the `Rel` level.** -/
theorem vt_rel_complete {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases) {w : ℕ → E}
    (hw : VtWOk H B w) {rd : Reader} (hlow : LowDefB 14 rd)
    (hm : MemLay rd (H.linL B ++ H.ownL B)) :
    (∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd w (H.args B)) s) ∧
      LoadsInBuf (vtσ rd w (H.args B)) (H.bufs B) vtPre ∧
      (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ LeanVM.Guest.Memory.logG (vtσ rd w (H.args B) s)) = H.sizes ∧
      ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst).map (vtσ rd w (H.args B)) =
        (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ∧
      vtRets.map (vtσ rd w (H.args B)) = H.retsH B :=
  (vt_rel_completeF h hs B hw hlow hm).1

/-- **`vt_rel_complete` with the explicit oracle** `vtW`. -/
theorem vt_rel_complete_vtW {H : VtHonest} (h : H.Ok) (hs : VtShape H) (B : VtBases)
    {rd : Reader} (hlow : LowDefB 14 rd) (hm : MemLay rd (H.linL B ++ H.ownL B)) :
    (∀ s ∈ vtPre, VSH (coreProgram.Rel rd) rd (vtσ rd (vtW H B) (H.args B)) s) ∧
      LoadsInBuf (vtσ rd (vtW H B) (H.args B)) (H.bufs B) vtPre ∧
      (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦
        LeanVM.Guest.Memory.logG (vtσ rd (vtW H B) (H.args B) s)) = H.sizes ∧
      ((vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst).map
        (vtσ rd (vtW H B) (H.args B)) = (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ∧
      vtRets.map (vtσ rd (vtW H B) (H.args B)) = H.retsH B :=
  vt_rel_complete h hs B (vtW_ok H B) hlow hm

end
end LeanVM.Guest.B1.Tables
