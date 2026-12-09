/-
  LeanVM.Guest.B1.Tables.Vt.BcShare

  `verify_tables`' bytecode share: the slot sumcheck's four rounds, the bytecode's value, and the
  final check against `fp_w` folded at the rounds' challenges.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.B1.Fs.TailRound
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Protocol.EndToEnd.Complete.BusShare
public import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Value.FieldBits

/-!
# The bytecode share

After the framework's four words, the share `S` and the first round's `c0`, `c2` ride the stream
(`vt_fresh`); the first round's challenge is squeezed after them, its claim
`c0 + r (S + (1 + r) c2)` computed in place, and the three other rounds are `opening_tail_round`
calls. Each challenge is stored in `bc_point`. The bytecode's value is then read, and the last
claim checked against `fp_w` folded at the four challenges (`multilinearEval`) times the value.

`vt_bc`: on a table's reader, from the token `fs0` naming `S0`, `bytecodeShare` reads `S`, `c0`,
`c2`, the three rounds' six words and the value, and returns the share, the point and the value,
leaving the value waiting on the state the last round's token names.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (multilinearEval_eq_dot)

@[expose] public section

/-- A plain round of `sumcheck _ 3` from the state `S`, nothing waiting, then the rounds after it. -/
theorem vt_tail_cons (S : KeccakState) (c0 c2 claim : E) {rest : List (Option E)} {ys pt : List E}
    {fin : E} {s2 : Fs}
    (h2 : RunsTo (sumcheck (c0 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 *
        (claim + (1 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1) * c2)) 3 rest)
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2 ys (pt, fin) s2) :
    RunsTo (sumcheck claim 3 (none :: rest)) ⟨S, []⟩ ([c0, c2] ++ ys)
      (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 :: pt, fin) s2 := by
  rw [tail_eval] at h2
  exact runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl (by decide)) h2

/-- A list of length `16` is its sixteen entries. -/
theorem vt_list16 (w : List E) (hw : w.length = 16) :
    w = (List.range 16).map fun i ↦ w.getD i 0 := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- The slot sumcheck's challenges, as `bc_point` holds them. -/
def vtBcSlots (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "nxt[0]@2")), σ (.n (val% «verify_tables» "bc_r@1")), σ (.n (val% «verify_tables» "bc_r@2")), σ (.n (val% «verify_tables» "bc_r@3"))]

/-- **The bytecode share**, on a table's reader from the token `fs0` naming `S0`. -/
theorem vt_bc {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtH rd σ) {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) (low : List E) {S0 : KeccakState}
    (ht : rd.TokenOf (σ (.n (val% «verify_tables» "fs0"))) S0) :
    ∃ (ys : List E) (S4 : KeccakState), ys.length = 6 ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7) (ys ++ [σ (.n (val% «verify_tables» "x@8"))]) ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "bc_point"))) (vtBcSlots σ) ∧
      σ (.n (val% «verify_tables» "cursor@4")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 * gen ^ 6 ∧
      rd.TokenOf (σ (.n (val% «verify_tables» "bfs0@3"))) S4 ∧
      FsPackOk σ (.n (val% «verify_tables» "x@8")) ((val% «verify_tables» "x@8") + 1) dsObserve ∧
      RunsTo (bytecodeShare weights low)
        ((⟨S0, []⟩ : Fs).absorbAll [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4"))] dsObserve)
        ([σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7"))] ++ ys ++ [σ (.n (val% «verify_tables» "x@8"))])
        (σ (.n (val% «verify_tables» "x@5")), low ++ vtBcSlots σ, σ (.n (val% «verify_tables» "x@8")))
        ((⟨S4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@8"))) dsObserve) := by
  obtain ⟨-, hr0, ht1, d6, d7, d8⟩ := vt_fresh hf hrows h ht
  have s0 := h.atomAt 1343 (.load (.n (val% «verify_tables» "nxt[0]@2")) (.n (val% «verify_tables» "bc_point")) 0) (by decide +kernel)
  have c1 := h.atomAt 1344 (.const (.n (val% «verify_tables» "bc_claim@1~0")) (word 1 0)) (by decide +kernel)
  have c2 := h.atomAt 1345 (.add (.n (val% «verify_tables» "bc_claim@1~1")) (.n (val% «verify_tables» "bc_claim@1~0")) (.n (val% «verify_tables» "nxt[0]@2"))) (by decide +kernel)
  have c3 := h.atomAt 1346 (.mul (.n (val% «verify_tables» "bc_claim@1~2")) (.n (val% «verify_tables» "bc_claim@1~1")) (.n (val% «verify_tables» "bc_msg[2]"))) (by decide +kernel)
  have c4 := h.atomAt 1347 (.add (.n (val% «verify_tables» "bc_claim@1~3")) (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "bc_claim@1~2"))) (by decide +kernel)
  have c5 := h.atomAt 1348 (.mul (.n (val% «verify_tables» "bc_claim@1~4")) (.n (val% «verify_tables» "nxt[0]@2")) (.n (val% «verify_tables» "bc_claim@1~3"))) (by decide +kernel)
  have c6 := h.atomAt 1349 (.add (.n (val% «verify_tables» "bc_claim@1")) (.n (val% «verify_tables» "bc_msg[1]")) (.n (val% «verify_tables» "bc_claim@1~4"))) (by decide +kernel)
  have c7 := h.atomAt 1350 (.const (.n (val% «verify_tables» "bfs0@1~4")) (word 128 0)) (by decide +kernel)
  have c8 := h.atomAt 1351 (.mul (.n (val% «verify_tables» "bfs0@1~5")) (.n (val% «verify_tables» "cursor@1")) (.n (val% «verify_tables» "bfs0@1~4"))) (by decide +kernel)
  have k1 := h.callAt 1352 fn_idx% «opening_tail_round» [.n (val% «verify_tables» "nxt[2]@2"), .n (val% «verify_tables» "bfs0@1~5"), .n (val% «verify_tables» "bc_claim@1"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")] (by decide +kernel)
  have s1 := h.atomAt 1353 (.load (.n (val% «verify_tables» "bc_r@1")) (.n (val% «verify_tables» "bc_point")) 1) (by decide +kernel)
  have k2 := h.callAt 1354 fn_idx% «opening_tail_round» [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")] (by decide +kernel)
  have s2 := h.atomAt 1355 (.load (.n (val% «verify_tables» "bc_r@2")) (.n (val% «verify_tables» "bc_point")) 2) (by decide +kernel)
  have k3 := h.callAt 1356 fn_idx% «opening_tail_round» [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")] (by decide +kernel)
  have s3 := h.atomAt 1357 (.load (.n (val% «verify_tables» "bc_r@3")) (.n (val% «verify_tables» "bc_point")) 3) (by decide +kernel)
  have a1361 := h.atomAt 1361 (.load (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "bc_point")) 0) (by decide +kernel)
  have a1362 := h.atomAt 1362 (.load (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "fp_w")) 0) (by decide +kernel)
  have a1363 := h.atomAt 1363 (.load (.n (val% «verify_tables» "s42.u0.s1#0")) (.n (val% «verify_tables» "fp_w")) 1) (by decide +kernel)
  have a1364 := h.atomAt 1364 (.add (.n (val% «verify_tables» "s42.u0.s1#1")) (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "s42.u0.s1#0"))) (by decide +kernel)
  have a1365 := h.atomAt 1365 (.mul (.n (val% «verify_tables» "s42.u0.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u0.s1#1"))) (by decide +kernel)
  have a1366 := h.atomAt 1366 (.add (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "s42.u0.s1#2"))) (by decide +kernel)
  have a1367 := h.atomAt 1367 (.load (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "fp_w")) 2) (by decide +kernel)
  have a1368 := h.atomAt 1368 (.load (.n (val% «verify_tables» "s42.u1.s1#0")) (.n (val% «verify_tables» "fp_w")) 3) (by decide +kernel)
  have a1369 := h.atomAt 1369 (.add (.n (val% «verify_tables» "s42.u1.s1#1")) (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "s42.u1.s1#0"))) (by decide +kernel)
  have a1370 := h.atomAt 1370 (.mul (.n (val% «verify_tables» "s42.u1.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u1.s1#1"))) (by decide +kernel)
  have a1371 := h.atomAt 1371 (.add (.n (val% «verify_tables» "w_fold[1]")) (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "s42.u1.s1#2"))) (by decide +kernel)
  have a1372 := h.atomAt 1372 (.load (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "fp_w")) 4) (by decide +kernel)
  have a1373 := h.atomAt 1373 (.load (.n (val% «verify_tables» "s42.u2.s1#0")) (.n (val% «verify_tables» "fp_w")) 5) (by decide +kernel)
  have a1374 := h.atomAt 1374 (.add (.n (val% «verify_tables» "s42.u2.s1#1")) (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "s42.u2.s1#0"))) (by decide +kernel)
  have a1375 := h.atomAt 1375 (.mul (.n (val% «verify_tables» "s42.u2.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u2.s1#1"))) (by decide +kernel)
  have a1376 := h.atomAt 1376 (.add (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "s42.u2.s1#2"))) (by decide +kernel)
  have a1377 := h.atomAt 1377 (.load (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "fp_w")) 6) (by decide +kernel)
  have a1378 := h.atomAt 1378 (.load (.n (val% «verify_tables» "s42.u3.s1#0")) (.n (val% «verify_tables» "fp_w")) 7) (by decide +kernel)
  have a1379 := h.atomAt 1379 (.add (.n (val% «verify_tables» "s42.u3.s1#1")) (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "s42.u3.s1#0"))) (by decide +kernel)
  have a1380 := h.atomAt 1380 (.mul (.n (val% «verify_tables» "s42.u3.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u3.s1#1"))) (by decide +kernel)
  have a1381 := h.atomAt 1381 (.add (.n (val% «verify_tables» "w_fold[3]")) (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "s42.u3.s1#2"))) (by decide +kernel)
  have a1382 := h.atomAt 1382 (.load (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "fp_w")) 8) (by decide +kernel)
  have a1383 := h.atomAt 1383 (.load (.n (val% «verify_tables» "s42.u4.s1#0")) (.n (val% «verify_tables» "fp_w")) 9) (by decide +kernel)
  have a1384 := h.atomAt 1384 (.add (.n (val% «verify_tables» "s42.u4.s1#1")) (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "s42.u4.s1#0"))) (by decide +kernel)
  have a1385 := h.atomAt 1385 (.mul (.n (val% «verify_tables» "s42.u4.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u4.s1#1"))) (by decide +kernel)
  have a1386 := h.atomAt 1386 (.add (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "s42.u4.s1#2"))) (by decide +kernel)
  have a1387 := h.atomAt 1387 (.load (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "fp_w")) 10) (by decide +kernel)
  have a1388 := h.atomAt 1388 (.load (.n (val% «verify_tables» "s42.u5.s1#0")) (.n (val% «verify_tables» "fp_w")) 11) (by decide +kernel)
  have a1389 := h.atomAt 1389 (.add (.n (val% «verify_tables» "s42.u5.s1#1")) (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "s42.u5.s1#0"))) (by decide +kernel)
  have a1390 := h.atomAt 1390 (.mul (.n (val% «verify_tables» "s42.u5.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u5.s1#1"))) (by decide +kernel)
  have a1391 := h.atomAt 1391 (.add (.n (val% «verify_tables» "w_fold[5]")) (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "s42.u5.s1#2"))) (by decide +kernel)
  have a1392 := h.atomAt 1392 (.load (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "fp_w")) 12) (by decide +kernel)
  have a1393 := h.atomAt 1393 (.load (.n (val% «verify_tables» "s42.u6.s1#0")) (.n (val% «verify_tables» "fp_w")) 13) (by decide +kernel)
  have a1394 := h.atomAt 1394 (.add (.n (val% «verify_tables» "s42.u6.s1#1")) (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "s42.u6.s1#0"))) (by decide +kernel)
  have a1395 := h.atomAt 1395 (.mul (.n (val% «verify_tables» "s42.u6.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u6.s1#1"))) (by decide +kernel)
  have a1396 := h.atomAt 1396 (.add (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "s42.u6.s1#2"))) (by decide +kernel)
  have a1397 := h.atomAt 1397 (.load (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "fp_w")) 14) (by decide +kernel)
  have a1398 := h.atomAt 1398 (.load (.n (val% «verify_tables» "s42.u7.s1#0")) (.n (val% «verify_tables» "fp_w")) 15) (by decide +kernel)
  have a1399 := h.atomAt 1399 (.add (.n (val% «verify_tables» "s42.u7.s1#1")) (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "s42.u7.s1#0"))) (by decide +kernel)
  have a1400 := h.atomAt 1400 (.mul (.n (val% «verify_tables» "s42.u7.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s42.u7.s1#1"))) (by decide +kernel)
  have a1401 := h.atomAt 1401 (.add (.n (val% «verify_tables» "w_fold[7]")) (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "s42.u7.s1#2"))) (by decide +kernel)
  have a1402 := h.atomAt 1402 (.load (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "bc_point")) 1) (by decide +kernel)
  have a1403 := h.atomAt 1403 (.add (.n (val% «verify_tables» "s43.u1.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "w_fold[1]"))) (by decide +kernel)
  have a1404 := h.atomAt 1404 (.mul (.n (val% «verify_tables» "s43.u1.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s43.u1.s1.u0.s2#0"))) (by decide +kernel)
  have a1405 := h.atomAt 1405 (.add (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "s43.u1.s1.u0.s2#1"))) (by decide +kernel)
  have a1406 := h.atomAt 1406 (.add (.n (val% «verify_tables» "s43.u1.s1.u1.s2#0")) (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "w_fold[3]"))) (by decide +kernel)
  have a1407 := h.atomAt 1407 (.mul (.n (val% «verify_tables» "s43.u1.s1.u1.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s43.u1.s1.u1.s2#0"))) (by decide +kernel)
  have a1408 := h.atomAt 1408 (.add (.n (val% «verify_tables» "w_fold[9]")) (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "s43.u1.s1.u1.s2#1"))) (by decide +kernel)
  have a1409 := h.atomAt 1409 (.add (.n (val% «verify_tables» "s43.u1.s1.u2.s2#0")) (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "w_fold[5]"))) (by decide +kernel)
  have a1410 := h.atomAt 1410 (.mul (.n (val% «verify_tables» "s43.u1.s1.u2.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s43.u1.s1.u2.s2#0"))) (by decide +kernel)
  have a1411 := h.atomAt 1411 (.add (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "s43.u1.s1.u2.s2#1"))) (by decide +kernel)
  have a1412 := h.atomAt 1412 (.add (.n (val% «verify_tables» "s43.u1.s1.u3.s2#0")) (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "w_fold[7]"))) (by decide +kernel)
  have a1413 := h.atomAt 1413 (.mul (.n (val% «verify_tables» "s43.u1.s1.u3.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s43.u1.s1.u3.s2#0"))) (by decide +kernel)
  have a1414 := h.atomAt 1414 (.add (.n (val% «verify_tables» "w_fold[11]")) (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "s43.u1.s1.u3.s2#1"))) (by decide +kernel)
  have a1415 := h.atomAt 1415 (.load (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "bc_point")) 2) (by decide +kernel)
  have a1416 := h.atomAt 1416 (.add (.n (val% «verify_tables» "s43.u2.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "w_fold[9]"))) (by decide +kernel)
  have a1417 := h.atomAt 1417 (.mul (.n (val% «verify_tables» "s43.u2.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "s43.u2.s1.u0.s2#0"))) (by decide +kernel)
  have a1418 := h.atomAt 1418 (.add (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "s43.u2.s1.u0.s2#1"))) (by decide +kernel)
  have a1419 := h.atomAt 1419 (.add (.n (val% «verify_tables» "s43.u2.s1.u1.s2#0")) (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "w_fold[11]"))) (by decide +kernel)
  have a1420 := h.atomAt 1420 (.mul (.n (val% «verify_tables» "s43.u2.s1.u1.s2#1")) (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "s43.u2.s1.u1.s2#0"))) (by decide +kernel)
  have a1421 := h.atomAt 1421 (.add (.n (val% «verify_tables» "w_fold[13]")) (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "s43.u2.s1.u1.s2#1"))) (by decide +kernel)
  have a1422 := h.atomAt 1422 (.load (.n (val% «verify_tables» "rj@3")) (.n (val% «verify_tables» "bc_point")) 3) (by decide +kernel)
  have a1423 := h.atomAt 1423 (.add (.n (val% «verify_tables» "s43.u3.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "w_fold[13]"))) (by decide +kernel)
  have a1424 := h.atomAt 1424 (.mul (.n (val% «verify_tables» "s43.u3.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@3")) (.n (val% «verify_tables» "s43.u3.s1.u0.s2#0"))) (by decide +kernel)
  have a1425 := h.atomAt 1425 (.add (.n (val% «verify_tables» "w_fold[14]")) (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "s43.u3.s1.u0.s2#1"))) (by decide +kernel)
  have a1426 := h.atomAt 1426 (.mul (.n (val% «verify_tables» "s44#0")) (.n (val% «verify_tables» "w_fold[14]")) (.n (val% «verify_tables» "x@8"))) (by decide +kernel)
  have a1427 := h.atomAt 1427 (.assertEq (.n (val% «verify_tables» "bc_claim@4")) (.n (val% «verify_tables» "s44#0"))) (by decide +kernel)
  obtain ⟨_, fv⟩ := h.sliceAt 1358 (fsNextT (.n (val% «verify_tables» "cursor@4")) 0 (val% «verify_tables» "x@8")) (by decide +kernel)
  rw [holds_fsNextT] at fv
  obtain ⟨⟨lv, pv⟩, -⟩ := fv
  simp only [Atom.Holds] at s0 c1 c2 c3 c4 c5 c6 c7 c8 s1 s2 s3 a1361 a1362 a1363 a1364 a1365 a1366 a1367 a1368 a1369 a1370 a1371 a1372 a1373 a1374 a1375 a1376 a1377 a1378 a1379 a1380 a1381 a1382 a1383 a1384 a1385 a1386 a1387 a1388 a1389 a1390 a1391 a1392 a1393 a1394 a1395 a1396 a1397 a1398 a1399 a1400 a1401 a1402 a1403 a1404 a1405 a1406 a1407 a1408 a1409 a1410 a1411 a1412 a1413 a1414 a1415 a1416 a1417 a1418 a1419 a1420 a1421 a1422 a1423 a1424 a1425 a1426 a1427
  simp only [List.map_cons, List.map_nil] at k1 k2 k3
  -- the three tail rounds
  obtain ⟨x0, x1, t1, hx01, ht2, -, e1⟩ := ((opening_tail_round_holds rd _ _).mp k1).sound hf hrows ht1
  obtain ⟨q1, u1, v1, r1⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e1
  rw [← q1] at ht2
  obtain ⟨x2, x3, t2, hx23, ht3, -, e2⟩ := ((opening_tail_round_holds rd _ _).mp k2).sound hf hrows ht2
  obtain ⟨q2, u2, v2, r2⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e2
  rw [← q2] at ht3
  obtain ⟨x4, x5, t3, hx45, ht4, -, e3⟩ := ((opening_tail_round_holds rd _ _).mp k3).sound hf hrows ht3
  obtain ⟨q3, u3, v3, r3⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e3
  rw [← q3] at ht4
  -- the claims
  have hw128 : σ (.n (val% «verify_tables» "bfs0@1~4")) = gen ^ 7 := by
    rw [c7, show (128 : ℕ) = 2 ^ 7 by norm_num, word_two_pow (by norm_num)]
  have hc1 : σ (.n (val% «verify_tables» "bc_claim@1")) = σ (.n (val% «verify_tables» "x@6")) + σ (.n (val% «verify_tables» "nxt[0]@2")) * (σ (.n (val% «verify_tables» "x@5")) + (1 + σ (.n (val% «verify_tables» "nxt[0]@2"))) * σ (.n (val% «verify_tables» "x@7"))) := by
    rw [c6, c5, c4, c3, c2, c1, word_one, d6, d7, d8]
  have hfin : σ (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcSlots σ)) weights * σ (.n (val% «verify_tables» "x@8")) := by
    have hw : ∀ i (hi : i < 16), LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) := fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
    have ew := fun {i : ℕ} {v : E} (hi : i < 16) (hv : LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i v) ↦
      loadHolds_unique hv (hw i hi)
    have ef : σ (.n (val% «verify_tables» "w_fold[14]")) = multilinearEval ((List.range 16).map fun i ↦ weights.getD i 0)
        (vtBcSlots σ) := by
      simp only [a1364, a1365, a1366, a1369, a1370, a1371, a1374, a1375, a1376, a1379, a1380, a1381, a1384, a1385, a1386, a1389, a1390, a1391, a1394, a1395, a1396, a1399, a1400, a1401, a1403, a1404, a1405, a1406, a1407, a1408, a1409, a1410, a1411, a1412, a1413, a1414, a1416, a1417, a1418, a1419, a1420, a1421, a1423, a1424, a1425, ew (by norm_num) a1362, ew (by norm_num) a1363, ew (by norm_num) a1367, ew (by norm_num) a1368, ew (by norm_num) a1372, ew (by norm_num) a1373, ew (by norm_num) a1377, ew (by norm_num) a1378, ew (by norm_num) a1382, ew (by norm_num) a1383, ew (by norm_num) a1387, ew (by norm_num) a1388, ew (by norm_num) a1392, ew (by norm_num) a1393, ew (by norm_num) a1397, ew (by norm_num) a1398, loadHolds_unique a1361 s0, loadHolds_unique a1402 s1, loadHolds_unique a1415 s2, loadHolds_unique a1422 s3]
      simp only [vtBcSlots, multilinearEval, List.range_succ, List.range_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.foldl_cons,
        List.foldl_nil, foldPairs, List.headD_cons]
      ring
    rw [e_add_eq_zero_iff.mp a1427, a1426, ef, ← vt_list16 weights hwl,
      multilinearEval_eq_dot weights _ hwl rfl]
  -- the run
  set T1 : KeccakState := (vtFreshFs S0 σ).squeeze.2.state with hT1
  set T2 : KeccakState := ((⟨T1, []⟩ : Fs).absorbAll [x0, x1] dsObserve).squeeze.2.state with hT2
  set T3 : KeccakState := ((⟨T2, []⟩ : Fs).absorbAll [x2, x3] dsObserve).squeeze.2.state with hT3
  set T4 : KeccakState := ((⟨T3, []⟩ : Fs).absorbAll [x4, x5] dsObserve).squeeze.2.state with hT4
  have hR4 := runsTo_sumcheck_nil (⟨T4, []⟩ : Fs)
    (σ (.n (val% «verify_tables» "bc_claim@4"))) 3
  have hR3 := vt_tail_cons _ x4 x5 (σ (.n (val% «verify_tables» "bc_claim@3"))) (rest := []) (ys := []) (pt := [])
    (by rw [← v3]; exact hR4)
  have hR2 := vt_tail_cons _ x2 x3 (σ (.n (val% «verify_tables» "bc_claim@2"))) (by rw [← v2]; exact hR3)
  have hR1 := vt_tail_cons _ x0 x1 (σ (.n (val% «verify_tables» "bc_claim@1"))) (by rw [← v1]; exact hR2)
  rw [← r1, ← r2, ← r3] at hR1
  set F0 : Fs := (⟨S0, []⟩ : Fs).absorbAll [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4"))] dsObserve with hF0
  have hF : ((F0.absorb (σ (.n (val% «verify_tables» "x@5"))) dsObserve).absorb (σ (.n (val% «verify_tables» "x@6"))) dsObserve).absorbAll [σ (.n (val% «verify_tables» "x@7"))] dsObserve =
      vtFreshFs S0 σ := by
    simp only [hF0, vtFreshFs, vtFreshWords, Fs.absorbAll, List.foldl_cons, List.foldl_nil]
  have hR0 := runsTo_sumcheck_cons
    (runsTo_roundPolyNone (F0.absorb (σ (.n (val% «verify_tables» "x@5"))) dsObserve) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6")))
      [σ (.n (val% «verify_tables» "x@7"))] 3 rfl (by decide))
    (by rw [hF, ← tail_eval, ← hr0, ← hc1]; exact hR1)
  rw [hF, ← hr0] at hR0
  have hS := runsTo_readE F0 (σ (.n (val% «verify_tables» "x@5")))
  have hv := runsTo_readE (⟨T4, []⟩ : Fs) (σ (.n (val% «verify_tables» "x@8")))
  have hq := tb_runsTo_require hfin
    ((⟨T4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@8"))) dsObserve)
  -- the reads
  have hp1 : σ (.n (val% «verify_tables» "bfs0@1~5")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 := by rw [c8, hw128]
  have hrd : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7) ([x0, x1] ++ ([x2, x3] ++ ([x4, x5] ++
      [σ (.n (val% «verify_tables» "x@8"))]))) := by
    have r01 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7) [x0, x1] := fun k hk ↦ by
      have := hx01 k hk; rwa [hp1] at this
    have r23 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 * gen ^ 2) [x2, x3] := fun k hk ↦ by
      have := hx23 k hk; rwa [u1, hp1] at this
    have r45 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 * gen ^ 2 * gen ^ 2) [x4, x5] := fun k hk ↦ by
      have := hx45 k hk; rwa [u2, u1, hp1] at this
    have rv : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 7 * gen ^ 2 * gen ^ 2 * gen ^ 2) [σ (.n (val% «verify_tables» "x@8"))] := by
      rw [tbReadsAt_singleton, ← hp1, ← u1, ← u2, ← u3]; exact lv
    exact tbReadsAt_append.mpr ⟨r01, tbReadsAt_append.mpr ⟨r23, tbReadsAt_append.mpr ⟨r45, rv⟩⟩⟩
  refine ⟨[x0, x1, x2, x3, x4, x5], _, rfl, by simpa using hrd, ?_, ?_, ht4, pv, ?_⟩
  · intro k hk
    simp only [vtBcSlots, List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  · rw [u3, u2, u1, hp1, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  · rw [show [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7"))] ++ [x0, x1, x2, x3, x4, x5] ++ [σ (.n (val% «verify_tables» "x@8"))] =
        [σ (.n (val% «verify_tables» "x@5"))] ++ (([σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7"))] ++ ([x0, x1] ++ ([x2, x3] ++ ([x4, x5] ++
          [])))) ++ ([σ (.n (val% «verify_tables» "x@8"))] ++ ([] ++ []))) by simp]
    unfold bytecodeShare
    exact hS.bind (hR0.bind (hv.bind (hq.bind (runsTo_ret _ _))))

end
end LeanVM.Guest.B1.Tables
