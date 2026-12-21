/-
  LeanVM.Guest.B1.Tables.Vt.BcShare

  `verify_tables`' bytecode share: the slot sumcheck's four rounds, the bytecode's value, and the
  final check against `fp_w` folded at the rounds' challenges.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.B1.Fs.PlainRound
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Protocol.EndToEnd.Complete.BusShare
public import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Value.FieldBits

/-!
# The bytecode share

After the framework's five words, the share `S` and the first round's `c0`, `c2` ride the stream
(`vt_fresh`); the first round's challenge is squeezed after them, its claim
`c0 + r (S + (1 + r) c2)` computed in place, and the three other rounds are `plain_round`
calls. Each challenge is stored in `bc_point`. The bytecode's value is then read, and the last
claim checked against `fp_w` folded at the four challenges (`multilinearEval`) times the value.

`vt_bc`: from the pointer `fs0` naming `S0`, `bytecodeShare` reads `S`, `c0`, `c2`, the three
rounds' six words and the value, and returns the share, the point and the value, leaving the value
waiting on the state at the last round's returned pointer.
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
  rw [plain_eval] at h2
  exact runsTo_sumcheck_cons (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl) h2

/-- A list of length `16` is its sixteen entries. -/
theorem vt_list16 (w : List E) (hw : w.length = 16) :
    w = (List.range 16).map fun i ↦ w.getD i 0 := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- The slot sumcheck's challenges, as `bc_point` holds them. -/
def vtBcSlots (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "challenge@1")), σ (.n (val% «verify_tables» "bc_r@1")), σ (.n (val% «verify_tables» "bc_r@2")), σ (.n (val% «verify_tables» "bc_r@3"))]

/-- **The bytecode share**, from the pointer `fs0` naming `S0`. -/
theorem vt_bc {rd : Reader} {σ : Val} (h : VtH rd σ) {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) (low : List E) {S0 : KeccakState}
    (ht : PtrOf rd (σ (.n (val% «verify_tables» "sp@1"))) S0) :
    ∃ (ys : List E) (S4 : KeccakState), ys.length = 6 ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8) (ys ++ [σ (.n (val% «verify_tables» "x@9"))]) ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "bc_point"))) (vtBcSlots σ) ∧
      σ (.n (val% «verify_tables» "cursor@4")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8 * gen ^ 6 ∧
      StateAt rd (σ (.n (val% «verify_tables» "bfs0@3"))) S4 ∧
      FsPackOk σ (.n (val% «verify_tables» "x@9")) ((val% «verify_tables» "x@9") + 1) dsObserve ∧
      RunsTo (bytecodeShare weights low)
        ((⟨S0, []⟩ : Fs).absorbAll [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4")), σ (.n (val% «verify_tables» "x@5"))] dsObserve)
        ([σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7")), σ (.n (val% «verify_tables» "x@8"))] ++ ys ++ [σ (.n (val% «verify_tables» "x@9"))])
        (σ (.n (val% «verify_tables» "x@6")), low ++ vtBcSlots σ, σ (.n (val% «verify_tables» "x@9")))
        ((⟨S4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@9"))) dsObserve) := by
  obtain ⟨-, hr0, ht1, d6, d7, d8⟩ := vt_fresh h ht
  have s0 := h.atomAt (pos% «verify_tables» "challenge@1" + 1) (.load (.n (val% «verify_tables» "challenge@1")) (.n (val% «verify_tables» "bc_point")) 0) (by decide +kernel)
  have c1 := h.atomAt (pos% «verify_tables» "bc_claim@1~0") (.const (.n (val% «verify_tables» "bc_claim@1~0")) (word 1 0)) (by decide +kernel)
  have c2 := h.atomAt (pos% «verify_tables» "bc_claim@1~1") (.add (.n (val% «verify_tables» "bc_claim@1~1")) (.n (val% «verify_tables» "bc_claim@1~0")) (.n (val% «verify_tables» "challenge@1"))) (by decide +kernel)
  have c3 := h.atomAt (pos% «verify_tables» "bc_claim@1~2") (.mul (.n (val% «verify_tables» "bc_claim@1~2")) (.n (val% «verify_tables» "bc_claim@1~1")) (.n (val% «verify_tables» "bc_msg[2]"))) (by decide +kernel)
  have c4 := h.atomAt (pos% «verify_tables» "bc_claim@1~3") (.add (.n (val% «verify_tables» "bc_claim@1~3")) (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "bc_claim@1~2"))) (by decide +kernel)
  have c5 := h.atomAt (pos% «verify_tables» "bc_claim@1~4") (.mul (.n (val% «verify_tables» "bc_claim@1~4")) (.n (val% «verify_tables» "challenge@1")) (.n (val% «verify_tables» "bc_claim@1~3"))) (by decide +kernel)
  have c6 := h.atomAt (pos% «verify_tables» "bc_claim@1") (.add (.n (val% «verify_tables» "bc_claim@1")) (.n (val% «verify_tables» "bc_msg[1]")) (.n (val% «verify_tables» "bc_claim@1~4"))) (by decide +kernel)
  have c7 := h.atomAt (pos% «verify_tables» "bfs0@1~5") (.const (.n (val% «verify_tables» "bfs0@1~5")) (word 256 0)) (by decide +kernel)
  have c8 := h.atomAt (pos% «verify_tables» "bfs0@1~6") (.mul (.n (val% «verify_tables» "bfs0@1~6")) (.n (val% «verify_tables» "cursor@1")) (.n (val% «verify_tables» "bfs0@1~5"))) (by decide +kernel)
  have k1 := h.callAt (pos% «verify_tables» "bfs0@1") fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@1~4"), .n (val% «verify_tables» "bfs0@1~6"), .n (val% «verify_tables» "bc_claim@1")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")] (by decide +kernel)
  have s1 := h.atomAt (pos% «verify_tables» "bfs0@1" + 1) (.load (.n (val% «verify_tables» "bc_r@1")) (.n (val% «verify_tables» "bc_point")) 1) (by decide +kernel)
  have k2 := h.callAt (pos% «verify_tables» "bfs0@2") fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")] (by decide +kernel)
  have s2 := h.atomAt (pos% «verify_tables» "bfs0@2" + 1) (.load (.n (val% «verify_tables» "bc_r@2")) (.n (val% «verify_tables» "bc_point")) 2) (by decide +kernel)
  have k3 := h.callAt (pos% «verify_tables» "bfs0@3") fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")] (by decide +kernel)
  have s3 := h.atomAt (pos% «verify_tables» "bfs0@3" + 1) (.load (.n (val% «verify_tables» "bc_r@3")) (.n (val% «verify_tables» "bc_point")) 3) (by decide +kernel)
  have a1361 := h.atomAt (pos% «verify_tables» "r0") (.load (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "bc_point")) 0) (by decide +kernel)
  have a1362 := h.atomAt (pos% «verify_tables» "w_lo@1") (.load (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "fp_w")) 0) (by decide +kernel)
  have a1363 := h.atomAt (pos% «verify_tables» "s41.u0.s1#0") (.load (.n (val% «verify_tables» "s41.u0.s1#0")) (.n (val% «verify_tables» "fp_w")) 1) (by decide +kernel)
  have a1364 := h.atomAt (pos% «verify_tables» "s41.u0.s1#1") (.add (.n (val% «verify_tables» "s41.u0.s1#1")) (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "s41.u0.s1#0"))) (by decide +kernel)
  have a1365 := h.atomAt (pos% «verify_tables» "s41.u0.s1#2") (.mul (.n (val% «verify_tables» "s41.u0.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u0.s1#1"))) (by decide +kernel)
  have a1366 := h.atomAt (pos% «verify_tables» "w_fold[0]") (.add (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "s41.u0.s1#2"))) (by decide +kernel)
  have a1367 := h.atomAt (pos% «verify_tables» "w_lo@2") (.load (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "fp_w")) 2) (by decide +kernel)
  have a1368 := h.atomAt (pos% «verify_tables» "s41.u1.s1#0") (.load (.n (val% «verify_tables» "s41.u1.s1#0")) (.n (val% «verify_tables» "fp_w")) 3) (by decide +kernel)
  have a1369 := h.atomAt (pos% «verify_tables» "s41.u1.s1#1") (.add (.n (val% «verify_tables» "s41.u1.s1#1")) (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "s41.u1.s1#0"))) (by decide +kernel)
  have a1370 := h.atomAt (pos% «verify_tables» "s41.u1.s1#2") (.mul (.n (val% «verify_tables» "s41.u1.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u1.s1#1"))) (by decide +kernel)
  have a1371 := h.atomAt (pos% «verify_tables» "w_fold[1]") (.add (.n (val% «verify_tables» "w_fold[1]")) (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "s41.u1.s1#2"))) (by decide +kernel)
  have a1372 := h.atomAt (pos% «verify_tables» "w_lo@3") (.load (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "fp_w")) 4) (by decide +kernel)
  have a1373 := h.atomAt (pos% «verify_tables» "s41.u2.s1#0") (.load (.n (val% «verify_tables» "s41.u2.s1#0")) (.n (val% «verify_tables» "fp_w")) 5) (by decide +kernel)
  have a1374 := h.atomAt (pos% «verify_tables» "s41.u2.s1#1") (.add (.n (val% «verify_tables» "s41.u2.s1#1")) (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "s41.u2.s1#0"))) (by decide +kernel)
  have a1375 := h.atomAt (pos% «verify_tables» "s41.u2.s1#2") (.mul (.n (val% «verify_tables» "s41.u2.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u2.s1#1"))) (by decide +kernel)
  have a1376 := h.atomAt (pos% «verify_tables» "w_fold[2]") (.add (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "s41.u2.s1#2"))) (by decide +kernel)
  have a1377 := h.atomAt (pos% «verify_tables» "w_lo@4") (.load (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "fp_w")) 6) (by decide +kernel)
  have a1378 := h.atomAt (pos% «verify_tables» "s41.u3.s1#0") (.load (.n (val% «verify_tables» "s41.u3.s1#0")) (.n (val% «verify_tables» "fp_w")) 7) (by decide +kernel)
  have a1379 := h.atomAt (pos% «verify_tables» "s41.u3.s1#1") (.add (.n (val% «verify_tables» "s41.u3.s1#1")) (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "s41.u3.s1#0"))) (by decide +kernel)
  have a1380 := h.atomAt (pos% «verify_tables» "s41.u3.s1#2") (.mul (.n (val% «verify_tables» "s41.u3.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u3.s1#1"))) (by decide +kernel)
  have a1381 := h.atomAt (pos% «verify_tables» "w_fold[3]") (.add (.n (val% «verify_tables» "w_fold[3]")) (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "s41.u3.s1#2"))) (by decide +kernel)
  have a1382 := h.atomAt (pos% «verify_tables» "w_lo@5") (.load (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "fp_w")) 8) (by decide +kernel)
  have a1383 := h.atomAt (pos% «verify_tables» "s41.u4.s1#0") (.load (.n (val% «verify_tables» "s41.u4.s1#0")) (.n (val% «verify_tables» "fp_w")) 9) (by decide +kernel)
  have a1384 := h.atomAt (pos% «verify_tables» "s41.u4.s1#1") (.add (.n (val% «verify_tables» "s41.u4.s1#1")) (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "s41.u4.s1#0"))) (by decide +kernel)
  have a1385 := h.atomAt (pos% «verify_tables» "s41.u4.s1#2") (.mul (.n (val% «verify_tables» "s41.u4.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u4.s1#1"))) (by decide +kernel)
  have a1386 := h.atomAt (pos% «verify_tables» "w_fold[4]") (.add (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "s41.u4.s1#2"))) (by decide +kernel)
  have a1387 := h.atomAt (pos% «verify_tables» "w_lo@6") (.load (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "fp_w")) 10) (by decide +kernel)
  have a1388 := h.atomAt (pos% «verify_tables» "s41.u5.s1#0") (.load (.n (val% «verify_tables» "s41.u5.s1#0")) (.n (val% «verify_tables» "fp_w")) 11) (by decide +kernel)
  have a1389 := h.atomAt (pos% «verify_tables» "s41.u5.s1#1") (.add (.n (val% «verify_tables» "s41.u5.s1#1")) (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "s41.u5.s1#0"))) (by decide +kernel)
  have a1390 := h.atomAt (pos% «verify_tables» "s41.u5.s1#2") (.mul (.n (val% «verify_tables» "s41.u5.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u5.s1#1"))) (by decide +kernel)
  have a1391 := h.atomAt (pos% «verify_tables» "w_fold[5]") (.add (.n (val% «verify_tables» "w_fold[5]")) (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "s41.u5.s1#2"))) (by decide +kernel)
  have a1392 := h.atomAt (pos% «verify_tables» "w_lo@7") (.load (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "fp_w")) 12) (by decide +kernel)
  have a1393 := h.atomAt (pos% «verify_tables» "s41.u6.s1#0") (.load (.n (val% «verify_tables» "s41.u6.s1#0")) (.n (val% «verify_tables» "fp_w")) 13) (by decide +kernel)
  have a1394 := h.atomAt (pos% «verify_tables» "s41.u6.s1#1") (.add (.n (val% «verify_tables» "s41.u6.s1#1")) (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "s41.u6.s1#0"))) (by decide +kernel)
  have a1395 := h.atomAt (pos% «verify_tables» "s41.u6.s1#2") (.mul (.n (val% «verify_tables» "s41.u6.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u6.s1#1"))) (by decide +kernel)
  have a1396 := h.atomAt (pos% «verify_tables» "w_fold[6]") (.add (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "s41.u6.s1#2"))) (by decide +kernel)
  have a1397 := h.atomAt (pos% «verify_tables» "w_lo@8") (.load (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "fp_w")) 14) (by decide +kernel)
  have a1398 := h.atomAt (pos% «verify_tables» "s41.u7.s1#0") (.load (.n (val% «verify_tables» "s41.u7.s1#0")) (.n (val% «verify_tables» "fp_w")) 15) (by decide +kernel)
  have a1399 := h.atomAt (pos% «verify_tables» "s41.u7.s1#1") (.add (.n (val% «verify_tables» "s41.u7.s1#1")) (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "s41.u7.s1#0"))) (by decide +kernel)
  have a1400 := h.atomAt (pos% «verify_tables» "s41.u7.s1#2") (.mul (.n (val% «verify_tables» "s41.u7.s1#2")) (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "s41.u7.s1#1"))) (by decide +kernel)
  have a1401 := h.atomAt (pos% «verify_tables» "w_fold[7]") (.add (.n (val% «verify_tables» "w_fold[7]")) (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "s41.u7.s1#2"))) (by decide +kernel)
  have a1402 := h.atomAt (pos% «verify_tables» "rj@1") (.load (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "bc_point")) 1) (by decide +kernel)
  have a1403 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u0.s2#0") (.add (.n (val% «verify_tables» "s42.u1.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "w_fold[1]"))) (by decide +kernel)
  have a1404 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u0.s2#1") (.mul (.n (val% «verify_tables» "s42.u1.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s42.u1.s1.u0.s2#0"))) (by decide +kernel)
  have a1405 := h.atomAt (pos% «verify_tables» "w_fold[8]") (.add (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "w_fold[0]")) (.n (val% «verify_tables» "s42.u1.s1.u0.s2#1"))) (by decide +kernel)
  have a1406 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u1.s2#0") (.add (.n (val% «verify_tables» "s42.u1.s1.u1.s2#0")) (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "w_fold[3]"))) (by decide +kernel)
  have a1407 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u1.s2#1") (.mul (.n (val% «verify_tables» "s42.u1.s1.u1.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s42.u1.s1.u1.s2#0"))) (by decide +kernel)
  have a1408 := h.atomAt (pos% «verify_tables» "w_fold[9]") (.add (.n (val% «verify_tables» "w_fold[9]")) (.n (val% «verify_tables» "w_fold[2]")) (.n (val% «verify_tables» "s42.u1.s1.u1.s2#1"))) (by decide +kernel)
  have a1409 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u2.s2#0") (.add (.n (val% «verify_tables» "s42.u1.s1.u2.s2#0")) (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "w_fold[5]"))) (by decide +kernel)
  have a1410 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u2.s2#1") (.mul (.n (val% «verify_tables» "s42.u1.s1.u2.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s42.u1.s1.u2.s2#0"))) (by decide +kernel)
  have a1411 := h.atomAt (pos% «verify_tables» "w_fold[10]") (.add (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "w_fold[4]")) (.n (val% «verify_tables» "s42.u1.s1.u2.s2#1"))) (by decide +kernel)
  have a1412 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u3.s2#0") (.add (.n (val% «verify_tables» "s42.u1.s1.u3.s2#0")) (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "w_fold[7]"))) (by decide +kernel)
  have a1413 := h.atomAt (pos% «verify_tables» "s42.u1.s1.u3.s2#1") (.mul (.n (val% «verify_tables» "s42.u1.s1.u3.s2#1")) (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "s42.u1.s1.u3.s2#0"))) (by decide +kernel)
  have a1414 := h.atomAt (pos% «verify_tables» "w_fold[11]") (.add (.n (val% «verify_tables» "w_fold[11]")) (.n (val% «verify_tables» "w_fold[6]")) (.n (val% «verify_tables» "s42.u1.s1.u3.s2#1"))) (by decide +kernel)
  have a1415 := h.atomAt (pos% «verify_tables» "rj@2") (.load (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "bc_point")) 2) (by decide +kernel)
  have a1416 := h.atomAt (pos% «verify_tables» "s42.u2.s1.u0.s2#0") (.add (.n (val% «verify_tables» "s42.u2.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "w_fold[9]"))) (by decide +kernel)
  have a1417 := h.atomAt (pos% «verify_tables» "s42.u2.s1.u0.s2#1") (.mul (.n (val% «verify_tables» "s42.u2.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "s42.u2.s1.u0.s2#0"))) (by decide +kernel)
  have a1418 := h.atomAt (pos% «verify_tables» "w_fold[12]") (.add (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "w_fold[8]")) (.n (val% «verify_tables» "s42.u2.s1.u0.s2#1"))) (by decide +kernel)
  have a1419 := h.atomAt (pos% «verify_tables» "s42.u2.s1.u1.s2#0") (.add (.n (val% «verify_tables» "s42.u2.s1.u1.s2#0")) (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "w_fold[11]"))) (by decide +kernel)
  have a1420 := h.atomAt (pos% «verify_tables» "s42.u2.s1.u1.s2#1") (.mul (.n (val% «verify_tables» "s42.u2.s1.u1.s2#1")) (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "s42.u2.s1.u1.s2#0"))) (by decide +kernel)
  have a1421 := h.atomAt (pos% «verify_tables» "w_fold[13]") (.add (.n (val% «verify_tables» "w_fold[13]")) (.n (val% «verify_tables» "w_fold[10]")) (.n (val% «verify_tables» "s42.u2.s1.u1.s2#1"))) (by decide +kernel)
  have a1422 := h.atomAt (pos% «verify_tables» "rj@3") (.load (.n (val% «verify_tables» "rj@3")) (.n (val% «verify_tables» "bc_point")) 3) (by decide +kernel)
  have a1423 := h.atomAt (pos% «verify_tables» "s42.u3.s1.u0.s2#0") (.add (.n (val% «verify_tables» "s42.u3.s1.u0.s2#0")) (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "w_fold[13]"))) (by decide +kernel)
  have a1424 := h.atomAt (pos% «verify_tables» "s42.u3.s1.u0.s2#1") (.mul (.n (val% «verify_tables» "s42.u3.s1.u0.s2#1")) (.n (val% «verify_tables» "rj@3")) (.n (val% «verify_tables» "s42.u3.s1.u0.s2#0"))) (by decide +kernel)
  have a1425 := h.atomAt (pos% «verify_tables» "w_fold[14]") (.add (.n (val% «verify_tables» "w_fold[14]")) (.n (val% «verify_tables» "w_fold[12]")) (.n (val% «verify_tables» "s42.u3.s1.u0.s2#1"))) (by decide +kernel)
  have a1426 := h.atomAt (pos% «verify_tables» "s43#0") (.mul (.n (val% «verify_tables» "s43#0")) (.n (val% «verify_tables» "w_fold[14]")) (.n (val% «verify_tables» "x@9"))) (by decide +kernel)
  have a1427 := h.atomAt (pos% «verify_tables» "s43#0" + 1) (.assertEq (.n (val% «verify_tables» "bc_claim@4")) (.n (val% «verify_tables» "s43#0"))) (by decide +kernel)
  obtain ⟨_, fv⟩ := h.sliceAt (pos% «verify_tables» "x@9") (fsNextT (.n (val% «verify_tables» "cursor@4")) 0 (val% «verify_tables» "x@9")) (by decide +kernel)
  rw [holds_fsNextT] at fv
  obtain ⟨⟨lv, pv⟩, -⟩ := fv
  simp only [Atom.Holds] at s0 c1 c2 c3 c4 c5 c6 c7 c8 s1 s2 s3 a1361 a1362 a1363 a1364 a1365 a1366 a1367 a1368 a1369 a1370 a1371 a1372 a1373 a1374 a1375 a1376 a1377 a1378 a1379 a1380 a1381 a1382 a1383 a1384 a1385 a1386 a1387 a1388 a1389 a1390 a1391 a1392 a1393 a1394 a1395 a1396 a1397 a1398 a1399 a1400 a1401 a1402 a1403 a1404 a1405 a1406 a1407 a1408 a1409 a1410 a1411 a1412 a1413 a1414 a1415 a1416 a1417 a1418 a1419 a1420 a1421 a1422 a1423 a1424 a1425 a1426 a1427
  simp only [List.map_cons, List.map_nil] at k1 k2 k3
  -- the three tail rounds
  obtain ⟨x0, x1, hx01, t1, ht2, -, e1⟩ := ((plain_round_holds rd _ _).mp k1).sound ht1.ptrOf
  obtain ⟨q1, u1, v1, r1⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e1
  rw [← q1] at ht2
  obtain ⟨x2, x3, hx23, t2, ht3, -, e2⟩ := ((plain_round_holds rd _ _).mp k2).sound ht2.ptrOf
  obtain ⟨q2, u2, v2, r2⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e2
  rw [← q2] at ht3
  obtain ⟨x4, x5, hx45, t3, ht4, -, e3⟩ := ((plain_round_holds rd _ _).mp k3).sound ht3.ptrOf
  obtain ⟨q3, u3, v3, r3⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq, and_true] using e3
  rw [← q3] at ht4
  -- the claims
  have hw256 : σ (.n (val% «verify_tables» "bfs0@1~5")) = gen ^ 8 := by
    rw [c7, show (256 : ℕ) = 2 ^ 8 by norm_num, word_two_pow (by norm_num)]
  have hc1 : σ (.n (val% «verify_tables» "bc_claim@1")) = σ (.n (val% «verify_tables» "x@7")) + σ (.n (val% «verify_tables» "challenge@1")) * (σ (.n (val% «verify_tables» "x@6")) + (1 + σ (.n (val% «verify_tables» "challenge@1"))) * σ (.n (val% «verify_tables» "x@8"))) := by
    rw [c6, c5, c4, c3, c2, c1, word_one, d6, d7, d8]
  have hfin : σ (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcSlots σ)) weights * σ (.n (val% «verify_tables» "x@9")) := by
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
  set F0 : Fs := (⟨S0, []⟩ : Fs).absorbAll [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4")), σ (.n (val% «verify_tables» "x@5"))] dsObserve with hF0
  have hF : ((F0.absorb (σ (.n (val% «verify_tables» "x@6"))) dsObserve).absorb (σ (.n (val% «verify_tables» "x@7"))) dsObserve).absorbAll [σ (.n (val% «verify_tables» "x@8"))] dsObserve =
      vtFreshFs S0 σ := by
    simp only [hF0, vtFreshFs, vtFreshWords, Fs.absorbAll, List.foldl_cons, List.foldl_nil]
  have hR0 := runsTo_sumcheck_cons
    (runsTo_roundPolyNone (F0.absorb (σ (.n (val% «verify_tables» "x@6"))) dsObserve) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "x@7")))
      [σ (.n (val% «verify_tables» "x@8"))] 3 rfl)
    (by rw [hF, ← plain_eval, ← hr0, ← hc1]; exact hR1)
  rw [hF, ← hr0] at hR0
  have hS := runsTo_readE F0 (σ (.n (val% «verify_tables» "x@6")))
  have hv := runsTo_readE (⟨T4, []⟩ : Fs) (σ (.n (val% «verify_tables» "x@9")))
  have hq := tb_runsTo_require hfin
    ((⟨T4, []⟩ : Fs).absorb (σ (.n (val% «verify_tables» "x@9"))) dsObserve)
  -- the reads
  have hp1 : σ (.n (val% «verify_tables» "bfs0@1~6")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8 := by rw [c8, hw256]
  have hrd : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8) ([x0, x1] ++ ([x2, x3] ++ ([x4, x5] ++
      [σ (.n (val% «verify_tables» "x@9"))]))) := by
    have r01 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8) [x0, x1] := fun k hk ↦ by
      have := hx01 k hk; rwa [hp1] at this
    have r23 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8 * gen ^ 2) [x2, x3] := fun k hk ↦ by
      have := hx23 k hk; rwa [u1, hp1] at this
    have r45 : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8 * gen ^ 2 * gen ^ 2) [x4, x5] := fun k hk ↦ by
      have := hx45 k hk; rwa [u2, u1, hp1] at this
    have rv : ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 8 * gen ^ 2 * gen ^ 2 * gen ^ 2) [σ (.n (val% «verify_tables» "x@9"))] := by
      rw [tbReadsAt_singleton, ← hp1, ← u1, ← u2, ← u3]; exact lv
    exact readsAt_append.mpr ⟨r01, readsAt_append.mpr ⟨r23, readsAt_append.mpr ⟨r45, rv⟩⟩⟩
  refine ⟨[x0, x1, x2, x3, x4, x5], _, rfl, by simpa using hrd, ?_, ?_, ht4, pv, ?_⟩
  · intro k hk
    simp only [vtBcSlots, List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  · rw [u3, u2, u1, hp1, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  · rw [show [σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7")), σ (.n (val% «verify_tables» "x@8"))] ++ [x0, x1, x2, x3, x4, x5] ++ [σ (.n (val% «verify_tables» "x@9"))] =
        [σ (.n (val% «verify_tables» "x@6"))] ++ (([σ (.n (val% «verify_tables» "x@7")), σ (.n (val% «verify_tables» "x@8"))] ++ ([x0, x1] ++ ([x2, x3] ++ ([x4, x5] ++
          [])))) ++ ([σ (.n (val% «verify_tables» "x@9"))] ++ ([] ++ []))) by simp]
    unfold bytecodeShare
    exact hS.bind (hR0.bind (hv.bind (hq.bind (runsTo_ret _ _))))

end
end LeanVM.Guest.B1.Tables
