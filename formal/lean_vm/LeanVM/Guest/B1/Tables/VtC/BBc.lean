/-
  LeanVM.Guest.B1.Tables.VtC.BBc

  `verify_tables`' bytecode share on the honest valuation, on a free reader: its two permutations, the
  share's words read, its slot sumcheck's three `opening_tail_round` calls, the slot point stored in
  `bc_point`, the value read, the weights' fold and the closing check.
-/

module

import LeanVM.Guest.B1.Tables.VtC.BGlue
public import LeanVM.Guest.B1.Tables.Vt.BcShare
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Fs.TailRoundP
import LeanVM.Guest.B1.Fs.TailRound
import LeanVM.Guest.Value.Bits

/-!
# The bytecode share, honestly

`vtB_bc`: on a free reader, every statement of the bytecode share (`1329 ..< 1428`) holds when the
memory holds its stream words, the slot point at `bc_point` (`vtBcSlots`, the challenges the
permutation and the three tail rounds return) and the sixteen slot weights at `fp_w`, the tail
rounds' returns are their meaning, and the last claim is the accepted one,
`dot (eqKernel point) weights · value`. The permutations hold by the free reader; the claim's fold
of the weights is `dot (eqKernel point) weights` (`multilinearEval_eq_dot`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (multilinearEval_eq_dot)

@[expose] public section

/-- The bytecode share's statements `1329 ..< 1428` evaluation alone does not settle: its two
permutations, its stream reads, its slot point's stores and reads, its weights' reads, its three
`opening_tail_round` calls and its closing check. -/
def vtBcRest : List Stmt :=
  [.atom (.keccak [.n (val% «verify_tables» "rate[0]@1"), .n (val% «verify_tables» "rate[1]@1"), .n (val% «verify_tables» "rate[2]@1"), .n (val% «verify_tables» "rate[3]@1"), .n (val% «verify_tables» "rate[4]@1"), .n (val% «verify_tables» "rate[5]@1"), .n (val% «verify_tables» "rate[6]@1"), .n (val% «verify_tables» "rate[7]@1"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "fs0")) [.n (val% «verify_tables» "nxt[0]@1"), .n (val% «verify_tables» "nxt[1]@1"), .n (val% «verify_tables» "nxt[2]@1")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })),
    .atom (.load (.n (val% «verify_tables» "x@5")) (.n (val% «verify_tables» "cursor@1")) 4),
    .atom (.load (.n (val% «verify_tables» "x@6")) (.n (val% «verify_tables» "cursor@1")) 5),
    .atom (.load (.n (val% «verify_tables» "x@7")) (.n (val% «verify_tables» "cursor@1")) 6),
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"), .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"), .n (val% «verify_tables» "rate[4]@2"), .n (val% «verify_tables» "rate[5]@2"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "nxt[2]@1")) [.n (val% «verify_tables» "nxt[0]@2"), .n (val% «verify_tables» "nxt[1]@2"), .n (val% «verify_tables» "nxt[2]@2")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })),
    .atom (.load (.n (val% «verify_tables» "nxt[0]@2")) (.n (val% «verify_tables» "bc_point")) 0),
    .call 9 [.n (val% «verify_tables» "nxt[2]@2"), .n (val% «verify_tables» "bfs0@1~5"), .n (val% «verify_tables» "bc_claim@1"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")],
    .atom (.load (.n (val% «verify_tables» "bc_r@1")) (.n (val% «verify_tables» "bc_point")) 1),
    .call 9 [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")],
    .atom (.load (.n (val% «verify_tables» "bc_r@2")) (.n (val% «verify_tables» "bc_point")) 2),
    .call 9 [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")],
    .atom (.load (.n (val% «verify_tables» "bc_r@3")) (.n (val% «verify_tables» "bc_point")) 3),
    .atom (.load (.n (val% «verify_tables» "x@8")) (.n (val% «verify_tables» "cursor@4")) 0),
    .atom (.load (.n (val% «verify_tables» "r0")) (.n (val% «verify_tables» "bc_point")) 0),
    .atom (.load (.n (val% «verify_tables» "w_lo@1")) (.n (val% «verify_tables» "fp_w")) 0),
    .atom (.load (.n (val% «verify_tables» "s42.u0.s1#0")) (.n (val% «verify_tables» "fp_w")) 1),
    .atom (.load (.n (val% «verify_tables» "w_lo@2")) (.n (val% «verify_tables» "fp_w")) 2),
    .atom (.load (.n (val% «verify_tables» "s42.u1.s1#0")) (.n (val% «verify_tables» "fp_w")) 3),
    .atom (.load (.n (val% «verify_tables» "w_lo@3")) (.n (val% «verify_tables» "fp_w")) 4),
    .atom (.load (.n (val% «verify_tables» "s42.u2.s1#0")) (.n (val% «verify_tables» "fp_w")) 5),
    .atom (.load (.n (val% «verify_tables» "w_lo@4")) (.n (val% «verify_tables» "fp_w")) 6),
    .atom (.load (.n (val% «verify_tables» "s42.u3.s1#0")) (.n (val% «verify_tables» "fp_w")) 7),
    .atom (.load (.n (val% «verify_tables» "w_lo@5")) (.n (val% «verify_tables» "fp_w")) 8),
    .atom (.load (.n (val% «verify_tables» "s42.u4.s1#0")) (.n (val% «verify_tables» "fp_w")) 9),
    .atom (.load (.n (val% «verify_tables» "w_lo@6")) (.n (val% «verify_tables» "fp_w")) 10),
    .atom (.load (.n (val% «verify_tables» "s42.u5.s1#0")) (.n (val% «verify_tables» "fp_w")) 11),
    .atom (.load (.n (val% «verify_tables» "w_lo@7")) (.n (val% «verify_tables» "fp_w")) 12),
    .atom (.load (.n (val% «verify_tables» "s42.u6.s1#0")) (.n (val% «verify_tables» "fp_w")) 13),
    .atom (.load (.n (val% «verify_tables» "w_lo@8")) (.n (val% «verify_tables» "fp_w")) 14),
    .atom (.load (.n (val% «verify_tables» "s42.u7.s1#0")) (.n (val% «verify_tables» "fp_w")) 15),
    .atom (.load (.n (val% «verify_tables» "rj@1")) (.n (val% «verify_tables» "bc_point")) 1),
    .atom (.load (.n (val% «verify_tables» "rj@2")) (.n (val% «verify_tables» "bc_point")) 2),
    .atom (.load (.n (val% «verify_tables» "rj@3")) (.n (val% «verify_tables» "bc_point")) 3),
    .atom (.assertEq (.n (val% «verify_tables» "bc_claim@4")) (.n (val% «verify_tables» "s44#0")))]

theorem vtBcRest_check :
    stmtsEqb (((vtAt 1329).take 99).filter (fun s ↦ !autoB s)) vtBcRest = true := by
  decide +kernel

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

local notation "σv" => vtσ rd wo args

theorem vt_addAt (hl : args.length = 18) (n : ℕ) {d x y : V}
    (heq : stmtsEqb [.atom (.add d x y)] ((vtAt n).take 1) = true) : σv d = σv x + σv y :=
  vt_goodAt (rd := rd) (w := wo) hl n _ heq

/-- A read of a word the memory holds. -/
theorem vtB_readEx (hl : args.length = 18) {d p : V} {off : ℕ}
    (hs : Stmt.atom (.load d p off) ∈ vtPre) (hS : Atom.load d p off ∉ vtSL)
    (hm : ∃ v, LoadHolds rd (σv p) off v) : VSH (coreProgram.Rel rd) rd σv (.atom (.load d p off)) := by
  obtain ⟨v, hv⟩ := hm
  exact (vtB_readM hl hs hS hv).2

set_option maxRecDepth 10000 in
/-- **The bytecode share, honestly**, on a free reader: with the stream holding the share's three
words and its value, `bc_point` holding the slot point, `fp_w` the sixteen slot weights, the three
`opening_tail_round` calls' returns their meaning, and the last claim the accepted one, statements
`1329 ..< 1428` hold. -/
theorem vtB_bc (hf : rd.free = true) (hl : args.length = 18)
    (hx : ∀ o ∈ [4, 5, 6], ∃ v, LoadHolds rd (σv (.n (val% «verify_tables» "cursor@1"))) o v)
    (h8 : ∃ v, LoadHolds rd (σv (.n (val% «verify_tables» "cursor@4"))) 0 v)
    (hpt : ReadsAt rd (σv (.n (val% «verify_tables» "bc_point"))) (vtBcSlots σv))
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σv (.n (val% «verify_tables» "fp_w"))) weights)
    (hT1 : MeaningOpeningTailRound rd [σv (.n (val% «verify_tables» "nxt[2]@2")), σv (.n (val% «verify_tables» "bfs0@1~5")), σv (.n (val% «verify_tables» "bc_claim@1")), σv (.n (val% «verify_tables» "tabs"))]
      [σv (.n (val% «verify_tables» "bfs0@1")), σv (.n (val% «verify_tables» "cursor@2")), σv (.n (val% «verify_tables» "bc_claim@2")), σv (.n (val% «verify_tables» "bc_r@1"))])
    (hT2 : MeaningOpeningTailRound rd [σv (.n (val% «verify_tables» "bfs0@1")), σv (.n (val% «verify_tables» "cursor@2")), σv (.n (val% «verify_tables» "bc_claim@2")), σv (.n (val% «verify_tables» "tabs"))]
      [σv (.n (val% «verify_tables» "bfs0@2")), σv (.n (val% «verify_tables» "cursor@3")), σv (.n (val% «verify_tables» "bc_claim@3")), σv (.n (val% «verify_tables» "bc_r@2"))])
    (hT3 : MeaningOpeningTailRound rd [σv (.n (val% «verify_tables» "bfs0@2")), σv (.n (val% «verify_tables» "cursor@3")), σv (.n (val% «verify_tables» "bc_claim@3")), σv (.n (val% «verify_tables» "tabs"))]
      [σv (.n (val% «verify_tables» "bfs0@3")), σv (.n (val% «verify_tables» "cursor@4")), σv (.n (val% «verify_tables» "bc_claim@4")), σv (.n (val% «verify_tables» "bc_r@3"))])
    (hacc : σv (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcSlots σv)) weights * σv (.n (val% «verify_tables» "x@8"))) :
    ∀ s ∈ (vtPre.drop 1329).take 99, VSH (coreProgram.Rel rd) rd σv s := by
  have hw : ∀ i (hi : i < 16), LoadHolds rd (σv (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hW i (by omega)
  have l1361 := (vt_readAt (rd := rd) (w := wo) hl 1361 (d := .n (val% «verify_tables» "r0")) (p := .n (val% «verify_tables» "bc_point")) (off := 0)
    (by decide +kernel) (by decide +kernel) (hpt 0 (by simp [vtBcSlots]))).1
  have l1362 := (vt_readAt (rd := rd) (w := wo) hl 1362 (d := .n (val% «verify_tables» "w_lo@1")) (p := .n (val% «verify_tables» "fp_w")) (off := 0)
    (by decide +kernel) (by decide +kernel) (hw 0 (by norm_num))).1
  have l1363 := (vt_readAt (rd := rd) (w := wo) hl 1363 (d := .n (val% «verify_tables» "s42.u0.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 1)
    (by decide +kernel) (by decide +kernel) (hw 1 (by norm_num))).1
  have l1367 := (vt_readAt (rd := rd) (w := wo) hl 1367 (d := .n (val% «verify_tables» "w_lo@2")) (p := .n (val% «verify_tables» "fp_w")) (off := 2)
    (by decide +kernel) (by decide +kernel) (hw 2 (by norm_num))).1
  have l1368 := (vt_readAt (rd := rd) (w := wo) hl 1368 (d := .n (val% «verify_tables» "s42.u1.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 3)
    (by decide +kernel) (by decide +kernel) (hw 3 (by norm_num))).1
  have l1372 := (vt_readAt (rd := rd) (w := wo) hl 1372 (d := .n (val% «verify_tables» "w_lo@3")) (p := .n (val% «verify_tables» "fp_w")) (off := 4)
    (by decide +kernel) (by decide +kernel) (hw 4 (by norm_num))).1
  have l1373 := (vt_readAt (rd := rd) (w := wo) hl 1373 (d := .n (val% «verify_tables» "s42.u2.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 5)
    (by decide +kernel) (by decide +kernel) (hw 5 (by norm_num))).1
  have l1377 := (vt_readAt (rd := rd) (w := wo) hl 1377 (d := .n (val% «verify_tables» "w_lo@4")) (p := .n (val% «verify_tables» "fp_w")) (off := 6)
    (by decide +kernel) (by decide +kernel) (hw 6 (by norm_num))).1
  have l1378 := (vt_readAt (rd := rd) (w := wo) hl 1378 (d := .n (val% «verify_tables» "s42.u3.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 7)
    (by decide +kernel) (by decide +kernel) (hw 7 (by norm_num))).1
  have l1382 := (vt_readAt (rd := rd) (w := wo) hl 1382 (d := .n (val% «verify_tables» "w_lo@5")) (p := .n (val% «verify_tables» "fp_w")) (off := 8)
    (by decide +kernel) (by decide +kernel) (hw 8 (by norm_num))).1
  have l1383 := (vt_readAt (rd := rd) (w := wo) hl 1383 (d := .n (val% «verify_tables» "s42.u4.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 9)
    (by decide +kernel) (by decide +kernel) (hw 9 (by norm_num))).1
  have l1387 := (vt_readAt (rd := rd) (w := wo) hl 1387 (d := .n (val% «verify_tables» "w_lo@6")) (p := .n (val% «verify_tables» "fp_w")) (off := 10)
    (by decide +kernel) (by decide +kernel) (hw 10 (by norm_num))).1
  have l1388 := (vt_readAt (rd := rd) (w := wo) hl 1388 (d := .n (val% «verify_tables» "s42.u5.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 11)
    (by decide +kernel) (by decide +kernel) (hw 11 (by norm_num))).1
  have l1392 := (vt_readAt (rd := rd) (w := wo) hl 1392 (d := .n (val% «verify_tables» "w_lo@7")) (p := .n (val% «verify_tables» "fp_w")) (off := 12)
    (by decide +kernel) (by decide +kernel) (hw 12 (by norm_num))).1
  have l1393 := (vt_readAt (rd := rd) (w := wo) hl 1393 (d := .n (val% «verify_tables» "s42.u6.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 13)
    (by decide +kernel) (by decide +kernel) (hw 13 (by norm_num))).1
  have l1397 := (vt_readAt (rd := rd) (w := wo) hl 1397 (d := .n (val% «verify_tables» "w_lo@8")) (p := .n (val% «verify_tables» "fp_w")) (off := 14)
    (by decide +kernel) (by decide +kernel) (hw 14 (by norm_num))).1
  have l1398 := (vt_readAt (rd := rd) (w := wo) hl 1398 (d := .n (val% «verify_tables» "s42.u7.s1#0")) (p := .n (val% «verify_tables» "fp_w")) (off := 15)
    (by decide +kernel) (by decide +kernel) (hw 15 (by norm_num))).1
  have l1402 := (vt_readAt (rd := rd) (w := wo) hl 1402 (d := .n (val% «verify_tables» "rj@1")) (p := .n (val% «verify_tables» "bc_point")) (off := 1)
    (by decide +kernel) (by decide +kernel) (hpt 1 (by simp [vtBcSlots]))).1
  have l1415 := (vt_readAt (rd := rd) (w := wo) hl 1415 (d := .n (val% «verify_tables» "rj@2")) (p := .n (val% «verify_tables» "bc_point")) (off := 2)
    (by decide +kernel) (by decide +kernel) (hpt 2 (by simp [vtBcSlots]))).1
  have l1422 := (vt_readAt (rd := rd) (w := wo) hl 1422 (d := .n (val% «verify_tables» "rj@3")) (p := .n (val% «verify_tables» "bc_point")) (off := 3)
    (by decide +kernel) (by decide +kernel) (hpt 3 (by simp [vtBcSlots]))).1
  have a1364 := vt_addAt (rd := rd) (wo := wo) hl 1364 (d := .n (val% «verify_tables» "s42.u0.s1#1")) (x := .n (val% «verify_tables» "w_lo@1")) (y := .n (val% «verify_tables» "s42.u0.s1#0")) (by decide +kernel)
  have a1365 := vt_mulAt (rd := rd) (w := wo) hl 1365 (d := val% «verify_tables» "s42.u0.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u0.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1366 := vt_addAt (rd := rd) (wo := wo) hl 1366 (d := .n (val% «verify_tables» "w_fold[0]")) (x := .n (val% «verify_tables» "w_lo@1")) (y := .n (val% «verify_tables» "s42.u0.s1#2")) (by decide +kernel)
  have a1369 := vt_addAt (rd := rd) (wo := wo) hl 1369 (d := .n (val% «verify_tables» "s42.u1.s1#1")) (x := .n (val% «verify_tables» "w_lo@2")) (y := .n (val% «verify_tables» "s42.u1.s1#0")) (by decide +kernel)
  have a1370 := vt_mulAt (rd := rd) (w := wo) hl 1370 (d := val% «verify_tables» "s42.u1.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u1.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1371 := vt_addAt (rd := rd) (wo := wo) hl 1371 (d := .n (val% «verify_tables» "w_fold[1]")) (x := .n (val% «verify_tables» "w_lo@2")) (y := .n (val% «verify_tables» "s42.u1.s1#2")) (by decide +kernel)
  have a1374 := vt_addAt (rd := rd) (wo := wo) hl 1374 (d := .n (val% «verify_tables» "s42.u2.s1#1")) (x := .n (val% «verify_tables» "w_lo@3")) (y := .n (val% «verify_tables» "s42.u2.s1#0")) (by decide +kernel)
  have a1375 := vt_mulAt (rd := rd) (w := wo) hl 1375 (d := val% «verify_tables» "s42.u2.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u2.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1376 := vt_addAt (rd := rd) (wo := wo) hl 1376 (d := .n (val% «verify_tables» "w_fold[2]")) (x := .n (val% «verify_tables» "w_lo@3")) (y := .n (val% «verify_tables» "s42.u2.s1#2")) (by decide +kernel)
  have a1379 := vt_addAt (rd := rd) (wo := wo) hl 1379 (d := .n (val% «verify_tables» "s42.u3.s1#1")) (x := .n (val% «verify_tables» "w_lo@4")) (y := .n (val% «verify_tables» "s42.u3.s1#0")) (by decide +kernel)
  have a1380 := vt_mulAt (rd := rd) (w := wo) hl 1380 (d := val% «verify_tables» "s42.u3.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u3.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1381 := vt_addAt (rd := rd) (wo := wo) hl 1381 (d := .n (val% «verify_tables» "w_fold[3]")) (x := .n (val% «verify_tables» "w_lo@4")) (y := .n (val% «verify_tables» "s42.u3.s1#2")) (by decide +kernel)
  have a1384 := vt_addAt (rd := rd) (wo := wo) hl 1384 (d := .n (val% «verify_tables» "s42.u4.s1#1")) (x := .n (val% «verify_tables» "w_lo@5")) (y := .n (val% «verify_tables» "s42.u4.s1#0")) (by decide +kernel)
  have a1385 := vt_mulAt (rd := rd) (w := wo) hl 1385 (d := val% «verify_tables» "s42.u4.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u4.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1386 := vt_addAt (rd := rd) (wo := wo) hl 1386 (d := .n (val% «verify_tables» "w_fold[4]")) (x := .n (val% «verify_tables» "w_lo@5")) (y := .n (val% «verify_tables» "s42.u4.s1#2")) (by decide +kernel)
  have a1389 := vt_addAt (rd := rd) (wo := wo) hl 1389 (d := .n (val% «verify_tables» "s42.u5.s1#1")) (x := .n (val% «verify_tables» "w_lo@6")) (y := .n (val% «verify_tables» "s42.u5.s1#0")) (by decide +kernel)
  have a1390 := vt_mulAt (rd := rd) (w := wo) hl 1390 (d := val% «verify_tables» "s42.u5.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u5.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1391 := vt_addAt (rd := rd) (wo := wo) hl 1391 (d := .n (val% «verify_tables» "w_fold[5]")) (x := .n (val% «verify_tables» "w_lo@6")) (y := .n (val% «verify_tables» "s42.u5.s1#2")) (by decide +kernel)
  have a1394 := vt_addAt (rd := rd) (wo := wo) hl 1394 (d := .n (val% «verify_tables» "s42.u6.s1#1")) (x := .n (val% «verify_tables» "w_lo@7")) (y := .n (val% «verify_tables» "s42.u6.s1#0")) (by decide +kernel)
  have a1395 := vt_mulAt (rd := rd) (w := wo) hl 1395 (d := val% «verify_tables» "s42.u6.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u6.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1396 := vt_addAt (rd := rd) (wo := wo) hl 1396 (d := .n (val% «verify_tables» "w_fold[6]")) (x := .n (val% «verify_tables» "w_lo@7")) (y := .n (val% «verify_tables» "s42.u6.s1#2")) (by decide +kernel)
  have a1399 := vt_addAt (rd := rd) (wo := wo) hl 1399 (d := .n (val% «verify_tables» "s42.u7.s1#1")) (x := .n (val% «verify_tables» "w_lo@8")) (y := .n (val% «verify_tables» "s42.u7.s1#0")) (by decide +kernel)
  have a1400 := vt_mulAt (rd := rd) (w := wo) hl 1400 (d := val% «verify_tables» "s42.u7.s1#2") (x := val% «verify_tables» "r0") (y := val% «verify_tables» "s42.u7.s1#1") (by decide) (by decide) (by decide +kernel)
  have a1401 := vt_addAt (rd := rd) (wo := wo) hl 1401 (d := .n (val% «verify_tables» "w_fold[7]")) (x := .n (val% «verify_tables» "w_lo@8")) (y := .n (val% «verify_tables» "s42.u7.s1#2")) (by decide +kernel)
  have a1403 := vt_addAt (rd := rd) (wo := wo) hl 1403 (d := .n (val% «verify_tables» "s43.u1.s1.u0.s2#0")) (x := .n (val% «verify_tables» "w_fold[0]")) (y := .n (val% «verify_tables» "w_fold[1]")) (by decide +kernel)
  have a1404 := vt_mulAt (rd := rd) (w := wo) hl 1404 (d := val% «verify_tables» "s43.u1.s1.u0.s2#1") (x := val% «verify_tables» "rj@1") (y := val% «verify_tables» "s43.u1.s1.u0.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1405 := vt_addAt (rd := rd) (wo := wo) hl 1405 (d := .n (val% «verify_tables» "w_fold[8]")) (x := .n (val% «verify_tables» "w_fold[0]")) (y := .n (val% «verify_tables» "s43.u1.s1.u0.s2#1")) (by decide +kernel)
  have a1406 := vt_addAt (rd := rd) (wo := wo) hl 1406 (d := .n (val% «verify_tables» "s43.u1.s1.u1.s2#0")) (x := .n (val% «verify_tables» "w_fold[2]")) (y := .n (val% «verify_tables» "w_fold[3]")) (by decide +kernel)
  have a1407 := vt_mulAt (rd := rd) (w := wo) hl 1407 (d := val% «verify_tables» "s43.u1.s1.u1.s2#1") (x := val% «verify_tables» "rj@1") (y := val% «verify_tables» "s43.u1.s1.u1.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1408 := vt_addAt (rd := rd) (wo := wo) hl 1408 (d := .n (val% «verify_tables» "w_fold[9]")) (x := .n (val% «verify_tables» "w_fold[2]")) (y := .n (val% «verify_tables» "s43.u1.s1.u1.s2#1")) (by decide +kernel)
  have a1409 := vt_addAt (rd := rd) (wo := wo) hl 1409 (d := .n (val% «verify_tables» "s43.u1.s1.u2.s2#0")) (x := .n (val% «verify_tables» "w_fold[4]")) (y := .n (val% «verify_tables» "w_fold[5]")) (by decide +kernel)
  have a1410 := vt_mulAt (rd := rd) (w := wo) hl 1410 (d := val% «verify_tables» "s43.u1.s1.u2.s2#1") (x := val% «verify_tables» "rj@1") (y := val% «verify_tables» "s43.u1.s1.u2.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1411 := vt_addAt (rd := rd) (wo := wo) hl 1411 (d := .n (val% «verify_tables» "w_fold[10]")) (x := .n (val% «verify_tables» "w_fold[4]")) (y := .n (val% «verify_tables» "s43.u1.s1.u2.s2#1")) (by decide +kernel)
  have a1412 := vt_addAt (rd := rd) (wo := wo) hl 1412 (d := .n (val% «verify_tables» "s43.u1.s1.u3.s2#0")) (x := .n (val% «verify_tables» "w_fold[6]")) (y := .n (val% «verify_tables» "w_fold[7]")) (by decide +kernel)
  have a1413 := vt_mulAt (rd := rd) (w := wo) hl 1413 (d := val% «verify_tables» "s43.u1.s1.u3.s2#1") (x := val% «verify_tables» "rj@1") (y := val% «verify_tables» "s43.u1.s1.u3.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1414 := vt_addAt (rd := rd) (wo := wo) hl 1414 (d := .n (val% «verify_tables» "w_fold[11]")) (x := .n (val% «verify_tables» "w_fold[6]")) (y := .n (val% «verify_tables» "s43.u1.s1.u3.s2#1")) (by decide +kernel)
  have a1416 := vt_addAt (rd := rd) (wo := wo) hl 1416 (d := .n (val% «verify_tables» "s43.u2.s1.u0.s2#0")) (x := .n (val% «verify_tables» "w_fold[8]")) (y := .n (val% «verify_tables» "w_fold[9]")) (by decide +kernel)
  have a1417 := vt_mulAt (rd := rd) (w := wo) hl 1417 (d := val% «verify_tables» "s43.u2.s1.u0.s2#1") (x := val% «verify_tables» "rj@2") (y := val% «verify_tables» "s43.u2.s1.u0.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1418 := vt_addAt (rd := rd) (wo := wo) hl 1418 (d := .n (val% «verify_tables» "w_fold[12]")) (x := .n (val% «verify_tables» "w_fold[8]")) (y := .n (val% «verify_tables» "s43.u2.s1.u0.s2#1")) (by decide +kernel)
  have a1419 := vt_addAt (rd := rd) (wo := wo) hl 1419 (d := .n (val% «verify_tables» "s43.u2.s1.u1.s2#0")) (x := .n (val% «verify_tables» "w_fold[10]")) (y := .n (val% «verify_tables» "w_fold[11]")) (by decide +kernel)
  have a1420 := vt_mulAt (rd := rd) (w := wo) hl 1420 (d := val% «verify_tables» "s43.u2.s1.u1.s2#1") (x := val% «verify_tables» "rj@2") (y := val% «verify_tables» "s43.u2.s1.u1.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1421 := vt_addAt (rd := rd) (wo := wo) hl 1421 (d := .n (val% «verify_tables» "w_fold[13]")) (x := .n (val% «verify_tables» "w_fold[10]")) (y := .n (val% «verify_tables» "s43.u2.s1.u1.s2#1")) (by decide +kernel)
  have a1423 := vt_addAt (rd := rd) (wo := wo) hl 1423 (d := .n (val% «verify_tables» "s43.u3.s1.u0.s2#0")) (x := .n (val% «verify_tables» "w_fold[12]")) (y := .n (val% «verify_tables» "w_fold[13]")) (by decide +kernel)
  have a1424 := vt_mulAt (rd := rd) (w := wo) hl 1424 (d := val% «verify_tables» "s43.u3.s1.u0.s2#1") (x := val% «verify_tables» "rj@3") (y := val% «verify_tables» "s43.u3.s1.u0.s2#0") (by decide) (by decide) (by decide +kernel)
  have a1425 := vt_addAt (rd := rd) (wo := wo) hl 1425 (d := .n (val% «verify_tables» "w_fold[14]")) (x := .n (val% «verify_tables» "w_fold[12]")) (y := .n (val% «verify_tables» "s43.u3.s1.u0.s2#1")) (by decide +kernel)
  have a1426 := vt_mulAt (rd := rd) (w := wo) hl 1426 (d := val% «verify_tables» "s44#0") (x := val% «verify_tables» "w_fold[14]") (y := val% «verify_tables» "x@8") (by decide) (by decide) (by decide +kernel)
  have hfold : σv (.n (val% «verify_tables» "s44#0")) = dot (eqKernel (vtBcSlots σv)) weights * σv (.n (val% «verify_tables» "x@8")) := by
    have ef : σv (.n (val% «verify_tables» "w_fold[14]")) = multilinearEval ((List.range 16).map fun i ↦ weights.getD i 0)
        (vtBcSlots σv) := by
      simp only [a1364, a1365, a1366, a1369, a1370, a1371, a1374, a1375, a1376, a1379, a1380, a1381, a1384, a1385, a1386, a1389, a1390, a1391, a1394, a1395, a1396, a1399, a1400, a1401, a1403, a1404, a1405, a1406, a1407, a1408, a1409, a1410, a1411, a1412, a1413, a1414, a1416, a1417, a1418, a1419, a1420, a1421, a1423, a1424, a1425, l1361, l1362, l1363, l1367, l1368, l1372, l1373, l1377, l1378, l1382, l1383, l1387, l1388, l1392, l1393, l1397, l1398, l1402, l1415, l1422]
      simp only [vtBcSlots, multilinearEval, List.range_succ, List.range_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.foldl_cons,
        List.foldl_nil, foldPairs, List.headD_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      ring
    rw [a1426, ef, ← vt_list16 weights hwl, multilinearEval_eq_dot weights _ hwl rfl]
  refine vt_blockR hl 1329 99 vtBcRest vtBcRest_check fun s hs hm ↦ ?_
  simp only [vtBcRest, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vtB_keccakAt (wo := wo) hf hl 1329 (by decide +kernel)
  · exact vtB_readEx hl hm (by decide +kernel) (hx 4 (by simp))
  · exact vtB_readEx hl hm (by decide +kernel) (hx 5 (by simp))
  · exact vtB_readEx hl hm (by decide +kernel) (hx 6 (by simp))
  · exact vtB_keccakAt (wo := wo) hf hl 1342 (by decide +kernel)
  · show LoadHolds rd _ _ _
    simpa [vtBcSlots] using hpt 0 (by simp [vtBcSlots])
  · exact (opening_tail_round_holds rd _ _).mpr hT1
  · show LoadHolds rd _ _ _
    simpa [vtBcSlots] using hpt 1 (by simp [vtBcSlots])
  · exact (opening_tail_round_holds rd _ _).mpr hT2
  · show LoadHolds rd _ _ _
    simpa [vtBcSlots] using hpt 2 (by simp [vtBcSlots])
  · exact (opening_tail_round_holds rd _ _).mpr hT3
  · show LoadHolds rd _ _ _
    simpa [vtBcSlots] using hpt 3 (by simp [vtBcSlots])
  · exact vtB_readEx hl hm (by decide +kernel) h8
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hpt 0 (by simp [vtBcSlots])⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 0 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 1 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 2 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 3 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 4 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 5 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 6 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 7 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 8 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 9 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 10 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 11 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 12 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 13 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 14 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hw 15 (by norm_num)⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hpt 1 (by simp [vtBcSlots])⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hpt 2 (by simp [vtBcSlots])⟩
  · exact vtB_readEx hl hm (by decide +kernel) ⟨_, hpt 3 (by simp [vtBcSlots])⟩
  · show σv _ + σv _ = 0
    rw [hacc, hfold]; exact e_add_self _

end

end
end LeanVM.Guest.B1.Tables
