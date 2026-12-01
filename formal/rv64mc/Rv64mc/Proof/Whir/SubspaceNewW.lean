/-
  Rv64mc.Proof.Whir.SubspaceNewW

  `<verifier::whir::Subspace>::new(log_n)` computes `Model.SubspaceRust.new` (`FnT`): from `SubspaceNewT.PreT`
  alone (`log_n` anything), it ends with `SubspaceNewT.PostT` and `Subspace.NewPost` (the slot's two vectors fresh,
  the model's roots and their inverses) (`PostW`), writing at most the slot, or the run ends with `a0 = 2`; and so
  its windowed partial contract (`specW`, by `holds_abort_code`). `SubspaceNewT`'s parts re-run with values: the
  roots from `subspace_roots`' functional contract (`SubspaceRootsW.FnT`) at the pointer of their header (`RtsN`),
  the inverses' block holding the first roots' inverses (`K::inv`'s total contract, whose postcondition is the
  value), above the roots' buffer, and both vectors fresh at the exit (`fresh_new`).

  ## Main definitions

  * `RtsN`, `RInvW`, `LInvW`, `FInvW`, `PostW`, `FnT`, `specW`

  ## Main results

  * `fresh_new`, `finW`, `loopW`, `midW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.SubspaceNewT
import Rv64mc.Proof.Whir.SubspaceRootsW
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.SubspaceNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Whir.SubspaceNewT
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)
open Rv64mc.Proof.Whir.SubspaceRootsW (words_call words_store)
open Rv64mc.Gen.Verifier.Whir.Subspace.New (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The roots `rs` at the pointer of their header (`top - 96`): the model's `log_n + 1` roots. -/
def RtsN (top : Word) (n : Nat) (rs : List K) (M : MachineState) : Prop :=
  WordsAt M (M.getMem (top + 18446744073709551520#64)) (kWords rs) ∧ rs.length = n + 1 ∧
    Model.subspaceRootsRust n = some rs

/-- After `subspace_roots` with values. -/
def RInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  RInv env ret top regs m R M ∧ ∃ rs, RtsN top (regs .x11).toNat rs M

/-- The loop's head with values, `j` roots left: the inverses' block `q` above the roots, holding the first
    `log_n + 1 - j` roots' inverses. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m q j R M ∧ ∃ rs, RtsN top (regs .x11).toNat rs M ∧
    (M.getMem (top + 18446744073709551520#64)).toNat + 8 * ((regs .x11).toNat + 1) ≤ q.toNat ∧
    WordsAt M q (kWords ((rs.take ((regs .x11).toNat + 1 - j)).map Model.kInvK))

/-- The exit with values: every root's inverse in the block. -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FInv env ret top regs m q R M ∧ ∃ rs, RtsN top (regs .x11).toNat rs M ∧ WordsAt M q (kWords (rs.map Model.kInvK))

/-- The postcondition: `SubspaceNewT.PostT` and the partial contract's `Subspace.NewPost`. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Whir.Subspace.NewPost env regs m r' m'

/-- **A fresh vector written into a slot**: the header's three words `(c, p, l)` read back at `a`, the buffer `p`
    allocated since the entry, holding `ws`. -/
theorem fresh_vec {env : Env} {m X : MachineState} {a c p l : Word} {ws : List Word}
    (hc : X.getMem a = c) (hp : X.getMem (a + 8#64) = p) (hl : X.getMem (a + 16#64) = l)
    (hlw : ws.length = l.toNat) (hlc : l.toNat ≤ c.toNat) (hc63 : c.toNat < 2 ^ 63) (hw : WordsAt X p ws)
    (hf : (env.next m).toNat ≤ p.toNat ∧ p.toNat + 8 * c.toNat ≤ (env.next X).toNat) :
    FreshVecW env m X a ws := by
  refine ⟨p, c.toNat, ⟨?_, ?_, ?_, by omega, hc63, hw⟩, .inr ⟨hf.1, by simp only [Layouts.K.byteSize]; omega⟩⟩
  · simp only [vecPtr, Layouts.Vec.ptr]; exact hp
  · simp only [vecCap, Layouts.Vec.cap]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [vecLen, Layouts.Vec.len]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, hl, hlw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The exit's memory holds the model's `Subspace`**: both headers stored into the slot `s` (`finMem`), both
    buffers allocated since the entry and kept by the stores, the roots `rs` and their inverses. -/
theorem fresh_new {env : Env} {m M : MachineState} {top s t a b c d v e f : Word} {rs : List K} {n : Nat}
    (hw : InWin env s 48) (ho : env.Owned m top s 48) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (htl : env.stackLimit.toNat ≤ t.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (f0 : (finMem M s t a b c d v e f).getMem s = a) (f8 : (finMem M s t a b c d v e f).getMem (s + 8#64) = b)
    (f16 : (finMem M s t a b c d v e f).getMem (s + 16#64) = c)
    (f24 : (finMem M s t a b c d v e f).getMem (s + 24#64) = d)
    (f32 : (finMem M s t a b c d v e f).getMem (s + 32#64) = e)
    (f40 : (finMem M s t a b c d v e f).getMem (s + 40#64) = f)
    (fn : env.next (finMem M s t a b c d v e f) = env.next M)
    (hR : WordsAt M b (kWords rs)) (hrl : rs.length = n + 1) (hc : c.toNat = n + 1) (hca : c.toNat ≤ a.toNat)
    (ha63 : a.toNat * 8 < 2 ^ 63) (hb : (env.next m).toNat ≤ b.toNat) (hba : b.toNat + 8 * a.toNat ≤ (env.next M).toNat)
    (hI : WordsAt M e (kWords (rs.map Model.kInvK))) (hd : d.toNat = n + 1) (hf : f.toNat = n + 1)
    (he : (env.next m).toNat ≤ e.toNat) (hed : e.toNat + 8 * (n + 1) ≤ (env.next M).toNat) :
    Spec.Whir.Subspace.FreshSubspaceAt env m (finMem M s t a b c d v e f) s ⟨rs, rs.map Model.kInvK⟩ := by
  have hl := hw.lt
  have hlay := env.layout
  have ek : ∀ k : Nat, k < 48 → (s + BitVec.ofNat 64 k).toNat = s.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have e8 := ek 8 (by omega)
  have e16 := ek 16 (by omega)
  have e24 := ek 24 (by omega)
  have e32 := ek 32 (by omega)
  have e40 := ek 40 (by omega)
  -- the buffers lie apart from the slot (owned: below the entry's `NEXT` or on the caller's stack) and from `t`
  have keep : ∀ (p : Word) (k : Nat), (env.next m).toNat ≤ p.toNat → p.toNat + k ≤ env.heapEnd.toNat →
      Keeps M (finMem M s t a b c d v e f) p k := by
    intro p k h1 h2 x hx
    unfold InRange at hx
    have hs : ∀ y : Word, y.toNat = s.toNat ∨ y.toNat = s.toNat + 8 ∨ y.toNat = s.toNat + 16 ∨
        y.toNat = s.toNat + 24 ∨ y.toNat = s.toNat + 32 ∨ y.toNat = s.toNat + 40 → x ≠ y := fun y hy => by
      refine Tactic.ne_of_toNat ?_
      rcases ho.1 with h | h <;> omega
    simp only [finMem]
    rw [MachineState.getMem_setMem_ne (hs _ (by omega)), MachineState.getMem_setMem_ne (hs _ (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (hs _ (by omega)),
      MachineState.getMem_setMem_ne (hs _ (by omega)), MachineState.getMem_setMem_ne (hs _ (by omega)),
      MachineState.getMem_setMem_ne (hs _ (by simp))]
  have hRl : (kWords rs).length = n + 1 := by rw [kWords_length, hrl]
  have hIl : (kWords (rs.map Model.kInvK)).length = n + 1 := by rw [kWords_length, List.length_map, hrl]
  refine ⟨?_, ?_⟩
  · show FreshVecW env m (finMem M s t a b c d v e f) (s + BitVec.ofNat 64 0) (kWords rs)
    rw [show s + BitVec.ofNat 64 0 = s from BitVec.add_zero s]
    exact fresh_vec f0 f8 f16 (by rw [hRl, hc]) hca (by omega) (hR.keep (keep _ _ hb (by rw [hRl]; omega)))
      ⟨hb, by rw [fn]; omega⟩
  · show FreshVecW env m (finMem M s t a b c d v e f) (s + BitVec.ofNat 64 24) (kWords (rs.map Model.kInvK))
    have a8 : s + BitVec.ofNat 64 24 + 8#64 = s + 32#64 := by rw [BitVec.add_assoc]; rfl
    have a16 : s + BitVec.ofNat 64 24 + 16#64 = s + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine fresh_vec (c := d) (p := e) (l := f) f24 (by rw [a8, f32]) (by rw [a16, f40]) (by rw [hIl, hf])
      (by omega) (by omega) (hI.keep (keep _ _ he (by rw [hIl]; omega))) ⟨he, by rw [fn]; omega⟩

-- The epilogue's seven loads read through the six stores into the slot and the frame's store, each disequality
-- proved by the closer from the slot's `Owned`: one run of the executor over them exceeds the default budget
-- (as `SubspaceNewT.fin_ok`, whose steps these are).
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The exit with values**: both headers stored into the slot (the inverses' length `n`), the epilogue, the return;
    the slot holds the model's `Subspace`. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 112 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostW env) (SretOut Layouts.Subspace.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 48) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 48) :
    ∀ q R M, FInvW env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro q R M ⟨hI, rs, ⟨hRw, hrl, hrs⟩, hIw⟩
  obtain ⟨-, -, -, h20, h536, h544, hB, hM, hR⟩ := id hI
  have hlS := hwS.lt
  have hlay := env.layout
  have hnM := hM.next_le
  have hoS' := hoS
  obtain ⟨ho1, -⟩ := hoS
  have hHE := hW.heapEnd_le
  have hnx := hM.1.2.1
  obtain ⟨b1, b2, b3, b4⟩ := id hB
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := id hR
  have e552 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
  obtain ⟨f0, f8, f16, f24, f32, f40, fn, fF⟩ := fin_mem (M := M) (s := regs .x10)
    (t := top + 18446744073709551552#64) (a := M.getMem (top + 18446744073709551512#64))
    (b := M.getMem (top + 18446744073709551520#64)) (c := M.getMem (top + 18446744073709551528#64))
    (d := M.getMem (top + 18446744073709551536#64)) (v := R .x20) (e := M.getMem (top + 18446744073709551544#64))
    (f := R .x20) hwS (by omega) (by omega) (by omega) hM.1 fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Subspace.byteSize]; omega⟩
  have hpost := fresh_new (n := (regs .x11).toNat) hwS hoS' (by omega) (by omega) hnx f0 f8 f16 f24 f32 f40 fn hRw hrl
    r1 (by omega) r3 r4 r6 (by rw [h544]; exact hIw) h536 h20 (by rw [h544]; exact b1) (by rw [h544]; exact b3)
  have hX : True → Spec.Whir.Subspace.NewPost env regs m (fun _ => 0#64)
      (finMem M (regs .x10) (top + 18446744073709551552#64) (M.getMem (top + 18446744073709551512#64))
        (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
        (M.getMem (top + 18446744073709551536#64)) (R .x20) (M.getMem (top + 18446744073709551544#64)) (R .x20)) :=
    fun _ s' h' => by
      simp only [Model.SubspaceRust.new, hrs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h'
      subst h'
      exact hpost
  clear hpost hRw hIw hrs
  have c24 : rvCapAt (regs .x10 + 24#64) = regs .x10 + 24#64 := Runtime.GrowOne.rvCapAt_eq _
  have p0 : rvPtrAt (regs .x10) = regs .x10 + 8#64 := rfl
  have p24 : rvPtrAt (regs .x10 + 24#64) = regs .x10 + 32#64 := by unfold rvPtrAt; rw [BitVec.add_assoc]; rfl
  have l0 : ∀ N, vecLen N (regs .x10) = N.getMem (regs .x10 + 16#64) := fun _ => rfl
  have l24 : ∀ N, vecLen N (regs .x10 + 24#64) = N.getMem (regs .x10 + 40#64) := fun _ => by
    unfold vecLen; rw [BitVec.add_assoc]; rfl
  have v0 : ∀ N, vecPtr N (regs .x10) = N.getMem (regs .x10 + 8#64) := fun _ => rfl
  have v24 : ∀ N, vecPtr N (regs .x10 + 24#64) = N.getMem (regs .x10 + 32#64) := fun _ => by
    unfold vecPtr; rw [BitVec.add_assoc]; rfl
  rv_introT hI
  rv_symT hp with [(by omega : env.stackLimit.toNat + 112 ≤ top.toNat)]
  all_goals first
    | exact (hX trivial)
    | (simp only [Runtime.GrowOne.rvCapAt_eq, p0, p24, f0, fn, Env.Live]
       have h544' := congrArg BitVec.toNat h544
       try simp only [MachineState.getMem_setMem_eq]
       omega)

/-- The inverses' words, one more. -/
theorem inv_succ (rs : List K) (t : Nat) (ht : t < rs.length) :
    kWords ((rs.take (t + 1)).map Model.kInvK) =
      kWords ((rs.take t).map Model.kInvK) ++ [Model.kInv (rs[t]).toBitVec] := by
  unfold kWords
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, Model.kInvK, BF64.toBitVec_ofBitVec]

/-- **The values across a pass of the loop**: `K::inv` (`m1`, keeping what is live), then root `t`'s inverse `v`
    stored at `a`, after the first `t` inverses in the block `q` above the roots: the roots kept, the inverses one
    more. -/
theorem inv_vals {env : Env} {top q a v : Word} {M m1 : MachineState} {rs : List K} {n t : Nat}
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hR : RtsN top n rs M)
    (hsep : (M.getMem (top + 18446744073709551520#64)).toNat + 8 * (n + 1) ≤ q.toNat)
    (hIw : WordsAt M q (kWords ((rs.take t).map Model.kInvK))) (ht : t < n + 1)
    (hq : q.toNat + 8 * (n + 1) ≤ (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551504#64) (fun _ => False) M m1)
    (ha : a.toNat = q.toNat + 8 * t)
    (hrd : (m1.setMem a v).getMem (top + 18446744073709551520#64) = M.getMem (top + 18446744073709551520#64))
    (hv : v = Model.kInv (rs[t]'(by have := hR.2.1; omega)).toBitVec) :
    RtsN top n rs (m1.setMem a v) ∧
      ((m1.setMem a v).getMem (top + 18446744073709551520#64)).toNat + 8 * (n + 1) ≤ q.toNat ∧
      WordsAt (m1.setMem a v) q (kWords ((rs.take (t + 1)).map Model.kInvK)) := by
  obtain ⟨hRw, hrl, hrs⟩ := hR
  have hlt := (env.next M).isLt
  have hil : (kWords ((rs.take t).map Model.kInvK)).length = t := by
    rw [kWords_length, List.length_map, List.length_take]; omega
  refine ⟨⟨?_, hrl, ?_⟩, by rw [hrd]; exact hsep, ?_⟩
  · rw [hrd]
    exact words_store (words_call hRw hf hnx (by rw [kWords_length]; omega) fun _ _ h => h)
      (.inr (by rw [kWords_length]; omega))
  · exact hrs
  · rw [inv_succ rs t (by omega), ← hv]
    exact Runtime.WBufW.push (words_call hIw hf hnx (by rw [hil]; omega) fun _ _ h => h) v (by rw [hil]; exact ha)
      (by rw [hil]; omega)

set_option rv_sym.heap true in
/-- **The loop with values**, from its head: root `t`'s inverse (`K::inv`) stored after the first `t` inverses; back
    to the head, or on to the exit with every inverse. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI : Nat} (hnI : 112 + needI ≤ need) (hinv : Field.KInvT.specT env p L.inv.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word}
    (hfin : ∀ R M, FInvW env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, LInvW env ret top regs m q j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m q) fun j R M hIW ih => ?_
  obtain ⟨hI, rs, hRt, hsep, hIw⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, -, h18, h20, h19, h9, h21, hj1, hjn, h536, h544, hB, hM, hR⟩ := id hI
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := id hR
  obtain ⟨b1, b2, b3, b4⟩ := id hB
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hHE := hW.heapEnd_le
  have hnM := hM.next_le
  have hnx := hM.1.2.1
  have hrl := hRt.2.1
  have htk : (regs .x11).toNat + 1 - j < rs.length := by omega
  have hv : M.getMem (R .x19) = (rs[(regs .x11).toNat + 1 - j]'htk).toBitVec := by
    rw [Runtime.WBufW.get hRt.1 (k := (regs .x11).toNat + 1 - j) (by rw [kWords_length]; omega) (by omega)]
    simp [kWords]
  have hX : True → _ := fun _ => And.intro hRt (And.intro hsep (And.intro hIw hv))
  clear hRt hsep hIw hv
  rv_introT hI
  rv_symT hp stop [104, 118] with [hL, hlim] using [hinv]
  all_goals
    obtain ⟨hM1, hR1, hn1, rd1⟩ := call_ok hlim hM hR hret1_14 keep1_1 hret1_17 hret1_15
    obtain ⟨hM2, hR2, hB2, rd2⟩ := heap_ok (a := R .x21) hlim hM1 hR1 (hB.mono hn1) (by omega) (by omega)
      (Model.kInv (M.getMem (R .x19)))
    have rd : ∀ c : Word, top.toNat - 112 ≤ (top + c).toNat →
        (m1.setMem (R .x21) (Model.kInv (M.getMem (R .x19)))).getMem (top + c) = M.getMem (top + c) :=
      fun c h => by rw [rd2 _ (by omega), rd1 _ h]
    have g536 := rd 18446744073709551536#64 (by tn)
    have g544 := rd 18446744073709551544#64 (by tn)
    have g520 := rd 18446744073709551520#64 (by tn)
    obtain ⟨hRt, hsep, hIw, hv⟩ := hX trivial
    obtain ⟨hRt2, hsep2, hIw2⟩ := inv_vals (t := (regs .x11).toNat + 1 - j) hnx hRt hsep hIw (by omega) (by omega)
      hret1_14 (by omega) g520 (by rw [hv])
  -- back to the head
  · have e8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
    have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by rw [e8]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h18, h20, ?_, ?_, ?_, by omega,
      by omega, by rw [g536]; exact h536, by rw [g544]; exact h544, hB2, hM2, hR2⟩, rs, hRt2, hsep2, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [e8, g520]; omega
    · rw [g520]; exact h9
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show (regs .x11).toNat + 1 - (j - 1) = (regs .x11).toNat + 1 - j + 1 by omega]; exact hIw2
  -- the exit
  · have e8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
    have hj : j = 1 := by
      have := congrArg BitVec.toNat hc; rw [e8] at this; omega
    refine hfin _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h20, by rw [g536]; exact h536,
      by rw [g544]; exact h544, hB2, hM2, hR2⟩, rs, hRt2, ?_⟩
    rw [show (regs .x11).toNat + 1 - j + 1 = rs.length by omega, List.take_length] at hIw2
    exact hIw2

/-- **The roots across the inverses' allocation** (`m2`), their header's three stores and `reserve` (`m3`, writing at
    most the inverses' header): kept, and below the block `q` allocated past them. -/
theorem mid_vals {env : Env} {m M m2 m3 : MachineState} {top q c : Word} {out : Word → Prop} {rs : List K} {n : Nat}
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hRt : RtsN top n rs M) (hR : RT env m top (n + 1) M)
    (hf2 : env.Frame (top + 18446744073709551504#64) (fun _ => False) M m2)
    (hf3 : env.Frame (top + 18446744073709551504#64) out
      (((m2.setMem (top + 18446744073709551536#64) c).setMem (top + 18446744073709551544#64) q).setMem
        (top + 18446744073709551552#64) 0#64) m3)
    (hout : ∀ a, out a → a = top + 18446744073709551536#64 ∨ a = top + 18446744073709551544#64)
    (hq : (env.next M).toNat ≤ q.toNat)
    (hrd : m3.getMem (top + 18446744073709551520#64) = M.getMem (top + 18446744073709551520#64)) :
    RtsN top n rs m3 ∧ (m3.getMem (top + 18446744073709551520#64)).toNat + 8 * (n + 1) ≤ q.toNat := by
  have hlay := env.layout
  obtain ⟨hRw, hrl, hrs⟩ := hRt
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hR
  have hb : (M.getMem (top + 18446744073709551520#64)).toNat + 8 * (kWords rs).length ≤ (env.next M).toNat := by
    rw [kWords_length]; omega
  have e1 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by tn
  have e2 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := by tn
  have e3 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
  have hn2 := hf2.1
  have hx2 := hf2.2.1
  have w2 := words_call hRw hf2 hnx hb fun _ _ h => h
  have w3 := words_store (words_store (words_store w2 (c := top + 18446744073709551536#64) (v := c)
    (.inr (by omega))) (c := top + 18446744073709551544#64) (v := q) (.inr (by omega)))
    (c := top + 18446744073709551552#64) (v := 0#64) (.inr (by omega))
  have hn3 : env.next (((m2.setMem (top + 18446744073709551536#64) c).setMem (top + 18446744073709551544#64)
      q).setMem (top + 18446744073709551552#64) 0#64) = env.next m2 := by
    rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
  refine ⟨⟨?_, hrl, hrs⟩, by rw [hrd]; omega⟩
  rw [hrd]
  refine words_call w3 hf3 (by rw [hn3]; exact hx2) (by rw [hn3]; omega) fun b hb' ho => ?_
  unfold InRange at hb'
  rw [kWords_length] at hb'
  rcases hout b ho with rfl | rfl <;> omega

set_option rv_sym.heap true in
/-- **After `subspace_roots` with values**: as `SubspaceNewT.mid`, the roots kept across the inverses' allocation
    and `reserve`, the block above them, no inverse yet. -/
theorem midW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR : Nat} (hnA : 112 + needA ≤ need) (hnH : 112 + needH ≤ need) (hnR : 112 + needR ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hl : ∀ q R M, LInvW env ret top regs m q ((regs .x11).toNat + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, rs, hRt⟩
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hlay := env.layout
  obtain ⟨-, -, -, hM, hR⟩ := id hI
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := id hR
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hHE := hW.heapEnd_le
  have hge := hW.next_ge
  have hnM := hM.next_le
  have hnx := hM.1.2.1
  have hX : True → _ := fun _ => hRt
  clear hRt
  rv_introT hI
  rv_symT hp stop [104, 118] with [hL, hlim] using [hac, hhe, hres]
  all_goals
    have h3 : (M.getMem (top + 18446744073709551528#64) <<< 3).toNat = 8 * (M.getMem
      (top + 18446744073709551528#64)).toNat := shl3 (by omega)
  -- `n = 0`, `n * 8 = 0`, `n` words past `2^63` bytes: refuted
  all_goals
    try first
    | (have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega)
    | (have := congrArg BitVec.toNat hc_1; simp only [BitVec.toNat_ofNat] at this; omega)
    | (have := congrArg BitVec.toNat hc_2; simp only [BitVec.toNat_ofNat] at this; omega)
  all_goals
    obtain ⟨hM2, hR2, hn2, rd2⟩ := call_ok hlim hM hR hret2_14 keep2_1 hret2_19 hret2_15
    obtain ⟨hM2', hR2', s1, s2, s3, sn, s520⟩ := hdr_stores (c := M.getMem (top + 18446744073709551528#64))
      (q := r2 .x10) hlim hM2 hR2
    obtain ⟨bc, bp, -, -, -⟩ := hdrI top M
  -- `reserve(n)`'s precondition
  · rw [bc, bp, s1, s2]; exact .inr (by unfold Env.Live; rw [sn]; omega)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc, s1]; omega
  · rw [bc, bp, s1, s2]; exact .inr ⟨by omega, by unfold Env.Live; rw [sn]; omega, hret2_17⟩
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc, s1]; omega
  -- the loop's head
  · obtain ⟨hM3, hR3, hn3, g536, g544, g552, g520⟩ := res_ok (k := (M.getMem (top + 18446744073709551528#64)).toNat)
      hlim hM2' hR2' hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_25 hret3_15 hret3_16 hret3_17 (by rw [s1, s3]; simp)
    obtain ⟨hRt3, hsep3⟩ := mid_vals hlim hnx (hX trivial) hR hret2_14 hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) (by omega) (by rw [g520, s520, rd2 _ (by tn)])
    rw [sn] at hn3
    rw [g552, s3, g544, s2]
    refine hl (r2 .x10) _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _,
      ?_, by rw [g544, s2], ⟨by omega, by omega, by omega, hret2_17⟩, hM3, hR3⟩, rs, hRt3, hsep3, ?_⟩
    all_goals try simp only [Tactic.rf]
    · omega
    · rw [BitVec.add_zero]; omega
    · rw [g520, s520, rd2 _ (by tn)]
    · rw [g520, s520, rd2 _ (by tn), BitVec.toNat_add, h3]; omega
    · rw [BitVec.zero_shiftLeft, BitVec.add_zero]
    · rw [g536, s1]; omega
    · rw [Nat.sub_self, List.take_zero, List.map_nil]; exact Runtime.WBufW.nil (BitVec.isLt _)

set_option rv_sym.heap true in
/-- The steps, over `PreT`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needA needH needR needI : Nat} (hnS : 112 + needS ≤ need) (hnA : 112 + needA ≤ need)
    (hnH : 112 + needH ≤ need) (hnR : 112 + needR ≤ need) (hnI : 112 + needI ≤ need)
    (hroots : SubspaceRootsW.FnT env p L.subspaceRoots.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hinv : Field.KInvT.specT env p L.inv.idx needI) :
    HoldsT env p i need (PreT env) (PostW env) (SretOut Layouts.Subspace.byteSize) (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 112 ≤ top.toNat)]
  have hfin := finW env p i L hp (by omega : 112 ≤ need) hk hpre_3 hpre_10 hpre_11 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hmid := midW env p i L hp hL hnA hnH hnR hal hhe hres hstop hpre_3 hpre_10 hpre_11
    fun q => loopW env p i L hp hL hnI hinv hpre_3 hpre_10 hpre_11 (hfin q) _
  clear hfin
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  rv_symT hp stop [24] with [hL, hlim] using [hroots]
  have hlay := env.layout
  have e512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  obtain ⟨bc, bp, bC, bP, bL⟩ := hdrR top m1
  obtain ⟨rs, hrs⟩ := hret1_25
  have hRt : RtsN top (regs .x11).toNat rs m1 := by
    obtain ⟨ptr, cap, hva, -⟩ := hret1_24 rs hrs
    have hl := congrArg BitVec.toNat hva.len_eq
    rw [BitVec.toNat_ofNat, hret1_22, kWords_length] at hl
    have h1 := hva.len_le
    have h2 := hva.cap_lt
    rw [kWords_length] at h1
    refine ⟨?_, by omega, hrs⟩
    rw [← bP, hva.ptr_eq]
    exact hva.elems
  rw [bc, bp] at hret1_19
  rw [bc] at hret1_20
  rw [bC, bL] at hret1_21
  rw [bL] at hret1_22
  rw [bC, bP] at hret1_23
  unfold Env.Live at hret1_19
  refine hmid _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, roots_ok hlim
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT) hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      omega) keep1_1 hret1_26 hret1_15, hret1_22, by omega, hret1_20, ?_⟩, rs, hRt⟩
  rcases hret1_19 with h | ⟨h1, h2, h3⟩
  · omega
  rcases hret1_23 with h0 | h0
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact ⟨h0, h1, by omega, h3⟩

/-- **`Subspace::new`'s functional total contract**, from `SubspaceNewT.PreT` alone (`Subspace.NewPre`'s bound on
    `log_n` is not needed). -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostW env) (SretOut Layouts.Subspace.byteSize) (Stop := AbortStop)

/-- **`Subspace::new`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostW env) (SretOut Layouts.Subspace.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  h.holds_abort_code

/-- **`Subspace::new` computes `Model.SubspaceRust.new`** into the slot, both vectors fresh, or ends the run with
    `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA needH needR needI : Nat} (hnS : 112 + needS ≤ need) (hnA : 112 + needA ≤ need)
    (hnH : 112 + needH ≤ need) (hnR : 112 + needR ≤ need) (hnI : 112 + needI ≤ need)
    (hroots : SubspaceRootsW.FnT env p L.subspaceRoots.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hinv : Field.KInvT.specT env p L.inv.idx needI) : FnT env p i need :=
  total_raw env p i L hp hL hnS hnA hnH hnR hnI hroots hal hhe hres hinv

end Rv64mc.Proof.Whir.SubspaceNewW

/-- info: 'Rv64mc.Proof.Whir.SubspaceNewW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceNewW.total
