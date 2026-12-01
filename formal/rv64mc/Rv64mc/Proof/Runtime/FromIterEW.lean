/-
  Rv64mc.Proof.Runtime.FromIterEW

  `<Vec<E> as SpecFromIterNested>::from_iter` over `verify_layer`'s `(s..e).map(|i| a[i / 64] * v[i % 64])` builds
  the products (`Spec.Keccak.NextWeights.products`): a functional total contract (`FnT`: precondition
  `FromIterET.PreT` and `NextWeights.Pre`, postcondition `FromIterET.PostT` and `NextWeights.Post`, or the run ends
  with `a0 = 2`), and from it the windowed partial contract (`specW`, by `HoldsT.holds_abort_code`).

  The proof re-runs `FromIterET.total` with values: the loop's invariant (`LInvW`) adds the products of the indices
  done, stored at the block (`EListAt`); the array and the vector are read through the frame (both owned, so no store
  of the run reaches them), the product is `E::mul`'s value (`Model.eMul_eq`), and each pass appends it
  (`elist_step`, `products_succ`). At the exit the header copied to `sret` gives `NewVecE` (`post_ok`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `LInvW`

  ## Main results

  * `products_succ`, `elist_step`, `post_ok`, `loopW`, `tailW`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.FromIterET
import Rv64mc.Proof.Runtime.FromIterOptW
import Rv64mc.Spec.Keccak.NextWeights

namespace Rv64mc.Proof.Runtime.FromIterEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.FromElemT (keep_store)
open Rv64mc.Proof.Runtime.FromIterET
open Rv64mc.Spec.Keccak.NextWeights (products)
open Rv64mc.Gen.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (ws zs : List E) (s e : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.NextWeights.Pre env ws zs s e regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (ws zs : List E) (s e : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Keccak.NextWeights.Post env ws zs s e regs m r' m'

/-- **The functional total contract of `verify_layer`'s `Vec<E>` `from_iter`**, for every array, vector and
    range. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws zs s e, HoldsT env p i need (PreF env ws zs s e) (PostF env ws zs s e) SretVecOut AbortStop

/-- **The windowed partial contract**: the first contract's, under the safety precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws zs s e, HoldsW env p i need (PreF env ws zs s e) (Spec.Keccak.NextWeights.Post env ws zs s e) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun ws zs s e => ((h ws zs s e).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩)
    (fun _ _ _ _ h => h)

variable {env : Env}

/-- One more index's product. -/
theorem products_succ (ws zs : List E) {s i : Nat} (h : s ≤ i) :
    products ws zs s (i + 1) = products ws zs s i ++ [ws.getD (i / 64) 0 * zs.getD (i % 64) 0] := by
  unfold products
  rw [show i + 1 - s = (i - s) + 1 by omega, List.range'_concat, List.map_append, List.map_singleton,
    show s + 1 * (i - s) = i by omega]

/-- **Two stores append an `E`** at `q + 16 |es|`. -/
theorem elist_step {M : MachineState} {q a1 a2 : Word} {es : List (Word × Word)} {v1 v2 : Word}
    (hE : EListAt M q es) (hb : q.toNat + 16 * es.length + 16 < 2 ^ 64)
    (h1 : a1.toNat = q.toNat + 16 * es.length) (h2 : a2.toNat = q.toNat + 16 * es.length + 8) :
    EListAt ((M.setMem a1 v1).setMem a2 v2) q (es ++ [(v1, v2)]) := by
  have hq : ∀ k c, k ≤ es.length → c < 16 → (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c).toNat =
      q.toNat + 16 * k + c := fun k c hk hc => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨by simp only [Layouts.E.byteSize, List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [List.getElem_append_left hk]
    obtain ⟨e0, e1⟩ := hE.2 k hk
    simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at e0 e1
    have ne : ∀ c (b : Word), c < 16 → b.toNat ≥ q.toNat + 16 * es.length →
        q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c ≠ b := fun c b hc hb' he => by
      have := hq k c hk.le hc; rw [he] at this; omega
    rw [MachineState.getMem_setMem_ne (ne 0 a2 (by decide) (by omega)),
      MachineState.getMem_setMem_ne (ne 0 a1 (by decide) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 a2 (by decide) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 a1 (by decide) (by omega))]
    exact ⟨e0, e1⟩
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have e1 : q + BitVec.ofNat 64 (16 * es.length) + BitVec.ofNat 64 0 = a1 :=
      BitVec.eq_of_toNat_eq (by rw [hq _ 0 le_rfl (by decide), h1]; rfl)
    have e2 : q + BitVec.ofNat 64 (16 * es.length) + BitVec.ofNat 64 8 = a2 :=
      BitVec.eq_of_toNat_eq (by rw [hq _ 8 le_rfl (by decide), h2])
    have n12 : a1 ≠ a2 := fun h => by rw [h] at h1; omega
    rw [e1, e2, MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

theorem getD_lt {l : List E} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **One pass's product appended**: `E::mul` of the array's element `i / 64` and the vector's `i % 64`, both read
    through the frame (owned), stored at `q + 16 (i - s)` after the call (which keeps the block). -/
theorem pass_ok {m M m3 : MachineState} {top A V q ptr s R19 R23 : Word} {cap : Nat} {ws zs : List E}
    (hws : EListAt m A (ws.map Model.limbs)) (hwl : ws.length = 25) (hwo : env.Owned m top A (16 * 25))
    (hzs : VecAt EListAt m V ptr cap (zs.map Model.limbs)) (hzo : env.Owned m top ptr (16 * zs.length))
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hP : EListAt M q ((products ws zs s.toNat R19.toNat).map Model.limbs))
    (hs : s.toNat ≤ R19.toNat) (hi : R19.toNat < 1600) (hc3 : R19 &&& 63#64 < m.getMem (V + 16#64))
    (h23 : R23.toNat = q.toNat + 16 * (R19.toNat - s.toNat) + 8)
    (hb : q.toNat + 16 * (R19.toNat - s.toNat) + 16 < 2 ^ 64)
    (hk3 : ∀ b : Word, b.toNat < q.toNat + 16 * (R19.toNat - s.toNat) → m3.getMem b = M.getMem b) :
    EListAt ((m3.setMem (R23 + 18446744073709551608#64)
        (Model.eMul (M.getMem (A + R19 >>> 6 <<< 4), M.getMem (A + R19 >>> 6 <<< 4 + 8#64))
          (M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4),
            M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4 + 8#64))).1).setMem R23
        (Model.eMul (M.getMem (A + R19 >>> 6 <<< 4), M.getMem (A + R19 >>> 6 <<< 4 + 8#64))
          (M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4),
            M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4 + 8#64))).2) q
      ((products ws zs s.toNat (R19.toNat + 1)).map Model.limbs) := by
  have hl := (products ws zs s.toNat R19.toNat).length_map (f := Model.limbs)
  have hlp : (products ws zs s.toNat R19.toNat).length = R19.toNat - s.toNat := by
    simp only [products, List.length_map, List.length_range']
  -- the array's element `i / 64`
  have hq6 : (R19 >>> 6).toNat = R19.toNat / 64 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hwa := hws.1
  simp only [Layouts.E.byteSize, List.length_map, hwl] at hwa
  have ha : (A + R19 >>> 6 <<< 4).toNat = A.toNat + 16 * (R19.toNat / 64) := by
    rw [WinT.elem_toNat (by rw [hq6]; omega), hq6]; rfl
  have hwr := FromIterOptW.elist_read hws (j := R19.toNat / 64) (by simp only [List.length_map]; omega) ha
  have hkA := FromIterOptW.src_keeps hwo hnx hlim hF
  -- the vector's element `i % 64`, below its length (the code's bounds check)
  have hpz : m.getMem (V + 8#64) = ptr := hzs.ptr_eq
  have hlz : (m.getMem (V + 16#64)).toNat = zs.length := by
    have := hzs.len_eq; simp only [vecLen, Layouts.Vec.len, List.length_map] at this
    rw [show V + 16#64 = V + BitVec.ofNat 64 16 from rfl, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := hzs.cap_lt; have := hzs.len_le; simp only [List.length_map] at *; omega
  have h63 : (R19 &&& 63#64).toNat = R19.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hzl : R19.toNat % 64 < zs.length := by have := BitVec.lt_def.1 hc3; omega
  have hza := hzs.elems.1
  simp only [Layouts.E.byteSize, List.length_map] at hza
  have hz : (ptr + (R19 &&& 63#64) <<< 4).toNat = ptr.toNat + 16 * (R19.toNat % 64) := by
    rw [WinT.elem_toNat (by rw [h63]; omega), h63]; rfl
  have hzr := FromIterOptW.elist_read hzs.elems (j := R19.toNat % 64) (by simp only [List.length_map]; omega) hz
  have hkZ := FromIterOptW.src_keeps hzo hnx hlim hF
  have hv : Model.eMul (M.getMem (A + R19 >>> 6 <<< 4), M.getMem (A + R19 >>> 6 <<< 4 + 8#64))
      (M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4),
        M.getMem (m.getMem (V + 8#64) + (R19 &&& 63#64) <<< 4 + 8#64)) =
      Model.limbs (ws.getD (R19.toNat / 64) 0 * zs.getD (R19.toNat % 64) 0) := by
    have e8 : ∀ x : Word, x.toNat + 16 < 2 ^ 64 → (x + 8#64).toNat = x.toNat + 8 :=
      fun x hx => toNat_add_ofNat (by omega)
    rw [hpz, hkA _ ⟨by omega, by omega⟩, hkA _ ⟨by rw [e8 _ (by omega)]; omega, by rw [e8 _ (by omega)]; omega⟩,
      hkZ _ ⟨by omega, by omega⟩, hkZ _ ⟨by rw [e8 _ (by omega)]; omega, by rw [e8 _ (by omega)]; omega⟩,
      hwr.1, hwr.2 _ (e8 _ (by omega)), hzr.1, hzr.2 _ (e8 _ (by omega)), List.getElem_map, List.getElem_map,
      getD_lt (by omega), getD_lt hzl, ← Model.eMul_eq]
  have hP3 : EListAt m3 q ((products ws zs s.toNat R19.toNat).map Model.limbs) :=
    hP.keep fun b hb => hk3 b (by unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega)
  rw [products_succ ws zs hs, List.map_append, List.map_singleton, ← hv]
  refine elist_step hP3 (by omega) ?_ (by omega)
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- **The header copied to `sret`**: capacity and length `|es|`, pointer `q`; the elements at `q` kept (`sret` is
    owned, the block allocated since the entry), and fresh unless empty. -/
theorem post_okE {m M : MachineState} {top sr q c l : Word} {es : List (Word × Word)} (hE : EListAt M q es)
    (hown : env.Owned m top sr 24) (hw : InWin env sr 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hc : c.toNat = es.length) (hl : l.toNat = es.length) (h63 : es.length < 2 ^ 63)
    (hq : es.length = 0 ∨ (env.next m).toNat ≤ q.toNat ∧ q.toNat + 16 * es.length ≤ (env.next M).toNat ∧
      (env.next M).toNat ≤ env.heapEnd.toNat) :
    NewVecE env m (((M.setMem sr c).setMem (sr + 8#64) q).setMem (sr + 16#64) l) sr es := by
  have hlay := env.layout
  have hlt := hw.lt
  have e8 : (sr + 8#64).toNat = sr.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (sr + 16#64).toNat = sr.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : sr ≠ sr + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : sr ≠ sr + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : sr + 8#64 ≠ sr + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hn : env.next (((M.setMem sr c).setMem (sr + 8#64) q).setMem (sr + 16#64) l) = env.next M := by
    rw [Tactic.next_setMem (hw.ne_next_add (o := 16) (by omega)), Tactic.next_setMem (hw.ne_next_add (o := 8)
      (by omega)), Tactic.next_setMem (hw.ne_next (Nat.le_refl _) (by omega))]
  refine ⟨q, ⟨?_, ?_, ?_, le_rfl, h63, ?_⟩, ?_⟩
  · show MachineState.getMem _ (sr + 8#64) = q
    rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (sr + 0#64) = _
    rw [BitVec.add_zero, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2,
      MachineState.getMem_setMem_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · show MachineState.getMem _ (sr + 16#64) = _
    rw [MachineState.getMem_setMem_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · refine hE.keep fun b hb => ?_
    unfold InRange at hb
    simp only [Layouts.E.byteSize] at hb
    have ha : ∀ a : Word, sr.toNat ≤ a.toNat → a.toNat < sr.toNat + 24 → b ≠ a := fun a h1 h2 e => by
      rw [e] at hb; rcases hq with h0 | ⟨hq1, hq2, hq3⟩
      · omega
      · rcases hown.1 with h | h <;> omega
    rw [MachineState.getMem_setMem_ne (ha _ (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ha _ (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ha _ (by omega) (by omega))]
  · rcases hq with h0 | ⟨hq1, hq2, -⟩
    · exact .inl h0
    · exact .inr ⟨hq1, by rw [hn]; simp only [Layouts.E.byteSize]; omega⟩

/-- `LInv` with the products of the indices done, `[s, x19)`, at the block. -/
def LInvW (env : Env) (ws zs : List E) (m M0 : MachineState) (top ret c q A V s e X : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m M0 top ret c q A V s e X regs k R M ∧
    EListAt M q ((products ws zs s.toNat (R .x19).toNat).map Model.limbs)

-- `FromIterET.loop`'s run, whose budget it keeps: one executor run over the pass with `E::mul`'s call.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **The loop with the values**, from its head; past its last pass the header is copied to `sret`. -/
theorem loopW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hn : 96 ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M0 : MachineState}
    {c q A V s e X : Word}
    {ws zs : List E} {ptr : Word} {cap : Nat} {sN eN : Nat} (hsN : s.toNat = sN) (heN : e.toNat = eN)
    (hk : ∀ r' m', HoldsT.post env (PostF env ws zs sN eN) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat)
    (hAw : InWin env A 400) (hA8 : A.toNat % 8 = 0) (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat)
    (hs : m.getMem (regs .x11 + 16#64) = s) (he : m.getMem (regs .x11 + 24#64) = e)
    (hc : c.toNat = e.toNat - s.toNat) (hlt : s.toNat < e.toNat) (h63 : 16 * c.toNat < 2 ^ 63)
    (hfr : env.Fresh m M0 q (c.toNat * 16)) (hq8 : q.toNat % 8 = 0)
    (hF0 : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hws : EListAt m A (ws.map Model.limbs)) (hwl : ws.length = 25) (hwo : env.Owned m top A (16 * 25))
    (hzs : VecAt EListAt m V ptr cap (zs.map Model.limbs)) (hzo : env.Owned m top ptr (16 * zs.length)) :
    ∀ k R M, LInvW env ws zs m M0 top ret c q A V s e X regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  subst hsN heN
  refine Total.loop (I := rvIsa) (LInvW env ws zs m M0 top ret c q A V s e X regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hk1, hi1, hj1, hx23, hX, hK, hF, hS, hcode, hnM⟩, hP⟩ := id hI
  clear hK
  replace hI := hI.1
  have hVals : True → EListAt m A (ws.map Model.limbs) ∧ VecAt EListAt m V ptr cap (zs.map Model.limbs) ∧
      env.Owned m top A (16 * 25) ∧ env.Owned m top ptr (16 * zs.length) ∧
      EListAt M q ((products ws zs s.toNat (R .x19).toNat).map Model.limbs) := fun _ => ⟨hws, hzs, hwo, hzo, hP⟩
  clear hws hzs hwo hzo hP
  have hKeep := SpecExtendT.keep_of_frame hF (by omega)
  have hnmM := hF.1
  rv_introT hI
  simp only [hdr, saved] at hI_16
  rv_symT hp stop [124] with [hL, hKeep] using [hmul, hpb]
  all_goals try
    have hi := idx_lt hI_15 hc_2
    first
    | exact (arr_ok hW hAw hA8 hi).1.1
    | exact (arr_ok hW hAw hA8 hi).1.2
    | exact (arr_ok hW hAw hA8 hi).2.1
    | exact (arr_ok hW hAw hA8 hi).2.2
    | exact (vec_ok hW hVb hnx hVl hc).1.1
    | exact (vec_ok hW hVb hnx hVl hc).1.2
    | exact (vec_ok hW hVb hnx hVl hc).2.1
    | exact (vec_ok hW hVb hnx hVl hc).2.2
  · -- back to the head
    have hi1 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hi1]; subst h0; omega))
    clear hc
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · have hi := idx_lt hI_15 hc_2
      refine Or.inl ⟨?_, by rw [hi1]; omega⟩
      rcases hI_15 with h | h
      · exact h.1
      · exact absurd h hc_2
    · have ht96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
        Multilinear.slot_toNat (by decide) (by omega) (by decide)
      have hj : (R .x9).toNat < c.toNat := by omega
      have h23 : (R .x23).toNat < (top + 18446744073709551520#64).toNat := by
        have := hF.2.1; omega
      have h23' : (R .x23 + 18446744073709551608#64).toNat < (top + 18446744073709551520#64).toNat := by
        rw [CloneT.toNat_add_neg (k := 8) rfl (by omega)]; omega
      exact keep_store (keep_store (fun a ha => (keep3_1 a ha).trans (hI_16 a ha)) h23') h23
    · obtain ⟨hws, hzs, hwo, hzo, hP⟩ := hVals trivial
      rw [hi1]
      have hi := idx_lt hI_15 hc_2
      exact pass_ok hws hwl hwo hzs hzo hnx (by omega) hF hP hI_12 hi hc_3 (by omega) (by have := hF.2.1; omega)
        fun b hb => keep3_2 b (.inl (by omega))
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
  all_goals try rv_closeT
  · have hi1 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have hx9 : (R .x9 + 1#64).toNat = (R .x9).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    rw [hs, he, hx9, hI_13]
    unfold count
    rw [hc, hi1]
    omega
  · obtain ⟨hws, hzs, hwo, hzo, hP⟩ := hVals trivial
    have hi1 : (R .x19 + 1#64).toNat = (R .x19).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have hx9 : (R .x9 + 1#64).toNat = (R .x9).toNat + 1 := toNat_add_ofNat (by have := e.isLt; omega)
    have he1 : (R .x19).toNat + 1 = e.toNat := by
      have := congrArg BitVec.toNat hc; rw [hi1] at this; omega
    have hi := idx_lt hI_15 hc_2
    have hPn := pass_ok (m3 := m3) (R23 := R .x23) hws hwl hwo hzs hzo hnx (by omega) hF hP hI_12 hi hc_3 (by omega)
      (by have := hF.2.1; omega) fun b hb => keep3_2 b (.inl (by omega))
    rw [he1] at hPn
    have hlp : (List.map Model.limbs (products ws zs s.toNat e.toNat)).length = e.toNat - s.toNat := by
      simp only [products, List.length_map, List.length_range']
    have hn3 := hret3_14.1
    have a8 : (R .x23 + 18446744073709551608#64).toNat = (R .x23).toNat - 8 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine post_okE hPn hown hwin (by omega) (by rw [hlp]; omega) (by rw [hlp, hx9]; omega) ?_
      (.inr ⟨hfr1, ?_, ?_⟩)
    · rw [hlp]; omega
    all_goals rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [a8] at this; omega)]
    · rw [hlp]; omega
    · exact hret3_14.2.1

-- `FromIterET.tail`'s run, whose budget it keeps: three executor runs to the loop's head.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **From `reserve`'s return, with the values**: an empty range straight to the copy, else into the loop. -/
theorem tailW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hn : 96 ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {A V s e nw : Word} {ws zs : List E} {ptr : Word} {cap : Nat} {sN eN : Nat} (hsN : s.toNat = sN)
    (heN : e.toNat = eN)
    (hk : ∀ r' m', HoldsT.post env (PostF env ws zs sN eN) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat)
    (hAw : InWin env A 400) (hA8 : A.toNat % 8 = 0) (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat)
    (hs : m.getMem (regs .x11 + 16#64) = s) (he : m.getMem (regs .x11 + 24#64) = e)
    (hnw : nw.toNat = e.toNat - s.toNat) (h63 : 16 * nw.toNat < 2 ^ 63)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top A V s e nw regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551520#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : (nw.toNat = 0 ∧ c = 0#64) ∨
      (c = nw ∧ 0 < nw.toNat ∧ env.Fresh m M q (c.toNat * 16) ∧ q.toNat % 8 = 0))
    (hws : EListAt m A (ws.map Model.limbs)) (hwl : ws.length = 25) (hwo : env.Owned m top A (16 * 25))
    (hzs : VecAt EListAt m V ptr cap (zs.map Model.limbs)) (hzo : env.Owned m top ptr (16 * zs.length)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  rv_introT hR
  have hlp : ∀ x y : Nat, (List.map Model.limbs (products ws zs x y)).length = y - x := fun x y => by
    simp only [products, List.length_map, List.length_range']
  rcases hcq with ⟨hn0, rfl⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · have hfin : True → ∀ c' l q' : Word, c'.toNat = 0 → l.toNat = 0 →
        NewVecE env m (((M.setMem (regs .x10) c').setMem (regs .x10 + 8#64) q').setMem (regs .x10 + 16#64) l)
          (regs .x10) ((products ws zs sN eN).map Model.limbs) := fun _ c' l q' hc' hl =>
      post_okE ⟨by simp only [hlp, Layouts.E.byteSize]; have := q'.isLt; omega, fun k hk => by rw [hlp] at hk; omega⟩
        hown hwin (by omega) (by rw [hlp]; omega) (by rw [hlp]; omega) (by rw [hlp]; omega) (.inl (by rw [hlp]; omega))
    clear hws hzs hwo hzo
    rv_symT hp stop [124] with [hL] using [hmul, hpb]
    all_goals try (exfalso; have := BitVec.lt_def.1 hc_1; omega)
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    · rw [hs, he]
      unfold count
      rw [← hnw, hn0]
      rfl
    · exact hfin trivial _ _ _ rfl rfl
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [124] with [hL] using [hmul, hpb]
    all_goals
      have hlt : s.toNat < e.toNat := by omega
      have hq8' : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
    all_goals try (exfalso; have := BitVec.le_def.1 hc; omega)
    · refine loopW (X := s) hp hL hn hnM hnP hmul hpb hsN heN hk hstop hstk hnx hown hwin hal hW h16 hge hAw hA8 hVw
        hV8 hVo hVb hVl hs he hnw hlt h63 hfr hq8 hFn hws hwl hwo hzs hzo (e.toNat - s.toNat - 1) _ _ ⟨?_, ?_⟩
      on_goal 2 => simp only [Tactic.rf, products, Nat.sub_self, List.range'_zero, List.map_nil]; exact
        ⟨by simp only [List.length_nil, Layouts.E.byteSize]; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, Nat.le_refl _⟩
      all_goals simp only [Tactic.rf]
      all_goals try rv_closeT
      exact Or.inr trivial
    · refine loopW (X := 1600#64) hp hL hn hnM hnP hmul hpb hsN heN hk hstop hstk hnx hown hwin hal hW h16 hge hAw
        hA8 hVw hV8 hVo hVb hVl hs he hnw hlt h63 hfr hq8 hFn hws hwl hwo hzs hzo (e.toNat - s.toNat - 1) _ _ ⟨?_, ?_⟩
      on_goal 2 => simp only [Tactic.rf, products, Nat.sub_self, List.range'_zero, List.map_nil]; exact
        ⟨by simp only [List.length_nil, Layouts.E.byteSize]; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, Nat.le_refl _⟩
      all_goals simp only [Tactic.rf]
      all_goals try rv_closeT
      exact Or.inl ⟨rfl, BitVec.le_def.1 hc⟩

-- `FromIterET.total`'s run, whose budget it keeps: the executor through `alloc`, `reserve` and `handle_error`.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **`verify_layer`'s `Vec<E>` `from_iter` builds the products**, with 96 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needM needP : Nat} (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need)
    (hnH : 96 + needH ≤ need) (hnM : 96 + needM ≤ need) (hnP : 96 + needP ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : FnT env p i need := by
  intro ws zs sN eN
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [104] with [hL] using [hal', hres, hhe]
  all_goals
    have hov := Multilinear.SelectorPoint.ovf hc_1
    have hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hVo : (m.getMem (regs .x11 + 8#64)).toNat + 24 ≤ (env.next m).toNat ∨
        top.toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat := by rw [← hpre_2]; exact hpre_22
    have hVb : BufT env m (m.getMem (m.getMem (regs .x11 + 8#64)))
        (m.getMem (m.getMem (regs .x11 + 8#64) + 8#64)) 16 := by
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hpre_19
      exact hpre_19
    have hVl : (m.getMem (m.getMem (regs .x11 + 8#64) + 16#64)).toNat ≤
        (m.getMem (m.getMem (regs .x11 + 8#64))).toNat := by
      rwa [ReserveT.vecLen_eq, ReserveT.vecCap_eq] at hpre_21
    obtain ⟨ptr, cap, hzs, hzo⟩ := hpre_32
    have hzo' : env.Owned m top ptr (16 * zs.length) := hpre_2 ▸ hzo
    have hwo : env.Owned m top (m.getMem (regs .x11)) (16 * 25) := ⟨by rw [← hpre_2]; exact hpre_30, hpre_31⟩
    have hsN : (m.getMem (regs .x11 + 16#64)).toNat = sN := by
      rw [hpre_35, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_37]
    have heN : (m.getMem (regs .x11 + 24#64)).toNat = eN := by
      rw [hpre_36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_38]
  on_goal 11 =>
    refine tailW hp hL (by omega) hnM hnP hmul hpb hsN heN hk hstop hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_40 hpre_39
      hpre_40.next_ge hpre_14 hpre_15 hpre_16 hpre_18 hVo hVb hVl rfl rfl (cnt_toNat _ _) hov.2 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ _ (r2 .x10)
      (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_25.trans hret2_19) ?_
      hpre_29 hpre_28 hwo hzs hzo'
  on_goal 5 =>
    refine tailW hp hL (by omega) hnM hnP hmul hpb hsN heN hk hstop hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_40 hpre_39
      hpre_40.next_ge hpre_14 hpre_15 hpre_16 hpre_18 hVo hVb hVl rfl rfl (cnt_toNat _ _) hov.2 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 0#64 8#64
      (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_25 ?_
      hpre_29 hpre_28 hwo hzs hzo'
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := saved_frame hlim hpre_5
    have s96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
  -- no bytes: the dangling pointer
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact (hret1_17 (hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).1
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact (hret1_17 (hdr_spare _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega))).2
  · exact Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega) fun b hb => grow_stack hlim rfl hb
  · have h0 := hov.1; rw [hc] at h0; simp only [BitVec.toNat_ofNat] at h0
    exact Or.inl ⟨by omega, trivial⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · exact Multilinear.frame_call_own (hdr_frame hlim (Tactic.frame_call hF0 hret2_14 (by omega))) hret3_14
      (by omega) fun b hb => grow_stack hlim rfl hb
  · have hpos := hc_2
    rw [← BitVec.toNat_inj, hov.1] at hpos
    have hn3 := hret3_14.1
    have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, by simp only [BitVec.toNat_ofNat] at hpos; omega, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [hov.1] at hret2_18
    omega


end Rv64mc.Proof.Runtime.FromIterEW

/-- info: 'Rv64mc.Proof.Runtime.FromIterEW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromIterEW.total
