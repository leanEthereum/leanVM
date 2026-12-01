/-
  Rv64mc.Proof.Bus.BusBalW.Head.Ap

  What the head of `verify_bus_balance`'s functional proof carries through the claims' stores into the heap
  (instructions 182 to 266): the claims' buffer is written in place (`claims.push`), so the values read in the heap
  (the head's vectors, the bus layouts' placements, the claims' points) must lie apart from it. `Ap q n lo hi`: the
  `n` bytes at `q` none or apart from `[lo, hi)`; `HO lo hi M X`: the heap below `NEXT` kept but `[lo, hi)`. The
  head's buffers apart (`VAp`), the claims with their points apart from their buffer (`CV`), kept by `HO`
  (`SE.keepO`, `b3_keepO`, `CV.keepO`; `C1`'s `VF.keepO`), one pushed (`CV.push`), all moved by `grow_one`
  (`CV.grow`); a claim moved word by word (`claim_move`); the transcript rebuilt over heap stores from the entry's
  proof (`tr_base`).

  ## Main definitions

  * `Ap`, `HO`, `VAp`, `ClAp`, `CV`

  ## Main results

  * `SE.keepO`, `VE.keepO`, `VAp.keep`, `b3_keepO`, `vecT_full`, `claim_move`, `CV.keepO`, `CV.push`, `CV.grow`,
    `CV.live`, `tr_base`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C1Calls

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR BLA)
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE lays)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **`n` bytes at `q` none, or apart from `[lo, hi)`.** -/
def Ap (q : Word) (n lo hi : Nat) : Prop := n = 0 ∨ q.toNat + n ≤ lo ∨ hi ≤ q.toNat

/-- **The heap below `NEXT` in `M` kept in `X` but `[lo, hi)`**, `NEXT` no lower. -/
def HO (env : Env) (lo hi : Nat) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    ∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = M.getMem b

variable {env : Env} {top : Word} {M X Y : MachineState} {lo hi : Nat}

theorem Ap.sub {q : Word} {n lo' hi' : Nat} (h : Ap q n lo hi) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    Ap q n lo' hi' := by
  unfold Ap at h ⊢; omega

theorem Ap.of_liveE {q : Word} {n : Nat} (h : LiveE env M q n) (hlo : (env.next M).toNat ≤ lo) : Ap q n lo hi := by
  unfold LiveE Env.Live at h; unfold Ap; omega

theorem HB.ho (h : HB env M X) : HO env lo hi M X := ⟨h.1, fun b hb _ => h.2 b hb⟩

/-- A word in a buffer `Ap` from `[lo, hi)` and below `NEXT` is kept by `HO`. -/
theorem HO.get (h : HO env lo hi M X) {q b : Word} {n : Nat} (ha : Ap q n lo hi) (hl : q.toNat + n ≤ (env.next M).toNat)
    (hb : InRange q n b) : X.getMem b = M.getMem b := by
  unfold InRange at hb
  exact h.2 b (by omega) (by unfold Ap at ha; omega)

theorem SE.keepO {q n : Word} {xs : List E} (h : SE env M q n xs) (ha : Ap q (16 * xs.length) lo hi)
    (hh : HO env lo hi M X) : SE env X q n xs := by
  obtain ⟨⟨hl, hE⟩, hL⟩ := h
  refine ⟨⟨hl, hE.keep fun b hb => ?_⟩, hL.imp id fun h => by have := hh.1; unfold Env.Live at h ⊢; omega⟩
  simp only [List.length_map, Layouts.E.byteSize] at hb
  rcases hL with h0 | h0
  · unfold InRange at hb; omega
  · unfold Env.Live at h0; exact hh.get ha h0 hb

theorem VE.keepO {S : Word} {xs : List E} (h : VE env M S xs) (hS : S.toNat + 24 < 2 ^ 64)
    (hk : ∀ x : Word, S.toNat ≤ x.toNat → x.toNat < S.toNat + 24 → X.getMem x = M.getMem x)
    (ha : Ap (vecPtr M S) (16 * xs.length) lo hi) (hh : HO env lo hi M X) : VE env X S xs := by
  have e8 : vecPtr X S = vecPtr M S := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e16 : vecLen X S = vecLen M S := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [VE, e8, e16]
  exact SE.keepO h.toSE ha hh

/-- **The head's and the bus layouts' buffers apart from `[lo, hi)`**: the weights (`sp + 0x1c8`), the point
    (`sp + 0xf0`), the tree values (`sp + 0xe0`), `memory` (`sp + 0x1e0`), each side's placements. -/
def VAp (a : Arg) (top : Word) (M : MachineState) (v : V1) (lo hi : Nat) : Prop :=
  Ap (vecPtr M (top + 18446744073709550920#64)) (16 * v.weights.length) lo hi ∧
    Ap (M.getMem (top + 18446744073709550704#64)) (16 * v.point.length) lo hi ∧
    Ap (M.getMem (top + 18446744073709550688#64)) (16 * v.treeValues.length) lo hi ∧
    Ap (vecPtr M (top + 18446744073709550944#64)) (16 * v.memory.length) lo hi ∧
    ∀ j (hj : j < 3),
      Ap (vecPtr M (BLA top j))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).framework.length) lo hi ∧
      Ap (vecPtr M (BLA top j + 24#64))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).tables.length) lo hi

theorem VAp.sub {a : Arg} {v : V1} {lo' hi' : Nat} (h : VAp a top M v lo hi) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    VAp a top M v lo' hi' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.sub hl hh, h2.sub hl hh, h3.sub hl hh, h4.sub hl hh, fun j hj =>
    ⟨(h5 j hj).1.sub hl hh, (h5 j hj).2.sub hl hh⟩⟩

/-- **`VAp` kept** by a memory agreeing on the pointers' words (`[sp + 0xe0, sp + 0xf8)`, the three bus layouts'
    headers, `[sp + 0x1c8, sp + 0x1f8)`). -/
theorem VAp.keep {a : Arg} {v : V1} (h : VAp a top M v lo hi) (hlim : 1152 ≤ top.toNat)
    (k1 : FR (top.toNat - 1152 + 224) (top.toNat - 1152 + 248) M X)
    (k3 : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 448) M X)
    (k2 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 504) M X) : VAp a top X v lo hi := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := top.isLt
  have p8 : ∀ S : Word, ∀ lo' hi' : Nat, FR lo' hi' M X → lo' ≤ S.toNat → S.toNat + 24 ≤ hi' →
      S.toNat + 24 < 2 ^ 64 → vecPtr X S = vecPtr M S := fun S lo' hi' k hl hh hS => by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact k _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨by rw [p8 _ _ _ k2 (by tn) (by tn) (by tn)]; exact h1, by rw [k1 _ (by tn) (by tn)]; exact h2,
    by rw [k1 _ (by tn) (by tn)]; exact h3, by rw [p8 _ _ _ k2 (by tn) (by tn) (by tn)]; exact h4, fun j hj => ?_⟩
  have e := bla_nat hlim hj
  have e24 : (BLA top j + 24#64).toNat = (BLA top j).toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [p8 _ _ _ k3 (by omega) (by omega) (by omega), p8 _ _ _ k3 (by omega) (by omega) (by omega)]
  exact h5 j hj

/-- **A bus layout's values kept by `HO`**, its placements' buffers `Ap`. -/
theorem sideV_keepO {S : Word} {lay : Model.BusLayoutRust} (h : SideV env M S lay) (hS : S.toNat + 48 < 2 ^ 64)
    (hk : ∀ x : Word, S.toNat ≤ x.toNat → x.toNat < S.toNat + 48 → X.getMem x = M.getMem x)
    (ha1 : Ap (vecPtr M S) (16 * lay.framework.length) lo hi)
    (ha2 : Ap (vecPtr M (S + 24#64)) (16 * lay.tables.length) lo hi) (hh : HO env lo hi M X) : SideV env X S lay := by
  obtain ⟨p1, p2, c1, c2, l1, l2⟩ := h
  have hw : ∀ c : Nat, c < 48 → X.getMem (S + BitVec.ofNat 64 c) = M.getMem (S + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e8 : vecPtr X S = vecPtr M S := hw 8 (by omega)
  have e16 : vecLen X S = vecLen M S := hw 16 (by omega)
  have e32 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; exact hw 32 (by omega)
  have e40 : X.getMem (S + 40#64) = M.getMem (S + 40#64) := hw 40 (by omega)
  have hlv : ∀ {q : Word} {n : Nat}, LiveE env M q n → Ap q n lo hi →
      ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + n → X.getMem b = M.getMem b := fun hl ha b h1 h2 => by
    rcases hl with hl | hl
    · omega
    · unfold Env.Live at hl; exact hh.get ha hl ⟨h1, h2⟩
  unfold SideV
  rw [e8, e16, e32, e40]
  refine ⟨plW_keepK p1 (hlv l1 ha1), plW_keepK p2 (hlv l2 ha2), c1, c2, ?_, ?_⟩
  · exact l1.imp id fun h => by have := hh.1; unfold Env.Live at h ⊢; omega
  · exact l2.imp id fun h => by have := hh.1; unfold Env.Live at h ⊢; omega

/-- **`B3` kept by `HO`**, the placements' buffers `Ap` (`VAp`'s last conjunct). -/
theorem b3_keepO {a : Arg} {v : V1} (h : B3 env a top M) (hA : VAp a top M v lo hi) (hlim : 1152 ≤ top.toNat)
    (hk : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 448) M X) (hh : HO env lo hi M X) : B3 env a top X :=
  fun j hj => by
    have e := bla_nat hlim hj
    have := top.isLt
    exact sideV_keepO (h j hj) (by omega) (fun x h1 h2 => hk x (by omega) (by omega)) (hA.2.2.2.2 j hj).1
      (hA.2.2.2.2 j hj).2 hh

/-! ### The claims -/

/-- **A vector with elements**: its buffer of `cap * s` bytes allocated and aligned, of fewer than `2^63` bytes. -/
theorem vecT_full {m : MachineState} {a : Word} {s : Nat} (h : Runtime.VecReprT.VecT env m a s)
    (hl : 0 < (vecLen m a).toNat) :
    (vecPtr m a).toNat + s * (vecCap m a).toNat ≤ (env.next m).toNat ∧ (vecPtr m a).toNat % 8 = 0 ∧
      (vecCap m a).toNat * s < 2 ^ 63 := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, hle⟩ := h
  rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq] at hb
  rw [Runtime.GrowAmortized.rvCapAt_eq] at hc
  rw [← Runtime.VecHdrT.vecCap_eq] at hb hc
  rw [← Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨-, hlv, hal⟩
  · omega
  · unfold Env.Live at hlv
    exact ⟨by rw [Nat.mul_comm]; exact hlv, hal, hc⟩

/-- **A column claim moved** word by word to `D`, its point's elements kept, `NEXT` no lower. -/
theorem claim_move {S D : Word} {c : ColumnClaim} (h : Spec.Bus.ColumnClaimAt env M S c)
    (hw : ∀ o, o + 8 ≤ 48 → o % 8 = 0 → X.getMem (D + BitVec.ofNat 64 o) = M.getMem (S + BitVec.ofNat 64 o))
    (hp : Keeps M X (vecPtr M S) (16 * c.point.length)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    Spec.Bus.ColumnClaimAt env X D c := by
  obtain ⟨hcol, hlt, ⟨cap, hv⟩, hlv, hv0, hv1⟩ := h
  have hp' : vecPtr X D = vecPtr M S := by
    simpa only [vecPtr, Layouts.Vec.ptr] using hw 8 (by decide) (by decide)
  have hcp : vecCap X D = vecCap M S := by
    simpa only [vecCap, Layouts.Vec.cap] using hw 0 (by decide) (by decide)
  have hln : vecLen X D = vecLen M S := by
    simpa only [vecLen, Layouts.Vec.len] using hw 16 (by decide) (by decide)
  unfold Spec.Bus.ColumnClaimAt
  simp only [Layouts.ColumnClaim.point, BitVec.add_zero] at hv hlv hp ⊢
  refine ⟨by rw [← hcol]; exact hw 24 (by decide) (by decide), hlt, ⟨cap, ?_⟩, ?_, ?_, ?_⟩
  · rw [hp']
    exact ⟨hp', by rw [hcp]; exact hv.cap_eq, by rw [hln]; exact hv.len_eq, hv.len_le, hv.cap_lt,
      hv.elems.keep (by simpa only [List.length_map, Layouts.E.byteSize] using hp)⟩
  · rw [hp']; unfold Env.Live at hlv ⊢; omega
  · rw [← hv0]
    simpa only [Layouts.E.c0, Layouts.ColumnClaim.value, BitVec.add_zero] using hw 32 (by decide) (by decide)
  · rw [← hv1]
    simp only [Layouts.E.c1, Layouts.ColumnClaim.value, BitVec.add_assoc]
    exact hw 40 (by decide) (by decide)

/-- **A column claim's point apart from `[lo, hi)`.** -/
def ClAp (M : MachineState) (q : Word) (c : ColumnClaim) (lo hi : Nat) : Prop :=
  Ap (vecPtr M q) (16 * c.point.length) lo hi

/-- **The claims `cs`** at `sp + 0x1f8`, flat: the length and the capacity, the buffer allocated, each claim at its
    place with its point apart from the buffer. -/
def CV (env : Env) (top : Word) (M : MachineState) (cs : List ColumnClaim) : Prop :=
  (vecLen M (top + 18446744073709550968#64)).toNat = cs.length ∧
    cs.length ≤ (vecCap M (top + 18446744073709550968#64)).toNat ∧
    (vecCap M (top + 18446744073709550968#64)).toNat < 2 ^ 63 ∧
    (vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat ≤
      (env.next M).toNat ∧
    ∀ j (hj : j < cs.length),
      Spec.Bus.ColumnClaimAt env M (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) cs[j] ∧
      ClAp M (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) cs[j]
        (vecPtr M (top + 18446744073709550968#64)).toNat
        ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat)

/-- A claim's point is below `NEXT`. -/
theorem cc_pt {q : Word} {c : ColumnClaim} (h : Spec.Bus.ColumnClaimAt env M q c) :
    (vecPtr M q).toNat + 16 * c.point.length ≤ (env.next M).toNat := by
  have h3 := h.2.2.2.1
  simp only [Layouts.ColumnClaim.point, BitVec.add_zero, Layouts.E.byteSize] at h3
  unfold Env.Live at h3; exact h3

/-- **A claim kept by `HO`**, its 48 bytes below `lo`, its point `Ap`. -/
theorem claim_keepO {q : Word} {c : ColumnClaim} (h : Spec.Bus.ColumnClaimAt env M q c) (hq : q.toNat + 48 ≤ lo)
    (hqn : q.toNat + 48 ≤ (env.next M).toNat) (ha : ClAp M q c lo hi) (hh : HO env lo hi M X) :
    Spec.Bus.ColumnClaimAt env X q c := by
  have := (env.next M).isLt
  refine claim_move h (fun o ho _ => hh.2 _ ?_ ?_) (fun b hb => hh.get ha (cc_pt h) hb) hh.1
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega

/-- A claim's point pointer kept by `HO`, its 48 bytes below `lo`. -/
theorem claim_ptr {q : Word} (hq : q.toNat + 48 ≤ lo) (hqn : q.toNat + 48 ≤ (env.next M).toNat)
    (hh : HO env lo hi M X) : vecPtr X q = vecPtr M q := by
  have := (env.next M).isLt
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
  exact hh.2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega))

/-- The `j`th claim's place as a number. -/
theorem cv_at {P : Word} {j c : Nat} (hP : P.toNat + 48 * c ≤ 2 ^ 64 - 1) (hj : j < c) :
    (P + BitVec.ofNat 64 (48 * j)).toNat = P.toNat + 48 * j := toNat_add_ofNat (by omega)

/-- **The claims kept by `HO`** outside the claims' buffer's spare room, the header's three words kept. -/
theorem CV.keepO {cs : List ColumnClaim} (h : CV env top M cs)
    (eP : vecPtr X (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64))
    (eC : vecCap X (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64))
    (eL : vecLen X (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64))
    (hlo : (vecPtr M (top + 18446744073709550968#64)).toNat + 48 * cs.length ≤ lo)
    (hhi : hi ≤
      (vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat)
    (hh : HO env lo hi M X) : CV env top X cs := by
  obtain ⟨hl, hc, hc63, hb, hj⟩ := h
  have := (env.next M).isLt
  rw [CV, eP, eC, eL]
  refine ⟨hl, hc, hc63, by have := hh.1; omega, fun j hjl => ?_⟩
  obtain ⟨hcj, haj⟩ := hj j hjl
  have ej := cv_at (P := vecPtr M (top + 18446744073709550968#64)) (j := j)
    (c := (vecCap M (top + 18446744073709550968#64)).toNat) (by omega) (by omega)
  have hlo' : (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤ lo := by
    rw [ej]; omega
  have hn' : (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤
      (env.next M).toNat := by rw [ej]; omega
  have ha : ClAp M _ cs[j] lo hi := haj.sub (by omega) (by omega)
  refine ⟨claim_keepO hcj hlo' hn' ha hh, ?_⟩
  unfold ClAp
  rw [claim_ptr hlo' hn' hh]
  exact haj

/-- **A claim pushed**: the claims kept outside its 48 bytes, it at its place with its point apart, the length one
    more. -/
theorem CV.push {cs : List ColumnClaim} {c : ColumnClaim} (h : CV env top M cs)
    (eP : vecPtr X (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64))
    (eC : vecCap X (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64))
    (eL : (vecLen X (top + 18446744073709550968#64)).toNat = cs.length + 1)
    (hk : cs.length + 1 ≤ (vecCap M (top + 18446744073709550968#64)).toNat)
    (hh : HO env ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * cs.length)
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * cs.length + 48) M X)
    (hc : Spec.Bus.ColumnClaimAt env X
      (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * cs.length)) c)
    (hca : ClAp X (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * cs.length)) c
      (vecPtr M (top + 18446744073709550968#64)).toNat
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat)) :
    CV env top X (cs ++ [c]) := by
  obtain ⟨hl, hc0, hc63, hb, hj⟩ := h
  have := (env.next M).isLt
  rw [CV, eP, eC, eL]
  simp only [List.length_append, List.length_cons, List.length_nil]
  refine ⟨trivial, hk, hc63, by have := hh.1; omega, fun j hjl => ?_⟩
  rcases (show j < cs.length ∨ j = cs.length by omega) with hjl' | rfl
  · rw [List.getElem_append_left hjl']
    obtain ⟨hcj, haj⟩ := hj j hjl'
    have ej := cv_at (P := vecPtr M (top + 18446744073709550968#64)) (j := j)
      (c := (vecCap M (top + 18446744073709550968#64)).toNat) (by omega) (by omega)
    have hlo' : (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤
        (vecPtr M (top + 18446744073709550968#64)).toNat + 48 * cs.length := by rw [ej]; omega
    have hn' : (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤
        (env.next M).toNat := by rw [ej]; omega
    refine ⟨claim_keepO hcj hlo' hn' (haj.sub (by omega) (by omega)) hh, ?_⟩
    unfold ClAp
    rw [claim_ptr hlo' hn' hh]
    exact haj
  · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hc, hca⟩

/-- **The claims as a live vector** (`ClaimsV`'s form). -/
theorem CV.live {cs : List ColumnClaim} (h : CV env top M cs) :
    LiveVecAt env Layouts.ColumnClaim.byteSize (ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env)) M
      (top + 18446744073709550968#64) cs := by
  obtain ⟨hl, hc, hc63, hb, hj⟩ := h
  refine ⟨vecPtr M (top + 18446744073709550968#64), (vecCap M (top + 18446744073709550968#64)).toNat,
    { ptr_eq := rfl, cap_eq := ?_, len_eq := ?_, len_le := hc, cap_lt := hc63, elems := fun k hk => (hj k hk).1 },
    ?_⟩
  · exact ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  · rw [← hl]; exact ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  unfold Env.Live
  simp only [Layouts.ColumnClaim.byteSize]
  omega

/-- **The claims moved by `grow_one`**: each claim's bytes copied to the new buffer, the heap below `NEXT` kept, the
    new buffer allocated above `NEXT` (so above every point), the length kept. -/
theorem CV.grow {cs : List ColumnClaim} (h : CV env top M cs)
    (hcopy : ∀ k, k < 48 * cs.length →
      Y.getByte (vecPtr Y (top + 18446744073709550968#64) + BitVec.ofNat 64 k) =
        M.getByte (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 k))
    (hal : (vecPtr M (top + 18446744073709550968#64)).toNat % 8 = 0)
    (hal' : (vecPtr Y (top + 18446744073709550968#64)).toNat % 8 = 0)
    (hP : (env.next M).toNat ≤ (vecPtr Y (top + 18446744073709550968#64)).toNat)
    (hbuf : (vecPtr Y (top + 18446744073709550968#64)).toNat + 48 * (vecCap Y (top + 18446744073709550968#64)).toNat ≤
      (env.next Y).toNat)
    (hcap : cs.length ≤ (vecCap Y (top + 18446744073709550968#64)).toNat)
    (hc63 : (vecCap Y (top + 18446744073709550968#64)).toNat < 2 ^ 63)
    (eL : vecLen Y (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64))
    (hk : HeapKept env M Y) : CV env top Y cs := by
  obtain ⟨hl, hc, -, hb, hj⟩ := h
  have := (env.next Y).isLt
  refine ⟨by rw [eL]; exact hl, hcap, hc63, hbuf, fun j hjl => ?_⟩
  obtain ⟨hcj, -⟩ := hj j hjl
  have ed := cv_at (P := vecPtr Y (top + 18446744073709550968#64)) (j := j)
    (c := (vecCap Y (top + 18446744073709550968#64)).toNat) (by omega) (by omega)
  have es := cv_at (P := vecPtr M (top + 18446744073709550968#64)) (j := j)
    (c := (vecCap M (top + 18446744073709550968#64)).toNat) (by have := (env.next M).isLt; omega) (by omega)
  have hb8 : ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      Y.getMem (vecPtr Y (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
        M.getMem (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) :=
    fun o ho ho8 => by
      have := (env.next M).isLt
      refine ClaimsFromW.word_copy (n := 48) (fun k hk' => ?_) (by rw [ed]; omega) (by rw [es]; omega)
        (by rw [ed]; omega) (by rw [es]; omega) ho ho8
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hcopy _ (by omega)
  have hc' := claim_move hcj hb8 (fun b hb => hk.2 b (by have := cc_pt hcj; unfold InRange at hb; omega)) hk.1
  refine ⟨hc', ?_⟩
  unfold ClAp Ap
  have ep : vecPtr Y (vecPtr Y (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) =
      vecPtr M (vecPtr M (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) := by
    simpa only [vecPtr, Layouts.Vec.ptr] using hb8 8 (by decide) (by decide)
  rw [ep]
  have := cc_pt hcj
  omega

/-! ### The transcript over the heap's stores -/

/-- **The transcript rebuilt at `X`** from `M`'s, over a memory keeping its 360 bytes, `BaseM` at both: its proof
    read from the entry's (`PreA`), allocated before the entry or in a caller's frame. -/
theorem tr_base {ret : Word} {regs : Reg → Word} {m : MachineState} {a : Arg} {tc : Model.TState}
    (hA : PreA env a regs m) (h2 : regs .x2 = top) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hBM : BaseM env ret top regs m M) (hBX : BaseM env ret top regs m X) (hT : TrF env a regs M tc)
    (hk : Keeps M X (regs .x12) Layouts.Transcript.byteSize) : TrF env a regs X tc := by
  obtain ⟨hT, hpf⟩ := hT
  refine ⟨?_, hpf⟩
  have hl := hC.lts hlim
  have hE : TranscriptAt env m (regs .x12) a.t := hA.1.1.2.2.1
  have hq := hA.1.2.1
  rw [h2] at hq
  have ha : (regs .x12).toNat + 360 < 2 ^ 64 := by omega
  have hpa : M.getMem (regs .x12 + 328#64) = m.getMem (regs .x12 + 328#64) := hBM.2.2.2
  have hkm : HeapKept env m X := ⟨hBX.1.1.1, fun b hb => BusBalT.keep_low hC hlim hBX hb⟩
  obtain ⟨hb1, hb2, hs, -, hap, h1, h2', h3⟩ := hT
  have hp := hE.proof
  have hap0 := hE.proof_apart
  simp only [Layouts.Transcript.byteSize, Layouts.Transcript.sponge, Layouts.Transcript.proof,
    Layouts.Transcript.stream_offset, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at *
  have get : ∀ k, k + 8 ≤ 360 → X.getMem (regs .x12 + BitVec.ofNat 64 k) = M.getMem (regs .x12 + BitVec.ofNat 64 k) :=
    fun k hkn => keeps_get hk ha hkn
  have e328 : regs .x12 + BitVec.ofNat 64 328 = regs .x12 + 328#64 := rfl
  have hqk : Keeps m X (m.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize := fun b hb => by
    unfold ProofSafe proofAddr at hq
    simp only [Layouts.Transcript.proof] at hq
    have hS := hC.apSP
    unfold InRange at hb
    unfold Apart at hS hap0
    rw [e328] at hap0
    rcases hq with hq | hq
    · unfold Env.Live at hq; exact BusBalT.keep_low hC hlim hBX (by omega)
    · refine BusBalT.keep_high hlim hBX (by omega) fun ho => ?_
      unfold BusBalT.Out InRange at ho
      simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at ho
      rcases ho with ho | ho | ho
      · omega
      · omega
      · rw [ho, toNat_add_ofNat (by omega)] at hb; omega
  refine ⟨hb1, hb2, hs.keep (by simpa using (by omega : (regs .x12).toNat + 328 < 2 ^ 64)) ?_, ?_, ?_,
    by rw [get _ (by decide)]; exact h1, by rw [get _ (by decide)]; exact h2', ?_⟩
  · simpa using hk.mono (a' := regs .x12) (n' := 328) (by simp) (by omega)
  · rw [get _ (by decide), e328, hpa, hpf]; rw [e328] at hp; exact hp.keep hkm hqk
  · rw [get _ (by decide)]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (regs .x12 + 352#64).toNat = (regs .x12).toNat + 352 := toNat_add_ofNat (by omega)
    apply hk
    constructor <;> rw [toNat_alignToDword, h352] <;> omega

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.CV.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.CV.push
