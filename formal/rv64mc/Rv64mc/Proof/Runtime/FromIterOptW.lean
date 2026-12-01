/-
  Rv64mc.Proof.Runtime.FromIterOptW

  `<Vec<Option<E>> as SpecFromIterNested>::from_iter` over `xs.iter().map(|x| Some(*x))` builds `xs.map some`: a
  functional total contract (`FnT`: precondition `FromIterOptT.FromIterPreT` and `Spec.Keccak.PointSome.Pre`,
  postcondition `FromIterOptT.FromIterPostT` and `PointSome.Post`, or the run ends with `a0 = 2`), and from it the
  windowed partial contract (`specW`, by `HoldsT.holds_abort_code`).

  The proof re-runs `FromIterOptT.total` with values: the loop's invariant (`LInvW`) adds the first `j` elements
  written as `Some` at the block (`ArrayAt 24 OptionEAt`); the source is read through the frame (`src_keeps`: it is
  owned, so no store of the run reaches it), and each pass appends one element (`arr_step`). At the exit the header
  copied to `sret` gives `NewVecOptE` (`post_ok`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `LInvW`

  ## Main results

  * `src_keeps`, `arr_step`, `post_ok`, `loopW`, `tailW`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.FromIterOptT
import Rv64mc.Spec.Keccak.PointSome
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.FromIterOptW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.FromElemT (keep_store data0)
open Rv64mc.Proof.Runtime.FromIterOptT
open Rv64mc.Spec.Keccak.PointSome (NewVecOptE)
open Rv64mc.Gen.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
  (Link tmpl d_c8_131d94e1_words)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromIterPreT env regs m ∧ Spec.Keccak.PointSome.Pre env xs regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FromIterPostT env regs m r' m' ∧ Spec.Keccak.PointSome.Post env xs regs m r' m'

/-- **The functional total contract of `Vec<Option<E>>`'s `from_iter` over `Some`**, for every source. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, HoldsT env p i need (PreF env xs) (PostF env xs) SretVecOut AbortStop

/-- **The windowed partial contract**: the first contract's, under the safety precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, HoldsW env p i need (PreF env xs) (Spec.Keccak.PointSome.Post env xs) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun xs => ((h xs).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h)

variable {env : Env}

/-- **An owned range is kept by a frame that writes nothing but its stack and allocations.** -/
theorem src_keeps {m M : MachineState} {top a : Word} {n : Nat} (h : env.Owned m top a n)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) : Keeps m M a n := fun b hb => by
  have hl := env.layout
  have hn := h.not_next hnx hlim hb
  have hF2 := hF.2.1
  refine hF.2.2 b fun hw => ?_
  unfold InRange at hb
  rcases hw with hw | hw | hw | hw
  · rcases h.1 with h1 | h1 <;> omega
  · rcases h.1 with h1 | h1 <;> omega
  · exact hn hw
  · exact hw

/-- The two limbs of element `j` of an `E` list, read at their addresses. -/
theorem elist_read {m : MachineState} {s a : Word} {es : List (Word × Word)} {j : Nat} (h : EListAt m s es)
    (hj : j < es.length) (ha : a.toNat = s.toNat + 16 * j) :
    m.getMem a = es[j].1 ∧ ∀ a', a'.toNat = a.toNat + 8 → m.getMem a' = es[j].2 := by
  have h1 := h.1
  simp only [Layouts.E.byteSize] at h1
  obtain ⟨e0, e1⟩ := h.2 j hj
  simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at e0 e1
  refine ⟨?_, fun a' ha' => ?_⟩
  · rw [← e0]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_zero, ha, toNat_add_ofNat (by omega)]
  · rw [← e1]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [ha', ha, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

/-- **One pass's stores append `Some e`**: the tag `1` at `q + 24 j`, the limbs behind it. -/
theorem arr_step {M : MachineState} {q a1 a2 a3 : Word} {ys : List (Option E)} {e : E} {v2 v3 : Word}
    (hA : ArrayAt 24 OptionEAt M q ys) (hb : q.toNat + 24 * ys.length + 24 < 2 ^ 64)
    (h1 : a1.toNat = q.toNat + 24 * ys.length) (h2 : a2.toNat = q.toNat + 24 * ys.length + 8)
    (h3 : a3.toNat = q.toNat + 24 * ys.length + 16) (hv2 : v2 = (Model.limbs e).1) (hv3 : v3 = (Model.limbs e).2) :
    ArrayAt 24 OptionEAt (((M.setMem a1 1#64).setMem a2 v2).setMem a3 v3) q (ys ++ [some e]) := by
  have hq : ∀ k c, k ≤ ys.length → c < 24 → (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c).toNat =
      q.toNat + 24 * k + c := fun k c hk hc => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hne : ∀ k c (b : Word), k < ys.length → c < 24 → b.toNat ≥ q.toNat + 24 * ys.length →
      q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c ≠ b := fun k c b hk hc hb' he => by
    have := hq k c hk.le hc; rw [he] at this; omega
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [List.getElem_append_left hk]
    have hk' := hA k hk
    have keep : ∀ c, c < 24 → (((M.setMem a1 1#64).setMem a2 v2).setMem a3 v3).getMem
        (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c) = M.getMem (q + BitVec.ofNat 64 (24 * k) +
          BitVec.ofNat 64 c) := fun c hc => by
      rw [MachineState.getMem_setMem_ne (hne k c a3 hk hc (by omega)),
        MachineState.getMem_setMem_ne (hne k c a2 hk hc (by omega)),
        MachineState.getMem_setMem_ne (hne k c a1 hk hc (by omega))]
    cases hy : ys[k] with
    | none =>
      rw [hy] at hk'
      simp only [OptionEAt] at hk' ⊢
      rw [keep 0 (by decide)]; exact hk'
    | some x =>
      rw [hy] at hk'
      simp only [OptionEAt, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.f0]
        at hk' ⊢
      have r8 : ∀ c, c ≤ 8 → q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 8 + BitVec.ofNat 64 c =
          q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 (8 + c) := fun c hc => by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (by rw [hq k 8 hk.le (by decide)]; omega), hq k 8 hk.le (by decide),
          hq k (8 + c) hk.le (by omega)]
        omega
      rw [r8 0 (by decide), r8 8 (by decide)] at hk' ⊢
      exact ⟨by rw [keep 0 (by decide)]; exact hk'.1, by rw [keep 8 (by decide)]; exact hk'.2.1,
        by rw [keep 16 (by decide)]; exact hk'.2.2⟩
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, OptionEAt, EAt, Layouts.E.c0, Layouts.E.c1,
      Layouts.OptionE.tagOffset, Layouts.OptionE.Some.f0, Layouts.OptionE.Some.tag]
    have e1 : q + BitVec.ofNat 64 (24 * ys.length) + BitVec.ofNat 64 0 = a1 :=
      BitVec.eq_of_toNat_eq (by rw [hq _ 0 le_rfl (by decide), h1]; rfl)
    have e2 : q + BitVec.ofNat 64 (24 * ys.length) + BitVec.ofNat 64 8 + BitVec.ofNat 64 0 = a2 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.add_zero, hq _ 8 le_rfl (by decide), h2])
    have e3 : q + BitVec.ofNat 64 (24 * ys.length) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a3 :=
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by rw [hq _ 8 le_rfl (by decide)]; omega), hq _ 8 le_rfl (by decide), h3])
    have n12 : a1 ≠ a2 := fun h => by rw [h] at h1; omega
    have n13 : a1 ≠ a3 := fun h => by rw [h] at h1; omega
    have n23 : a2 ≠ a3 := fun h => by rw [h] at h2; omega
    rw [e1, e2, e3, MachineState.getMem_setMem_ne n13, MachineState.getMem_setMem_ne n12,
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne n23, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq, hv2, hv3]
    exact ⟨rfl, rfl, rfl⟩

/-- **An array of `Option<E>`s is kept by a memory that keeps its bytes' doublewords.** -/
theorem arr_keep {M M' : MachineState} {q : Word} {ys : List (Option E)} (hA : ArrayAt 24 OptionEAt M q ys)
    (hb : q.toNat + 24 * ys.length < 2 ^ 64)
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + 24 * ys.length → M'.getMem b = M.getMem b) :
    ArrayAt 24 OptionEAt M' q ys := by
  intro k hk'
  have hA' := hA k hk'
  have e0 : (q + BitVec.ofNat 64 (24 * k)).toNat = q.toNat + 24 * k := toNat_add_ofNat (by omega)
  have kk : ∀ c, c < 24 → ∀ b : Word, b.toNat = q.toNat + 24 * k + c → M'.getMem b = M.getMem b :=
    fun c hc b hb' => hk b (by omega) (by omega)
  have t8 : (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 8).toNat = q.toNat + 24 * k + 8 := by
    rw [toNat_add_ofNat (by omega), e0]
  cases hy : ys[k] with
  | none =>
    rw [hy] at hA'
    simp only [OptionEAt, Layouts.OptionE.tagOffset] at hA' ⊢
    rw [kk 0 (by decide) _ (by rw [BitVec.add_zero, e0]; rfl)]; exact hA'
  | some x =>
    rw [hy] at hA'
    simp only [OptionEAt, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.f0]
      at hA' ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [kk 0 (by decide) _ (by rw [BitVec.add_zero, e0]; rfl)]; exact hA'.1
    · rw [kk 8 (by decide) _ (by rw [BitVec.add_zero, t8])]; exact hA'.2.1
    · rw [kk 16 (by decide) _ (by rw [toNat_add_ofNat (by omega), t8])]; exact hA'.2.2

/-- **The header copied to `sret`**: capacity and length `|ys|`, pointer `q`; the array at `q` kept (`sret` is owned,
    the block allocated since the entry), and fresh unless empty. -/
theorem post_ok {m M : MachineState} {top s q c l : Word} {ys : List (Option E)} (hA : ArrayAt 24 OptionEAt M q ys)
    (hown : env.Owned m top s 24) (hw : InWin env s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hc : c.toNat = ys.length) (hl : l.toNat = ys.length)
    (h63 : ys.length < 2 ^ 63)
    (hq : ys.length = 0 ∨ (env.next m).toNat ≤ q.toNat ∧ q.toNat + 24 * ys.length ≤ (env.next M).toNat) :
    NewVecOptE env m (((M.setMem s c).setMem (s + 8#64) q).setMem (s + 16#64) l) s ys := by
  have hlay := env.layout
  have hlt := hw.lt
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : s ≠ s + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : s ≠ s + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : s + 8#64 ≠ s + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hn : env.next (((M.setMem s c).setMem (s + 8#64) q).setMem (s + 16#64) l) = env.next M := by
    rw [Tactic.next_setMem (hw.ne_next_add (o := 16) (by omega)), Tactic.next_setMem (hw.ne_next_add (o := 8)
      (by omega)), Tactic.next_setMem (hw.ne_next (Nat.le_refl _) (by omega))]
  refine ⟨q, ⟨?_, ?_, ?_, le_rfl, h63, ?_⟩, ?_⟩
  · show MachineState.getMem _ (s + 8#64) = q
    rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (s + 0#64) = _
    rw [BitVec.add_zero, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2,
      MachineState.getMem_setMem_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · show MachineState.getMem _ (s + 16#64) = _
    rw [MachineState.getMem_setMem_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · rcases hq with h0 | ⟨hq1, hq2⟩
    · intro k hk; omega
    · refine arr_keep hA (by omega) fun b hb1 hb2 => ?_
      have ha : ∀ a : Word, s.toNat ≤ a.toNat → a.toNat < s.toNat + 24 → b ≠ a := fun a h1 h2 e => by
        rw [e] at hb1 hb2; rcases hown.1 with h | h <;> omega
      rw [MachineState.getMem_setMem_ne (ha _ (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ha _ (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ha _ (by omega) (by omega))]
  · rcases hq with h0 | ⟨hq1, hq2⟩
    · exact .inl h0
    · exact .inr ⟨hq1, by rw [hn]; simp only [Layouts.OptionE.byteSize]; omega⟩

/-- `LInv` with the first `j = |xs| - (k + 1)` elements written as `Some` at the block. -/
def LInvW (env : Env) (xs : List E) (m M0 : MachineState) (top ret q : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m M0 top ret q regs k R M ∧ R .x13 = 1#64 ∧
    ArrayAt 24 OptionEAt M q ((xs.take (xs.length - (k + 1))).map some)

set_option rv_sym.heap true in
/-- **The loop with the values**, from its head; past its last pass the header is copied to `sret`. -/
theorem loopW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 80 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m M0 : MachineState} {q : Word} {xs : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF env xs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreF env xs regs m) (htop : regs .x2 = top)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0)
    (hs1 : (regs .x11).toNat ≤ (regs .x12).toNat) (hs2 : ((regs .x12).toNat - (regs .x11).toNat) % 16 = 0)
    (hsw : InWin env (regs .x11) ((regs .x12).toNat - (regs .x11).toNat)) (hs8 : (regs .x11).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat)
    (hnw : ((regs .x12 - regs .x11) >>> 4).toNat = ((regs .x12).toNat - (regs .x11).toNat) / 16)
    (h63 : 24 * (((regs .x12).toNat - (regs .x11).toNat) / 16) < 2 ^ 63)
    (hpos : 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16)
    (hfr : env.Fresh m M0 q (24 * (((regs .x12).toNat - (regs .x11).toNat) / 16))) (hq8 : q.toNat % 8 = 0)
    (hF0 : (env.next M0).toNat ≤ env.heapEnd.toNat) :
    ∀ k R M, LInvW env xs m M0 top ret q regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨-, -, hxs, hlen, hso⟩ := hpre
  simp only [Layouts.E.byteSize] at hlen hso
  rw [htop] at hso
  have hnl : ((regs .x12).toNat - (regs .x11).toNat) / 16 = xs.length := by omega
  refine Total.loop (I := rvIsa) (LInvW env xs m M0 top ret q regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hk1, hq1, hq2, hq3, hq4, hq5, hK, hF, hS, hcode, hnM⟩, h13, hA⟩ := id hI
  clear hK
  have hkeep := src_keeps hso hnx (by omega) hF
  rv_introT hI
  simp only [hdr, saved] at hI_17
  have hd16 : (regs .x12).toNat - (regs .x11).toNat = 16 * (((regs .x12).toNat - (regs .x11).toNat) / 16) := by
    omega
  generalize ((regs .x12).toNat - (regs .x11).toNat) / 16 = n at *
  have hx16 : (R .x9 + 16#64).toNat = (R .x9).toNat + 16 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  have hy24 : (R .x11 + 24#64).toNat = (R .x11).toNat + 24 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  rv_symT hp stop [122]
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hx16]; subst h0; omega))
    clear hc
    have hlo : (env.next m).toNat + 16 ≤ (R .x11).toNat := by omega
    have hhi : (R .x11).toNat + 8 ≤ (env.next M).toNat := by rw [hnM]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · have ht80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
        Multilinear.slot_toNat (by decide) (by omega) (by decide)
      have := hnM ▸ hF0
      have e16 : (R .x11 + 18446744073709551600#64).toNat = (R .x11).toNat - 16 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have e8 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      exact keep_store (keep_store (keep_store hI_17 (by rw [e16]; omega)) (by rw [e8]; omega)) (by omega)
    · have hj : xs.length - (k + 1) < xs.length := by omega
      have e9 : (R .x9 + 18446744073709551608#64).toNat = (regs .x11).toNat + 16 * (xs.length - (k + 1)) := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have hr := elist_read hxs (j := xs.length - (k + 1)) (by simpa using hj) e9
      have hm1 := hkeep (R .x9 + 18446744073709551608#64) (show InRange _ _ _ by unfold InRange; omega)
      have hm2 := hkeep (R .x9) (show InRange _ _ _ by unfold InRange; omega)
      rw [show xs.length - (k - 1 + 1) = (xs.length - (k + 1)) + 1 by omega,
        List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton]
      refine arr_step hA ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try simp only [List.length_map, List.length_take, Nat.min_eq_left hj.le]
      · omega
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · omega
      · rw [hm1, hr.1, List.getElem_map]
      · rw [hm2, hr.2 _ (by omega), List.getElem_map]
  · -- past the last pass
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [hx16] at this; omega
    clear hc
    subst hk0
    clear hsw hs8 hk1 hq1
    have hj : xs.length - 1 < xs.length := by omega
    have e9 : (R .x9 + 18446744073709551608#64).toNat = (regs .x11).toNat + 16 * (xs.length - 1) := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hr := elist_read hxs (j := xs.length - 1) (by simpa using hj) e9
    have hm1 := hkeep (R .x9 + 18446744073709551608#64) (show InRange _ _ _ by unfold InRange; omega)
    have hm2 := hkeep (R .x9) (show InRange _ _ _ by unfold InRange; omega)
    have hA' : ArrayAt 24 OptionEAt (((M.setMem (R .x11 + 18446744073709551600#64) 1#64).setMem
        (R .x11 + 18446744073709551608#64) (M.getMem (R .x9 + 18446744073709551608#64))).setMem (R .x11)
        (M.getMem (R .x9))) q (xs.map some) := by
      have := arr_step (e := xs[xs.length - 1]) (a1 := R .x11 + 18446744073709551600#64)
        (a2 := R .x11 + 18446744073709551608#64) (a3 := R .x11)
        (v2 := M.getMem (R .x9 + 18446744073709551608#64)) (v3 := M.getMem (R .x9)) hA ?_ ?_ ?_ ?_ ?_ ?_
      · have ht : (xs.take (xs.length - (0 + 1))).map some ++ [some xs[xs.length - 1]] = xs.map some := by
          rw [← List.map_singleton, ← List.map_append, Nat.zero_add, ← List.take_succ_eq_append_getElem hj,
            Nat.sub_add_cancel (by omega), List.take_length]
        rwa [ht] at this
      all_goals try simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.sub_le _ _), Nat.zero_add]
      · omega
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · omega
      · rw [hm1, hr.1, List.getElem_map]
      · rw [hm2, hr.2 _ (by omega), List.getElem_map]
    have hnS : env.next (((M.setMem (R .x11 + 18446744073709551600#64) 1#64).setMem
        (R .x11 + 18446744073709551608#64) (M.getMem (R .x9 + 18446744073709551608#64))).setMem (R .x11)
        (M.getMem (R .x9))) = env.next M := by
      have a16 : (R .x11 + 18446744073709551600#64).toNat = (R .x11).toNat - 16 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have a8 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
        Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [a8] at this; omega),
        Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [a16] at this; omega)]
    have hfin : True → ∀ c l : Word, c.toNat = n → l.toNat = n →
        NewVecOptE env m ((((((M.setMem (R .x11 + 18446744073709551600#64) 1#64).setMem
          (R .x11 + 18446744073709551608#64) (M.getMem (R .x9 + 18446744073709551608#64))).setMem (R .x11)
          (M.getMem (R .x9))).setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l)
          (regs .x10) (xs.map some) := fun _ c l hc hl =>
      post_ok hA' hown hwin (by omega) (by rw [hnS, hnM]; exact hF0) (by rw [List.length_map]; omega)
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
        (.inr ⟨hfr1, by rw [List.length_map, hnS, hnM]; omega⟩)
    clear hA hxs hkeep hso hm1 hm2 hr hA' hlen hj e9 hnS
    rv_symT hp
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    exact hfin trivial _ _ hnw hnw

set_option rv_sym.heap true in
/-- **From `reserve`'s return, with the values**: an empty source straight to the copy, else into the loop. -/
theorem tailW {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 80 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {xs : List E}
    (hk : ∀ r' m', HoldsT.post env (PostF env xs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreF env xs regs m) (htop : regs .x2 = top)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize) (hwin : InWin env (regs .x10) Layouts.Vec.byteSize)
    (hal : (regs .x10).toNat % 8 = 0) (hsrc : SrcT env (regs .x11) (regs .x12))
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hnw : ((regs .x12 - regs .x11) >>> 4).toNat = ((regs .x12).toNat - (regs .x11).toNat) / 16)
    (h63 : 24 * (((regs .x12).toNat - (regs .x11).toNat) / 16) < 2 ^ 63)
    (R : Reg → Word) (M : MachineState) (hR : TailRegs top regs R) (c q : Word)
    (hK : ∀ a, top + 18446744073709551536#64 ≤ a → M.getMem a = (hdr (saved m top ret regs) top c q).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hcq : (((regs .x12).toNat - (regs .x11).toNat) / 16 = 0 ∧ c = 0#64) ∨
      (c = (regs .x12 - regs .x11) >>> 4 ∧ 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16 ∧
        env.Fresh m M q (24 * (((regs .x12).toNat - (regs .x11).toNat) / 16)) ∧ q.toNat % 8 = 0)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hK' := hK
  simp only [hdr, saved] at hK
  have hnl : ((regs .x12).toNat - (regs .x11).toNat) / 16 = xs.length := by
    have := hpre.2.2.2.1; simp only [Layouts.E.byteSize] at this; omega
  have hpre' := hpre
  rv_introT hR
  obtain ⟨hs1, hs2, hs3⟩ := hsrc
  rcases hcq with ⟨hn0, rfl⟩ | ⟨rfl, hpos, hfr, hq8⟩
  · have hfin : True → ∀ c' l q' : Word, c'.toNat = 0 → l.toNat = 0 →
        NewVecOptE env m (((M.setMem (regs .x10) c').setMem (regs .x10 + 8#64) q').setMem (regs .x10 + 16#64) l)
          (regs .x10) (xs.map some) := fun _ c' l q' hc' hl =>
      post_ok (fun k hk => absurd hk (by simp only [List.length_map]; omega)) hown hwin (by omega) hF.2.1
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
        (.inl (by rw [List.length_map]; omega))
    clear hpre hpre'
    rv_symT hp stop [106]
    all_goals try (exfalso; exact hc (BitVec.eq_of_toNat_eq (by omega)))
    all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
    all_goals try rv_closeT
    exact hfin trivial _ _ _ rfl rfl
  · have hfr1 := hfr.1
    have hfr2 := hfr.2
    have hFn := hF.2.1
    rv_symT hp stop [106]
    all_goals try (exfalso; have := congrArg BitVec.toNat hc; omega)
    have hsw := hs3.resolve_left hc
    have hsw' := hsw.1
    unfold InWin at hsw'
    have hb8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hsh : ((regs .x12 - regs .x11) >>> 4 <<< 4).toNat = (regs .x12).toNat - (regs .x11).toNat := by
      rw [BitVec.toNat_shiftLeft, hnw, Nat.shiftLeft_eq]; omega
    have he8 : (regs .x11 + 8#64 + (regs .x12 - regs .x11) >>> 4 <<< 4).toNat = (regs .x12).toNat + 8 := by
      rw [BitVec.toNat_add, hb8, hsh]; omega
    have hq16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
    refine loopW hp hn hk hpre' htop hstk hnx hown hwin hal hs1 hs2 hsw.1 hsw.2 hW h16 hge hnw h63 hpos hfr hq8 hFn
      (((regs .x12).toNat - (regs .x11).toNat) / 16 - 1) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK', hF, hS, hcode, rfl⟩, rfl, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals rv_closeT
    rw [show xs.length - (((regs .x12).toNat - (regs .x11).toNat) / 16 - 1 + 1) = 0 by omega]
    intro k hk; simp at hk

set_option rv_sym.heap true in
/-- **`Vec<Option<E>>`'s `from_iter` over `Some` builds `xs.map some`**, with 80 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_131d94e1, d_c8_131d94e1_words)])
    {need needA needR needH : Nat} (hnA : 80 + needA ≤ need) (hnR : 80 + needR ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocT.AllocSpecT env p L.alloc.idx needA) (hres : ReserveT.ReserveSpecT env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := by
  intro xs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [80] with [hL, hw] using [hal', hres, hhe]
  · exact (data0 hpre_20 hdata Nat.one_pos).1
  · exact (data0 hpre_20 hdata Nat.one_pos).2
  all_goals have hov := ovf2 hpre_10 hpre_11 hc_1
  all_goals have hpf : PreF env xs regs m := ⟨⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11, hpre_12⟩⟩,
    ⟨hpre_13, hpre_14⟩, hpre_15, hpre_16, ⟨hpre_17, hpre_18⟩⟩
  on_goal 11 =>
    refine tailW hp (by omega) hk hpf hpre_2 hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_20 hpre_19 hpre_20.next_ge hpre_20.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11) >>> 4) (r2 .x10)
      (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_25.trans hret2_19) ?_
  on_goal 5 =>
    refine tailW hp (by omega) hk hpf hpre_2 hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_20 hpre_19 hpre_20.next_ge hpre_20.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11 &&& 18446744073709551600#64) + (regs .x12 - regs .x11) >>> 4 <<< 3) 8#64
      (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_25 ?_
  all_goals try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := saved_frame hlim hpre_5
    have h24 := hov.2.1
  -- no bytes: the dangling pointer
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).1
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega) fun b hb => grow_stack hlim rfl hb
  · have h0 := congrArg BitVec.toNat hc
    exact Or.inl ⟨by simp only [BitVec.toNat_ofNat] at h0; omega, hc⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim (Tactic.frame_call hF0 hret2_14 (by omega))) hret3_14
      (by omega) fun b hb => grow_stack hlim rfl hb
  · have hpos : 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16 :=
      Nat.pos_of_ne_zero fun h => hc_2 (BitVec.eq_of_toNat_eq (by rw [h24, h]; rfl))
    have hn3 := hret3_14.1
    have s56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, hpos, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [h24] at hret2_18
    omega


end Rv64mc.Proof.Runtime.FromIterOptW

/-- info: 'Rv64mc.Proof.Runtime.FromIterOptW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromIterOptW.total
