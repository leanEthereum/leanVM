/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Const

  **Closure 3's constant branch** (labels 280 to 321, pc 560 to 642), where both lanes are absent: `constant(ZERO)`'s
  one-term buffer (40 bytes) allocated through allocate_first_fit's `.site` form (its `Err` a stop through the halt at
  label 320, `cut_err`), the term `[0, 8, 0, 0, 0]` and the header `(1, q, 1)` stored into the slot `a0`, then the
  return (`at610`), the result `constant(0)`, the limb's value.

  ## Main results

  * `cut_err`, `cut_alloc`: an allocation's two branches at a cut, as `StateDerived`'s `alloc_err`, `base_alloc`
  * `at560`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Exit
import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Front

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img cstTerm cstForm)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **An allocation's `Err` branch is a stop** where its size is charged within the peak. -/
theorem cut_err (hO : Ok V L nC nP nS nD A) {D s : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) (hD : D + alignSize s ≤ PK A)
    (hn : galloc g s 8 = none) :
    ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩ :=
  fun fr st r' m' h10 hacc => hO.hstop fr st r' m' ⟨h10, fun hr =>
    galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 ⟨1, rfl⟩ hn (by unfold Room at hr ⊢; omega)⟩ hacc

/-- **`Cut` after an allocation** of `s` bytes into the slot `S = sp + 0x18` (its size word at `Z`), the caller's
`used` raised at `Aw`, then stores `M3` into the new block or the frame's slots below the saves: `Cut` at the drift
raised by the block's size, the block added. -/
theorem cut_alloc (hO : Ok V L nC nP nS nD A) {D s q : Nat} {B : List Hole}
    {r r' : Reg → Word} {M m1 M3 : MachineState} {g g' : LHeap} {lv : List Hole} {S Z Aw : Word}
    (hB : Cut V D B r M g lv) (hS : S.toNat = (spX V).toNat + 0x18)
    (hZ : Z.toNat = S.toNat + 16) (hA : Aw.toNat = V.env.alloc.heap)
    (hN : AffNew V.env g lv (V.τ + D) s 8 q g' S.toNat Aw m1)
    (hfr : ∀ a, ¬(StepW V.env lv (spX V) a ∨ a = S ∨ a = S + 8 ∨ a = S + 16) → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1)
    (hF3 : ∀ a : Word, ¬((⟨q, alignSize s⟩ : Hole).Mem a.toNat ∨
      ((spX V).toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat + 0x48)) →
      M3.getMem a = (m1.setMem Aw (m1.getMem Aw + m1.getMem Z)).getMem a)
    (hcode : M3.code = M.code) (h2 : r' .x2 = spX V) :
    Cut V (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M3 g' (⟨q, alignSize s⟩ :: lv) := by
  have hNd := hN.done Z hZ
  have hfr0 := hO.fr
  have hi := hO.img
  have hl := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hp0 := hB.heap.2.1
  rw [hO.own, List.diff_nil] at hp0
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp0.symm.subset (List.mem_append_right _ hb)
  have e8 : (S + 8).toNat = S.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have e16 : (S + 16).toNat = S.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  have kA : ∀ a : Word, a.toNat ≠ V.env.alloc.heap →
      (m1.setMem Aw (m1.getMem Aw + m1.getMem Z)).getMem a = m1.getMem a := fun a ha =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hF3' : FrameW (fun a : Word => (⟨q, alignSize s⟩ : Hole).Mem a.toNat ∨
      ((spX V).toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat + 0x48))
      (m1.setMem Aw (m1.getMem Aw + m1.getMem Z)) M3 := hF3
  have kM : ∀ a : Word, ¬ StepW V.env lv (spX V) a →
      (a.toNat < (spX V).toNat ∨ (spX V).toNat + 0x48 ≤ a.toNat) →
      a.toNat ≠ V.env.alloc.heap → ¬ (⟨q, alignSize s⟩ : Hole).Mem a.toNat → M3.getMem a = M.getMem a :=
    fun a h1 h3 h4 h5 => by
      rw [hF3 a fun h => h.elim h5 fun h' => by omega, kA a h4]
      refine hfr a ?_
      rintro (h | h | h | h)
      · exact h1 h
      · rw [h] at h3; omega
      · rw [h] at h3; omega
      · rw [h] at h3; omega
  refine ⟨h2, savedX_slots hB.saved fun o' h1 h3 => ?_, ⟨?_, ?_, fun b hb => ?_, by have := hNd.top; omega⟩,
    fun a ha => ?_, ?_, hcode.trans hB.code⟩
  · have := slX_toNat hO (o := o') (by omega)
    refine kM _ (fun h => ?_) (.inr (by omega)) (by omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    rcases h with h | h | h | h
    · omega
    · exact h
    · omega
    · omega
  · refine allocAt_frame hNd.mem hF3' fun a ha => ?_
    rcases ha with ha | ⟨h1, h3⟩
    · exact hNd.keepA ha
    · exact keepA_out hNd.mem.1 ⟨by omega, by omega⟩
  · have e : B ++ [(⟨q, alignSize s⟩ : Hole)] ++ V.live.diff V.own =
        B ++ ⟨q, alignSize s⟩ :: V.live.diff V.own := by
      simp
    rw [e]
    exact (hB.heap.2.1.cons _).trans List.perm_middle.symm
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hB.heap.2.2.1 b hb with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by omega⟩
    · rw [List.mem_singleton.1 hb]
      have := hNd.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
      have := hNd.top
      exact .inr ⟨fun h => hNd.fresh (hlv _ h), by omega⟩
  · by_cases hb : (⟨q, alignSize s⟩ : Hole).Mem a.toNat
    · exact absurd ((hNd.stepW (sp := V.top) hb).mono (fun b hb => hlv b hb) le_rfl) ha
    by_cases hst' : (spX V).toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat + 0x48
    · exact absurd (StepW.stack (by omega) (by omega)) ha
    by_cases hh : a.toNat = V.env.alloc.heap
    · exact absurd (StepW.static (by omega) (by omega)) ha
    rw [hF3 a fun h => h.elim hb hst', kA a hh, hfr a ?_, hB.frame a ha]
    rintro (h | h | h | h)
    · exact ha (h.mono (fun b hb => hlv b hb) (by omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
  · refine EnvH.static_frameW (V.env.static_setMem hst (by omega)) hF3' fun a ha => ?_
    rcases ha with ha | ⟨h1, -⟩
    · simp only [Hole.Mem, Hole.stop] at ha; omega
    · omega

/-- **A new block of a cut misses the slot `a0`.** -/
theorem slot_off (hO : Ok V L nC nP nS nD A) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) {b : Hole} (hb : b ∈ B) {y : Word}
    (hm : b.Mem y.toNat) : ¬((V.R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (V.R0 .x10).toNat + 24) := by
  rintro ⟨h1, h3⟩
  have hown := hO.own
  have hp := hB.heap.2.1
  rw [hown, List.diff_nil] at hp
  have hlv : ∀ c ∈ V.live, c ∈ lv := fun c hc => hp.symm.subset (List.mem_append_right _ hc)
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := by
    rcases hB.heap.2.2.1 b hb with h | ⟨h, -⟩
    · rw [hown] at h; exact absurd h (List.not_mem_nil)
    · exact h
  rcases (slot_apart hO hB.heap.1 hlv h1 h3).2.1 with h | ⟨c, hc, hcm⟩
  · have := blk_img hO.hae hB.heap.1 hbl; have := hO.fr; simp only [Hole.Mem, Hole.stop] at hm; omega
  · have hne : b ≠ c := fun e => hbn (e ▸ hc)
    have := Layout.live_disj hB.heap.1 hbl (hlv c hc) hne
    unfold Disj at this; simp only [Hole.Mem, Hole.stop] at this hm hcm; omega

/-- **A term buffer's last word, then the allocator's `used`, then its first four words** stored: the term
`[0, 8, 0, 0, 0]`. -/
abbrev st4c (M : MachineState) (q Aw u : Word) : MachineState :=
  (((((M.setMem (q + 32#64) 0#64).setMem Aw u).setMem q 0#64).setMem (q + 8#64) 8#64).setMem (q + 16#64)
    0#64).setMem (q + 24#64) 0#64

set_option hygiene false in
/-- Two words apart by their numbers (with `f8` to `f32` in scope). -/
local macro "nev4" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [f8, f16, f24, f32]); omega))

/-- **What `st4c` reads and keeps**: the term `[0, 8, 0, 0, 0]`, and outside it the store of `used`. -/
theorem st4c_get {M : MachineState} {q Aw u : Word} (hq : q.toNat + 40 < 2 ^ 64)
    (hA : Aw.toNat < q.toNat ∨ q.toNat + 40 ≤ Aw.toNat) :
    (st4c M q Aw u).getMem q = 0#64 ∧ (st4c M q Aw u).getMem (q + 8#64) = 8#64 ∧
      (st4c M q Aw u).getMem (q + 16#64) = 0#64 ∧ (st4c M q Aw u).getMem (q + 24#64) = 0#64 ∧
      (st4c M q Aw u).getMem (q + 32#64) = 0#64 ∧
      ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 40 ≤ y.toNat) →
        (st4c M q Aw u).getMem y = (M.setMem Aw u).getMem y := by
  have e : ∀ k, k < 40 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have f8 := e 8 (by omega)
  have f16 := e 16 (by omega)
  have f24 := e 24 (by omega)
  have f32 := e 32 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · simp (disch := nev4) only [st4c, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4c, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4c, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp only [st4c, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4c, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev4) only [st4c, MachineState.getMem_setMem_ne]
    by_cases h : y = Aw
    · subst h; simp only [MachineState.getMem_setMem_eq]
    · simp (disch := first | exact h | nev4) only [MachineState.getMem_setMem_ne]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The constant branch** (label 280), where both lanes are absent: `constant(ZERO)`'s term buffer allocated, its
term and the slot's header `(1, q, 1)` stored, then the return. -/
theorem at560 (hO : Ok V L nC nP nS nD A) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Cut V 0 [] r M g lv) (h8 : r .x8 = V.R0 .x10) (hab : A.a = none ∧ A.b = none) : At V 560 r M := by
  have hPK : PK A = 40 := by
    simp only [PK, closure3P, hab, Option.isSome_none]
    decide
  have hval : A.val = constantRust 0 := by
    have h1 : (A.e.map (A.lanes + ·)).or A.missing = none := hab.1
    have h2 : (A.o.map (A.lanes + ·)).or A.missing = none := hab.2
    simp only [Args.val, layoutLimbRust, h1, h2, ↓reduceIte]
  have hp := hO.hp
  have hL := hO.hL
  have hw := hO.win
  have hf := hO.fr
  have hi := hO.img
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hw
  have eA : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = V.env.alloc.heap := by rw [hO.hA1, hi.1]; rfl
  have ha := hO.haff.site hO.hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.hhalt
  have hAS := AllocAtS.intro hB.heap.1
  have hsp16 : (spX V).toNat % 16 = 0 := by have := hO.al; omega
  have hwin : WindowsH V.env (spX V) M := (hw.callee (by omega)).after hB.code
  have winA : inWindow (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) 8 = true :=
    inWindow_iff.2 (.inr ⟨by rw [eA, hi.1]; omega, by rw [eA, hi.1]; omega⟩)
  have e0 : (spX V + 24#64).toNat = (spX V).toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (spX V + 32#64).toNat = (spX V + 24#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (spX V + 40#64).toNat = (spX V + 24#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have a40 : alignSize 40 = 40 := by decide
  obtain ⟨-, w0, s0⟩ := slot_win hO (k := 0) (by omega) (by omega)
  obtain ⟨-, w8, s8⟩ := slot_win hO (k := 8) (by omega) (by omega)
  obtain ⟨-, w16, s16⟩ := slot_win hO (k := 16) (by omega) (by omega)
  simp only [BitVec.add_zero] at w0 s0
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [610] with [hL] using [ha, hH]
  all_goals try with_reducible first | exact hB.static | exact hwin
  all_goals try
    (intro fr st r' m' h10 hacc
     exact cut_err hO hB (s := 40) (by omega) (AffErr.of_eq hret1_16 e8 (by assumption)) fr st r' m' h10 hacc)
  all_goals try with_reducible first | exact w0 | exact w8 | exact w16 | exact s0 | exact s8 | exact s16
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hN
    have hq := hN.ptr (spX V + 24#64) rfl
    have hDn := hN.done (spX V + 40#64) e16
    subst hq
    have hlo := hDn.lo
    have hhi := hDn.hi
    have hal8 := hDn.al8
    rw [a40] at hhi
    have hq8 : (m1.getMem (spX V + 24#64) + 8#64).toNat = (m1.getMem (spX V + 24#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have hq16 : (m1.getMem (spX V + 24#64) + 16#64).toNat = (m1.getMem (spX V + 24#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have hq24 : (m1.getMem (spX V + 24#64) + 24#64).toNat = (m1.getMem (spX V + 24#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have hq32 : (m1.getMem (spX V + 24#64) + 32#64).toNat = (m1.getMem (spX V + 24#64)).toNat + 32 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17, hB.code])
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17, hB.code]) (by assumption)
        (by decide)
  generalize hQ : m1.getMem (spX V + 24#64) = Q at *
  have hQ40 : Q.toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨t0, t8, t16, t24, t32, kq⟩ := st4c_get (M := m1) (q := Q)
    (Aw := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo)
    (u := m1.getMem (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) + m1.getMem (spX V + 40#64)) hQ40 (by omega)
  have hB1 := cut_alloc hO hB (S := spX V + 24#64) e0 e16 eA hN hret1_14 hret1_15
    (M3 := st4c m1 Q (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo)
      (m1.getMem (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) + m1.getMem (spX V + 40#64)))
    (fun a ha => kq a (by
      by_contra hc'
      exact ha (.inl (by simp only [Hole.Mem, Hole.stop, a40]; omega))))
    (by simp only [st4c, MachineState.code_setMem]; exact hret1_17) (r' := r) hB.hsp
  rw [a40, List.nil_append] at hB1
  obtain ⟨g0, g8, g16, gy⟩ := st3_get (x := V.R0 .x10) (v0 := 1#64) (v8 := Q) (v16 := 1#64)
    (M := st4c m1 Q (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo)
      (m1.getMem (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) + m1.getMem (spX V + 40#64)))
    (by have := slot_lt hO; omega)
  have kQ : ∀ k, k < 40 → _ := fun k hk => gy (Q + BitVec.ofNat 64 k) (slot_off hO hB1 (List.mem_singleton_self _)
    (by simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega))
  have k0 := kQ 0 (by omega)
  rw [BitVec.add_zero] at k0
  have ht : TermAtH _ Q ([], 0) [] := cstTerm (w := 8#64) (k0.trans t0) ((kQ 8 (by omega)).trans t8)
    ((kQ 16 (by omega)).trans t16) (by rw [kQ 24 (by omega), t24]; rfl) (by rw [kQ 32 (by omega), t32]; rfl)
  have hv := cstForm ht hQ40 g0 g8 g16
  rw [← hval] at hv
  exact at610 hO (slot_fin hO hB1 (by omega) gy (by simp only [st4c, MachineState.code_setMem]) rfl hv)

/-- info: 'Rv64mc.ProofF.Layout.Closure3.at560' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at560

end Rv64mc.ProofF.Layout.Closure3
