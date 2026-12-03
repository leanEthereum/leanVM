/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Iter

  **One pass of `add_scaled`'s outer loop** (label 81, pc 162, back to it or to the epilogue at label 308): the
  search (`head`), then the update (`update`, `upd_core`) or the insert (`insert`, `ins_core`), from `Inv` after `k`
  terms of `other` to `Inv` after `k + 1`, or past the last term to `Core` after `|g|`.

  ## Main results

  * `monosAt_of_form`: `self`'s monomials as the search reads them, from `FormAtH` with its blocks in the heap
  * `form_len`, `form_cap`, `form_coef`: `self`'s length, capacity and coefficient words from `FormAtH`
  * `room_mono`, `monoCost_take_le`, `stopA_room`, `stopG_room`: the stops' arithmetic, down to no `Room` for
    `addScaledP`
  * `term_of`: `other`'s term `k` at the loop's head, kept from the entry
  * `self_at`, `SMem.keep`, `UsizesAt.keep`: `self`'s header's place, and what the search keeps
  * `iter`: one pass, in the shape of `Auto.loopUp`'s body
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.InsCore
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Alloc.Hyps
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)

variable {env : EnvH}

theorem add_ofNat_eq (x : Word) (n : Nat) : x + BitVec.ofNat 64 n = BitVec.ofNat 64 (x.toNat + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- **A block of a `Form`'s in the heap** is 8-aligned, between the image heap's bottom and top. -/
theorem blk_img (hae : env.alloc = AllocEnv.image) {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hA : AllocAt env.alloc M gh lv) {b : Hole} (hb : b ∈ lv) :
    b.addr % 8 = 0 ∧ 0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hk := hA.1.2.2.1.block b hb
  rw [hA.1.1, hA.1.2.1, Ib, It] at hk
  simp only [Hole.stop] at hk
  obtain ⟨-, ⟨c, hc⟩, -, h1, h2⟩ := hk
  omega

/-- **`self`'s monomials as the search reads them**: from `FormAtH` at `a` with its blocks in the heap, the terms'
buffer's pointer at `a + 8`, each monomial's length and pointer, its words where non-empty. -/
theorem monosAt_of_form (hae : env.alloc = AllocEnv.image) {M : MachineState} {gh : LHeap} {lv bs : List Hole}
    (hA : AllocAt env.alloc M gh lv) (hsub : ∀ b ∈ bs, b ∈ lv) {a : Word}
    {ts : List (List Nat × LeanVM.Parameters.E)} (hF : FormAtH M a ⟨ts⟩ bs) :
    ts.map (·.1) = [] ∨ MonosAt M (M.getMem (a + 8#64)).toNat (ts.map (·.1)) := by
  rcases eq_or_ne ts [] with h0 | hne
  · exact .inl (by simp [h0])
  refine .inr ?_
  unfold FormAtH at hF
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF
  obtain ⟨cap, buf, ebs, -, -, hle, -, hov, hbuf, harr, rfl⟩ := VecAtH.arr hF
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at hov hbuf harr
  generalize M.getMem (a + 8#64) = P at hov hbuf harr ⊢
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf hov harr hle
  have hl0 : 0 < ts.length := List.length_pos_iff.2 hne
  obtain ⟨bb, rfl, hba, hbs⟩ :
      ∃ bb : Hole, buf = [bb] ∧ bb.addr = P.toNat ∧ bb.size = alignSize (40 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hbi := blk_img hae hA (hsub bb (List.mem_cons_self ..))
  have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap)
  unfold MonosAt; simp only [List.length_map]
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  have hel := harr.2 j hj (by rw [harr.1]; exact hj)
  simp only [List.getElem_map]
  obtain ⟨hu, -⟩ := hel
  unfold UsizeVecAtH PVecAtH at hu
  obtain ⟨cap', buf', ebs', -, hl', hle', -, hov', hbuf', harr', he'⟩ := VecAtH.arr hu
  have e0 : P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0 =
      BitVec.ofNat 64 (P.toNat + 40 * j) := by
    rw [show BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0 = 0#64 from rfl, BitVec.add_zero, add_ofNat_eq]
  rw [e0] at hl' hov' hbuf' harr'
  have ec : ∀ o, BitVec.ofNat 64 (P.toNat + 40 * j) + BitVec.ofNat 64 o = BitVec.ofNat 64 (P.toNat + 40 * j + o) := by
    intro o; rw [add_ofNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ec] at hl' hov' hbuf' harr'
  refine ⟨hl', _, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], ?_⟩
  generalize M.getMem (BitVec.ofNat 64 (P.toNat + 40 * j + GenF.Layouts.Vec.ptr)) = q at hov' hbuf' harr'
  rcases eq_or_ne ts[j].1 [] with hm | hm
  · exact .inl hm
  refine .inr ?_
  have hm0 : 0 < ts[j].1.length := List.length_pos_iff.2 hm
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hbuf' hov' harr'
  obtain ⟨bq, rfl, hqa, hqs⟩ :
      ∃ bq : Hole, buf' = [bq] ∧ bq.addr = q.toNat ∧ bq.size = alignSize (8 * cap') := by
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hjb : ebs[j]'(by rw [harr.1]; exact hj) ∈ ebs := List.getElem_mem _
  have hbq : bq ∈ [bb] ++ ebs.flatten :=
    List.mem_append_right _ (List.mem_flatten.2 ⟨_, hjb, by rw [he']; exact List.mem_cons_self ..⟩)
  have hqi := blk_img hae hA (hsub bq hbq)
  have hal' := Rv64mc.ProofF.Layout.le_alignSize' (8 * cap')
  refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := harr'.2 i hi (by rw [harr'.1]; exact hi)
  refine ⟨h1, ?_⟩
  rw [add_ofNat_eq] at h2
  exact h2

/-- **`self`'s length word** from `FormAtH`. -/
theorem form_len {M : MachineState} {a : Word} {ts : List (List Nat × LeanVM.Parameters.E)} {bs : List Hole}
    (hF : FormAtH M a ⟨ts⟩ bs) : M.getMem (a + 16#64) = BitVec.ofNat 64 ts.length := by
  unfold FormAtH at hF
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF
  obtain ⟨-, -, -, -, hl, -⟩ := VecAtH.arr hF
  exact hl

/-- **`self`'s capacity, its buffer in the heap**: the capacity word below `2 ^ 32`, the length at most it, the
buffer the grow frees owned. -/
theorem form_cap (hae : env.alloc = AllocEnv.image) {M : MachineState} {gh : LHeap} {lv bs : List Hole}
    (hA : AllocAt env.alloc M gh lv) (hsub : ∀ b ∈ bs, b ∈ lv) {a : Word}
    {ts : List (List Nat × LeanVM.Parameters.E)} (hF : FormAtH M a ⟨ts⟩ bs) {c : Nat}
    (hc : M.getMem a = BitVec.ofNat 64 c) (hc64 : c < 2 ^ 64) :
    c < 2 ^ 32 ∧ ts.length ≤ c ∧ ∀ b ∈ oldBlocks c (M.getMem (a + 8#64)).toNat 40, b ∈ bs := by
  unfold FormAtH at hF
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF
  obtain ⟨cap, buf, ebs, hcw, -, hle, hlt, -, hbuf, -, rfl⟩ := VecAtH.arr hF
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero, hc] at hcw
  have e := congrArg BitVec.toNat hcw
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hlt] at e
  subst e
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at hbuf
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf hle
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, bb, rfl, hba, hbs⟩
  · refine ⟨by omega, hle, fun b hb => ?_⟩
    simp [oldBlocks, show c = 0 by omega] at hb
  · have hbi := blk_img hae hA (hsub bb (List.mem_cons_self ..))
    have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * c)
    refine ⟨by omega, hle, fun b hb => ?_⟩
    have hc0 : c ≠ 0 := by omega
    simp only [oldBlocks, hc0, ↓reduceIte, List.mem_singleton] at hb
    subst hb
    have : bb = ⟨bb.addr, bb.size⟩ := rfl
    rw [this, hba, hbs]
    exact List.mem_cons_self ..

/-- **`self`'s term `j`'s coefficient words** from `FormAtH`. -/
theorem form_coef {M : MachineState} {a : Word} {ts : List (List Nat × LeanVM.Parameters.E)} {bs : List Hole}
    (hF : FormAtH M a ⟨ts⟩ bs) {j : Nat} (hj : j < ts.length) :
    M.getMem (BitVec.ofNat 64 ((M.getMem (a + 8#64)).toNat + 40 * j) + 24#64) = (Model.limbs ts[j].2).1 ∧
      M.getMem (BitVec.ofNat 64 ((M.getMem (a + 8#64)).toNat + 40 * j) + 32#64) = (Model.limbs ts[j].2).2 := by
  unfold FormAtH at hF
  rw [show ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x from fun x => BitVec.add_zero x] at hF
  obtain ⟨_, _, _, -, -, -, -, -, -, harr, -⟩ := VecAtH.arr hF
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl] at harr
  have hel := harr.2 j hj (by rw [harr.1]; exact hj)
  obtain ⟨-, h24, h32⟩ := hel
  generalize M.getMem (a + 8#64) = P at h24 h32 ⊢
  have e : ∀ o, P + BitVec.ofNat 64 (GenF.Layouts.VecUsizeE.byteSize * j) +
      BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f1 +
      BitVec.ofNat 64 o = BitVec.ofNat 64 (P.toNat + 40 * j) + BitVec.ofNat 64 (24 + o) := fun o => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.VecUsizeE.byteSize, GenF.Layouts.VecUsizeE.f1]
    omega
  have e0 := e GenF.Layouts.E.c0
  have e1 := e GenF.Layouts.E.c1
  rw [e0] at h24
  rw [e1] at h32
  exact ⟨h24, h32⟩

/-- **`Room` for less**, from a lower start. -/
theorem room_mono {ae : AllocEnv} {τ P τ' X : Nat} (h : Room ae τ P) (hle : τ' + X ≤ τ + P) : Room ae τ' X := by
  unfold Room at *; omega

theorem monoCost_take_le (g : Form) (k : Nat) : monoCost ⟨g.terms.take k⟩ ≤ monoCost g := by
  unfold monoCost
  conv_rhs => rw [← List.take_append_drop k g.terms]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- **`usize`s kept** by a memory that keeps their words. -/
theorem UsizesAt.keep {M M' : MachineState} {pa : Nat} {xs : List Nat} (h : UsizesAt M pa xs)
    (hk : ∀ y : Word, pa ≤ y.toNat → y.toNat < pa + 8 * xs.length → M'.getMem y = M.getMem y) :
    UsizesAt M' pa xs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun j hj => ⟨(h4 j hj).1, ?_⟩⟩
  rw [hk _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)]
  exact (h4 j hj).2

/-- **What the search keeps**: a word below the stack, or in the frame but `sp + 0x38`. -/
theorem SMem.keep {sp : Word} {len : Nat} {M M' : MachineState} (h : SMem env sp len M M')
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x38 < 2 ^ 64) {a : Word}
    (ha : a.toNat < env.stackLimit.toNat ∨ (sp.toNat ≤ a.toNat ∧ a.toNat ≠ sp.toNat + 0x38)) :
    M'.getMem a = M.getMem a := by
  refine h.2.1 a (fun he => ?_) fun ⟨h1, h2⟩ => by omega
  have e : a.toNat = sp.toNat + 0x38 := by rw [he]; exact toNat_add_ofNat hsp
  omega

theorem inWindow_of {a : Word} {w : Nat}
    (h : (0x10000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x78000000) ∨ (0xa0000000 ≤ a.toNat ∧ a.toNat + w ≤ 0xc0000000)) :
    inWindow a w = true := by
  unfold inWindow
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- **`self`'s header** 8-aligned, on the stack above the entry's `sp` or inside the image heap. -/
theorem self_at (hae : env.alloc = AllocEnv.image) {E : En} (hh : HdrE E) {M : MachineState} {gh : LHeap}
    {lv bs : List Hole} (hA : AllocAt env.alloc M gh lv) (hp : lv.Perm (bs ++ E.lv.diff E.own)) :
    E.self.toNat % 8 = 0 ∧ ((E.regs .x2).toNat ≤ E.self.toNat ∧ E.self.toNat + 24 ≤ 0xc0000000 ∨
      0x20000000 ≤ E.self.toNat ∧ E.self.toNat + 24 ≤ 0x78000000) := by
  obtain ⟨h8, h | ⟨c, hc, hco, h1, h2⟩⟩ := hh
  · exact ⟨h8, .inl h⟩
  · have hcl : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
    have := blk_img hae hA hcl
    simp only [Hole.stop, GenF.Layouts.Form.byteSize] at h2
    exact ⟨h8, .inr ⟨by omega, by omega⟩⟩

/-- **`other`'s term `k` at `M`**: where the term lies, its block in use, and its words, kept from the entry since
they lie in an unowned block. -/
theorem term_of (hae : env.alloc = AllocEnv.image) {E : En} (hO : OtherT E) {M : MachineState} {gh : LHeap}
    {lv bs : List Hole} (hfw : FrameW (E.W env) E.m M) (hA : AllocAt env.alloc M gh lv)
    (hp : lv.Perm (bs ++ E.lv.diff E.own)) {k : Nat} (hk : k < E.g.terms.length) :
    (E.gp + 40 * k) % 8 = 0 ∧ 0x20000000 ≤ E.gp + 40 * k ∧ E.gp + 40 * k + 40 ≤ 0x78000000 ∧
    (∃ c ∈ lv, c.addr ≤ E.gp + 40 * k ∧ E.gp + 40 * k + 40 ≤ c.stop) ∧
    ∃ pb, M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 8#64) = BitVec.ofNat 64 pb ∧
      M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 16#64) = BitVec.ofNat 64 E.g.terms[k].1.length ∧
      M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 24#64) = (Model.limbs E.g.terms[k].2).1 ∧
      M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 32#64) = (Model.limbs E.g.terms[k].2).2 ∧
      (E.g.terms[k].1 = [] ∨ UsizesAt M pb E.g.terms[k].1 ∧
        ∃ c ∈ lv, c.addr ≤ pb ∧ pb + 8 * E.g.terms[k].1.length ≤ c.stop) := by
  obtain ⟨h8, ⟨c, hcU, hc1, hc2⟩, pb, w8, w16, w24, w32, hb⟩ := hO k hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  obtain ⟨Ih, -⟩ := imgFacts hae
  have hly := env.layout
  have mem : ∀ {c : Hole}, Unowned E c → c ∈ lv := fun hc =>
    hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc.1 hc.2.1))
  have keep : ∀ {c : Hole}, Unowned E c → ∀ y : Word, c.Mem y.toNat → M.getMem y = E.m.getMem y := fun hc y hy => by
    have hbi := blk_img hae hA (mem hc)
    exact hfw y (En.notW (by omega) (by omega) hc (by simp only [Hole.stop]; omega) hy)
  have hbi := blk_img hae hA (mem hcU)
  simp only [Hole.stop] at hc2
  have t : ∀ o, o < 40 → (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o).toNat = E.gp + 40 * k + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  have kw : ∀ o, o < 40 → M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) =
      E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) := fun o ho =>
    keep hcU _ (by simp only [Hole.Mem, Hole.stop]; rw [t o ho]; omega)
  refine ⟨h8, by omega, by omega, ⟨c, mem hcU, hc1, by simp only [Hole.stop]; omega⟩, pb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kw 8 (by omega)]; exact w8
  · rw [kw 16 (by omega)]; exact w16
  · rw [kw 24 (by omega)]; exact w24
  · rw [kw 32 (by omega)]; exact w32
  · refine hb.imp_right fun ⟨hu, c', hc', h1, h2⟩ => ⟨hu.keep fun y y1 y2 => keep hc' y ?_, c', mem hc', h1, h2⟩
    simp only [Hole.Mem, Hole.stop] at h2 ⊢
    omega

/-- **The clone's stop**: a failed allocation of the monomial's buffer leaves no room for `add_scaled`'s peak. -/
theorem stopA_room {E : En} {k : Nat} (hk : k < E.g.terms.length) {gh : LHeap} {lv : List Hole}
    (hg : GhostOk env.alloc gh lv)
    (hhi : gh.list.hi ≤ E.τ + growsP 40 E.cap0 (E.pre k).length + monoCost ⟨E.g.terms.take k⟩)
    (hb : E.g.terms[k].1 ≠ []) (hn : galloc gh (8 * E.g.terms[k].1.length) 8 = none) :
    ¬ Room env.alloc E.τ (addScaledP E.f E.g E.cap0) := fun hr => by
  refine galloc_none_not_room hg (le_refl _) ⟨1, rfl⟩ hn (room_mono hr ?_)
  have h1 : growsP 40 E.cap0 (E.pre k).length ≤ growsP 40 E.cap0 (E.f.terms.length + E.g.terms.length) :=
    growsP_mono _ _ ((pre_length_le hk.le).trans (by omega))
  have h2 := monoCost_take_succ E.g hk
  have h3 := monoCost_take_le E.g (k + 1)
  have hl : E.g.terms[k].1.length ≠ 0 := fun h => hb (List.eq_nil_of_length_eq_zero h)
  have h4 : bufCost 8 E.g.terms[k].1.length = alignSize (8 * E.g.terms[k].1.length) := by
    simp only [bufCost, hl, ↓reduceIte]
  unfold addScaledP
  simp only [GenF.Layouts.VecUsizeE.byteSize]
  omega

/-- **The grow's stop**: `self` full, a failed or overflowing grow leaves no room for `add_scaled`'s peak. -/
theorem stopG_room (hae : env.alloc = AllocEnv.image) {E : En} {k : Nat} (hk : k < E.g.terms.length) {gh : LHeap}
    (hhi : gh.list.hi ≤ E.τ + growsP 40 E.cap0 (E.pre k).length + monoCost ⟨E.g.terms.take k⟩)
    {cap ptr : Nat} (hcap : cap = capTo E.cap0 (E.pre k).length) (hlen : (E.pre k).length = cap)
    {g1 : LHeap} {lv1 : List Hole} (hg1 : GhostOk env.alloc g1 lv1) (hown : ∀ b ∈ oldBlocks cap ptr 40, b ∈ lv1)
    (h1 : g1.list.hi ≤ gh.list.hi + bufCost 8 E.g.terms[k].1.length)
    (hc : GrowOvf (max (2 * cap) 4) 8 40 ∨ growStep g1 cap ptr (max (2 * cap) 4) 8 40 = none) :
    ¬ Room env.alloc E.τ (addScaledP E.f E.g E.cap0) := fun hr => by
  have hs := growsP_succ 40 E.cap0 (E.pre k).length
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hlen.trans hcap)), ← hcap] at hs
  have h2 : growsP 40 E.cap0 ((E.pre k).length + 1) ≤
      growsP 40 E.cap0 (E.f.terms.length + E.g.terms.length) :=
    growsP_mono _ _ ((Nat.add_le_add_right (pre_length_le hk.le) 1).trans (by omega))
  have h3 := monoCost_take_succ E.g hk
  have h4 := monoCost_take_le E.g (k + 1)
  have hroom : Room env.alloc g1.list.hi (alignSize (40 * max (2 * cap) 4)) := by
    refine room_mono hr ?_
    unfold addScaledP
    simp only [GenF.Layouts.VecUsizeE.byteSize]
    omega
  rcases hc with hc | hc
  · unfold GrowOvf at hc
    unfold Room at hroom
    have := Rv64mc.ProofF.Layout.le_alignSize' (40 * max (2 * cap) 4)
    rw [(imgFacts hae).2.2.2.2.2.2.2.2.2.2.2] at hroom
    generalize max (2 * cap) 4 = X at hc hroom this
    omega
  · obtain ⟨r, hr'⟩ := growStep_some (own := oldBlocks cap ptr 40) hg1 (le_refl _) (Nat.dvd_refl 8) hown
      (fun b hb => hb) hroom
    rw [hc] at hr'
    cases hr'

/-- **One pass of the outer loop** (label 81): from `Inv` after `k` terms of `other`, the search, then the update or
the insert, back to the head with `Inv` after `k + 1` (the continuation, `Auto.loopUp`'s back edge) or, past the last
term, to the epilogue with `Core` after `|g|`; a failed allocation stops without `Room` for `add_scaled`'s peak. -/
theorem iter {E : En} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret : Word}
    {rest : List Frame} (F : Fx env p i L (E.regs .x2) E.m) (hae : env.alloc = AllocEnv.image)
    (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {needM needC needG needV : Nat}
    (hMc : BytecodeNew.MemcpyGH env p L.memcpy.idx needM)
    (hroomM : env.stackLimit.toNat + 0xc0 + needM ≤ (E.regs .x2).toNat)
    (hC : Hyp.ClmulC env p L.clmul.idx needC)
    (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ (E.regs .x2).toNat)
    (hG : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hroomG : env.stackLimit.toNat + 0xc0 + needG ≤ (E.regs .x2).toNat)
    (hV : Hyp.MemmoveGH env p L.memmove.idx needV)
    (hroomV : env.stackLimit.toNat + 0xc0 + needV ≤ (E.regs .x2).toNat)
    (hMp : Hyp.MemcmpH env p L.memcmp.idx 0) (hh : HdrE E) (hO : OtherT E)
    (hgl : E.gp + 40 * E.g.terms.length < 2 ^ 64)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc E.τ (addScaledP E.f E.g E.cap0) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hexit : ∀ r' M', Core env E E.g.terms.length M' → r' .x2 = E.sp →
      At p i Q ret (E.regs .x2) rest 616 r' M') :
    ∀ k r M, k < E.g.terms.length → Inv env E k r M →
      (∀ r' M', k + 1 < E.g.terms.length → Inv env E (k + 1) r' M' → At p i Q ret (E.regs .x2) rest 162 r' M') →
      At p i Q ret (E.regs .x2) rest 162 r M := by
  intro k r M hk hI hback
  obtain ⟨hCo, -, r2, r5, r8, r23, r27⟩ := hI
  have hCo' := hCo
  obtain ⟨s0, s8, s16, s24, s32, -, hst, hcd, hfw, gh, lv, bs, hA, hhi, hp, hbs, hFm, hcap, hcl⟩ := hCo'
  have hroom := F.room
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hly := env.layout
  have hss := env.stat_le_stack
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hsp : E.sp.toNat = (E.regs .x2).toNat - 192 := toNat_neg rfl (by omega)
  have hsub : ∀ b ∈ bs, b ∈ lv := fun b hb => hp.mem_iff.2 (List.mem_append_left _ hb)
  obtain ⟨g8, g0, gt, ⟨cg, hcg, hcg1, hcg2⟩, pb, gw8, gw16, gw24, gw32, hgb⟩ := term_of hae hO hfw hA hp hk
  have e23 : (r .x23).toNat = E.gp + 40 * k := by rw [r23, BitVec.toNat_ofNat]; omega
  have tg : ∀ o, o < 40 → (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o).toNat = E.gp + 40 * k + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  obtain ⟨hs8, hsw⟩ := self_at hae hh hA hp
  have ts16 : (E.self + 16#64).toNat = E.self.toNat + 16 := toNat_add_ofNat (by omega)
  have ts8 : (E.self + 8#64).toNat = E.self.toNat + 8 := toNat_add_ofNat (by omega)
  have tsp : ∀ o, o < 0xc0 → (E.sp + BitVec.ofNat 64 o).toNat = E.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  obtain ⟨hc32, hlc, hold⟩ := form_cap hae hA hsub hFm hcap hcl
  have hmon := monosAt_of_form hae hA hsub hFm
  have x24 : r .x23 + 40#64 = BitVec.ofNat 64 (E.gp + 40 * (k + 1)) := by
    rw [r23, add_ofNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
  have hlast : BitVec.ofNat 64 (E.gp + 40 * (k + 1)) = BitVec.ofNat 64 (E.gp + 40 * E.g.terms.length) ↔
      k + 1 = E.g.terms.length := by
    rw [ofNat_inj (by omega) hgl]; omega
  refine head F hMp (ms := (E.pre k).map (·.1)) (b := E.g.terms[k].1) (ptr := (M.getMem (E.self + 8#64)).toNat)
    (pb := pb) hmon (hgb.imp_right And.left) r2 hst hcd (by rw [r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]) r27
    (by rw [r5, form_len hFm, List.length_map]) (by rw [r5]; exact inWindow_of (by omega))
    (by rw [r5, ts16]; omega) (by rw [r23]; exact gw8) (by rw [r23]; exact gw16) (by omega) (by omega)
    (by omega) ?_ ?_
  · -- the insert
    intro r' Ms hSM hK e19 e24 e20 e9 e18 hne
    obtain ⟨k2, -, -, k23, -, -⟩ := hK
    rw [r2, List.length_map] at hSM
    have kp : ∀ a : Word, a.toNat < env.stackLimit.toNat ∨ (E.sp.toNat ≤ a.toNat ∧ a.toNat ≠ E.sp.toNat + 0x38) →
        Ms.getMem a = M.getMem a := fun a ha => hSM.keep (by omega) (by omega) ha
    have spk : ∀ o, o < 0x38 → Ms.getMem (E.sp + BitVec.ofNat 64 o) = M.getMem (E.sp + BitVec.ofNat 64 o) :=
      fun o ho => kp _ (.inr (by rw [tsp o (by omega)]; omega))
    have selfk : ∀ a : Word, E.self.toNat ≤ a.toNat → a.toNat < E.self.toNat + 24 → Ms.getMem a = M.getMem a :=
      fun a h1 h2 => kp a (by omega)
    have gk : ∀ o, o < 40 → Ms.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) =
        M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) := fun o ho =>
      kp _ (.inl (by rw [tg o ho]; omega))
    have hAs : AllocAt env.alloc Ms gh lv :=
      allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat) hA (fun a ha => kp a (.inl (by omega)))
        fun a ha => ⟨by omega, by omega⟩
    have hend8 : Ms.getMem (r' .x2 + 8#64) = BitVec.ofNat 64 (E.gp + 40 * E.g.terms.length) := by
      rw [k2, r2, spk 8 (by omega)]; exact s8
    have hidx := Model.partitionPointRust_le ((E.pre k).map (·.1)) (fun m => decide (m < E.g.terms[k].1))
    rw [List.length_map] at hidx
    have he : Model.eMul (E.regs .x12, E.regs .x13) (Model.limbs E.g.terms[k].2) =
        Model.limbs (E.w * E.g.terms[k].2) := by
      rw [← Model.eMul_eq, Model.limbs_ofLimbsW]
    have hnot : ∀ h : ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1 < (E.pre k).length,
        ((E.pre k)[ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1]).1 ≠ E.g.terms[k].1 := fun h => by
      have := hne (by rw [List.length_map]; exact h)
      simpa using this
    refine insert F hae hA8 hF hH hMc hroomM hC hroomC hG hroomG hV hroomV (g := gh) (lv := lv) (τ := gh.list.hi)
      (b := E.g.terms[k].1) (pb := pb) (w0 := E.regs .x12) (w1 := E.regs .x13)
      (c0 := (Model.limbs E.g.terms[k].2).1) (c1 := (Model.limbs E.g.terms[k].2).2) (self := E.self)
      (cap := capTo E.cap0 (E.pre k).length) (ptr := (M.getMem (E.self + 8#64)).toNat) (len := (E.pre k).length)
      (idx := ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1) (cg := cg) (by rw [k2, r2]) hSM.2.2.1
      (by rw [hSM.2.2.2, hcd]) hAs (le_refl _) e18 e19 e9 e20 (by rw [k23, r23, gk 8 (by omega)]; exact gw8) hcg
      (by rw [k23, e23]; exact hcg1) (by rw [k23, e23]; simp only [Hole.stop] at hcg2 ⊢; omega)
      (by rw [k23, e23]; exact g8)
      (hgb.imp_right fun ⟨hu, hc⟩ => ⟨hu.keep fun y y1 y2 => kp y (.inl (by have := hu.2.2.1; omega)), hc⟩)
      (by rw [k2, r2, spk 16 (by omega)]; exact s16) (by rw [k2, r2, spk 24 (by omega)]; exact s24)
      (by
        have h0 := spk 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        rw [k2, r2, h0]; exact s0)
      (by rw [k2, r2, spk 32 (by omega)]; exact s32) (by rw [k2, r2]; exact hSM.1)
      (by rw [k23, r23, gk 24 (by omega)]; exact gw24) (by rw [k23, r23, gk 32 (by omega)]; exact gw32)
      (by rw [selfk _ (le_refl _) (by omega)]; exact hcap)
      (by rw [selfk _ (by omega) (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]) hc32 (BitVec.isLt _) hlc hs8
      ?_ (fun b hb => hsub b (hold b hb)) hidx (inWindow_of (by omega))
      (fun fr st r'' m'' h10 hbn hn hacc => hstop fr st r'' m'' h10 (stopA_room hk hA.1 hhi hbn hn) hacc)
      (fun g1 lv1 hg1 hl1 hh1 fr st r'' m'' h10 hlc' hc hacc => hstop fr st r'' m'' h10
        (stopG_room hae hk hhi rfl hlc' hg1 (fun b hb => hl1 b (hsub b (hold b hb))) hh1 hc) hacc) ?_ ?_
    · rcases hh with ⟨-, h | ⟨c, hc, hco, h1, h2⟩⟩
      · exact .inl (by simpa only [GenF.Layouts.Form.byteSize] using h)
      · refine .inr ⟨c, hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco)), fun hco' => ?_, h1,
          by simpa only [GenF.Layouts.Form.byteSize] using h2⟩
        rcases hbs c (hold c hco') with h | h
        · exact h hc
        · exact hco h
    · intro r'' M'' g' lv' ptr' cap' hI e2 e5 e8 e23' e27 hne'
      rw [k2, r2] at hI
      obtain ⟨hC1, h8'⟩ := ins_core hae hh hroom hk hCo hA hhi hp hbs hFm hcap hcl hSM hI (ppIdx_map _ _) hnot he
        hidx
      have hk1 : k + 1 < E.g.terms.length := by
        by_contra hc
        exact hne' (by rw [e24, x24, hend8, hlast]; omega)
      exact hback r'' M'' hk1 ⟨hC1, hk1, by rw [e2, k2, r2], e5, by rw [e8, h8'], by rw [e23', e24, x24], e27⟩
    · intro r'' M'' g' lv' ptr' cap' hI e2 he'
      rw [k2, r2] at hI
      obtain ⟨hC1, -⟩ := ins_core hae hh hroom hk hCo hA hhi hp hbs hFm hcap hcl hSM hI (ppIdx_map _ _) hnot he
        hidx
      rw [e24, x24, hend8, hlast] at he'
      rw [he'] at hC1
      exact hexit r'' M'' hC1 (by rw [e2, k2, r2])
  · -- the update
    intro r' Ms hSM hK e19 e24 e20 e9 e26 heq
    obtain ⟨k2, k8, -, k23, -, k27⟩ := hK
    obtain ⟨hlt, heqv⟩ := heq
    rw [r2, List.length_map] at hSM
    have hlt' : ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1 < (E.pre k).length := by
      rw [List.length_map] at hlt; exact hlt
    have hmA := hmon.resolve_left fun h => by simp only [h, List.length_nil] at hlt; omega
    obtain ⟨m8, m0, mt, -⟩ := hmA
    rw [List.length_map] at mt
    have kp : ∀ a : Word, a.toNat < env.stackLimit.toNat ∨ (E.sp.toNat ≤ a.toNat ∧ a.toNat ≠ E.sp.toNat + 0x38) →
        Ms.getMem a = M.getMem a := fun a ha => hSM.keep (by omega) (by omega) ha
    have spk : ∀ o, o < 0x38 → Ms.getMem (E.sp + BitVec.ofNat 64 o) = M.getMem (E.sp + BitVec.ofNat 64 o) :=
      fun o ho => kp _ (.inr (by rw [tsp o (by omega)]; omega))
    have gk : ∀ o, o < 40 → Ms.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) =
        M.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + BitVec.ofNat 64 o) := fun o ho =>
      kp _ (.inl (by rw [tg o ho]; omega))
    have heq' : ((E.pre k)[ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1]'hlt').1 = E.g.terms[k].1 := by
      simpa using heqv
    clear heqv hlt
    generalize hI : ppIdx ((E.pre k).map (·.1)) E.g.terms[k].1 = idx at hlt' e26 heq'
    generalize hP : (M.getMem (E.self + 8#64)).toNat = P at e26 m8 m0 mt
    have tP : ∀ o, o < 40 → (BitVec.ofNat 64 (P + 40 * idx) + BitVec.ofNat 64 o).toNat = P + 40 * idx + o :=
      fun o ho => by rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
    have hco := form_coef hFm hlt'
    rw [hP] at hco
    have hend8 : Ms.getMem (r' .x2 + 8#64) = BitVec.ofNat 64 (E.gp + 40 * E.g.terms.length) := by
      rw [k2, r2, spk 8 (by omega)]; exact s8
    have e26n : (r' .x26).toNat = P + 40 * idx := by rw [e26, BitVec.toNat_ofNat]; omega
    have hn : newCoef (Model.limbs (E.pre k)[idx].2).1 (Model.limbs (E.pre k)[idx].2).2 (E.regs .x12) (E.regs .x13)
        (Model.limbs E.g.terms[k].2).1 (Model.limbs E.g.terms[k].2).2 =
        Model.limbs ((E.pre k)[idx].2 + E.w * E.g.terms[k].2) := by
      rw [← newCoef_limbs, Model.limbs_ofLimbsW]
    have hidx : idx = Model.partitionPointRust (E.pre k) (fun t => decide (t.1 < E.g.terms[k].1)) := by
      rw [← hI, ppIdx_map]
    refine update F hC hroomC (w0 := E.regs .x12) (w1 := E.regs .x13) (c0 := (Model.limbs E.g.terms[k].2).1)
      (c1 := (Model.limbs E.g.terms[k].2).2) (o0 := (Model.limbs (E.pre k)[idx].2).1)
      (o1 := (Model.limbs (E.pre k)[idx].2).2) (by rw [k2, r2]) hSM.2.2.1 (by rw [hSM.2.2.2, hcd])
      (by rw [k2, r2, spk 16 (by omega)]; exact s16) (by rw [k2, r2, spk 24 (by omega)]; exact s24)
      (by
        have h0 := spk 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        rw [k2, r2, h0]; exact s0)
      (by rw [k23, r23, gk 24 (by omega)]; exact gw24) (by rw [k23, r23, gk 32 (by omega)]; exact gw32)
      (by rw [e26, kp _ (.inl (by rw [tP 24 (by omega)]; omega))]; exact hco.1)
      (by rw [e26, kp _ (.inl (by rw [tP 32 (by omega)]; omega))]; exact hco.2)
      (by rw [k23, e23]; omega) (by rw [k23, e23]; omega) (by rw [k23, e23]; exact g8)
      (by rw [e26n, It]; omega) (by rw [e26n]; omega) (by rw [e26n]; omega) ?_ ?_
    · intro r'' M'' hU e2 e8 e27 e23' e5 hne'
      rw [k2, r2, e26, ← hP] at hU
      obtain ⟨hC1, h8'⟩ := upd_core hae hh hroom hk hCo hSM hU hlt' hidx heq' hn
      have hk1 : k + 1 < E.g.terms.length := by
        by_contra hc
        exact hne' (by rw [e24, x24, hend8, hlast]; omega)
      exact hback r'' M'' hk1 ⟨hC1, hk1, by rw [e2, k2, r2], by rw [e5, k2, r2, spk 32 (by omega)]; exact s32,
        by rw [e8, k8, r8, h8'], by rw [e23', e24, x24], by rw [e27, k27, r27]⟩
    · intro r'' M'' hU e2 e8 e27 he'
      rw [k2, r2, e26, ← hP] at hU
      obtain ⟨hC1, -⟩ := upd_core hae hh hroom hk hCo hSM hU hlt' hidx heq' hn
      rw [e24, x24, hend8, hlast] at he'
      rw [he'] at hC1
      exact hexit r'' M'' hC1 (by rw [e2, k2, r2])

end Rv64mc.ProofF.Layout.AddScaled
