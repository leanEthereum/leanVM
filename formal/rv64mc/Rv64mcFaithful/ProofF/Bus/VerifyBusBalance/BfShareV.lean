/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareV

  **One form of the forms replaced, and a heap call's writes** (wave B2, parts B33 and B34). `add_scaled` into
  `forms[owner][side]` rewrites that form's header (inside its row's buffer) and its blocks: the `Vec<Vec<Form>>`
  then holds `List.modify owner (modify side)` of the forms, its blocks those with the form's swapped for the new
  ones, and its terms' capacities the same with the new capacity (`formVecs_modify`). A call under `ContractTH`
  writes its stack, its `Out`, the allocator's static and the heap off the blocks it does not own; when `Out` lies in
  frame words or in blocks in use, that is a step's write set over the other blocks in use (`call_frame`), from which
  the loop cuts' pieces are kept (`Vx.blk_agr`). The allocator's top after the call (`call_hi`) and the live set
  (`call_perm`) follow from its `HeapPost`.

  ## Main definitions

  * `hdrAt`: form `k` of row `o`'s header; `Win`: the 24 bytes from a header

  ## Main results

  * `formVecs_modify`: the forms with one form replaced, and their capacities
  * `call_frame`, `notStep_blk`, `call_hi`, `call_perm`: a heap call's writes, top and live set
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareM
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Layout (InBlocks addN live_disj)

/-! ## Lists of lists -/

theorem flatten_split {α : Type} (l : List (List α)) {i : Nat} (hi : i < l.length) :
    l.flatten = (l.take i).flatten ++ l[i] ++ (l.drop (i + 1)).flatten := by
  have e := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons hi] at e
  conv_lhs => rw [← e]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

theorem flatten_set {α : Type} (l : List (List α)) {i : Nat} (hi : i < l.length) (x : List α) :
    (l.set i x).flatten = (l.take i).flatten ++ x ++ (l.drop (i + 1)).flatten := by
  rw [flatten_split (l.set i x) (by simpa using hi), List.getElem_set_self, List.take_set_of_le (le_refl _),
    List.drop_set_of_lt (by omega)]

theorem mem_flat_lt {α : Type} {l : List (List α)} {i n : Nat} (hin : i < n) (hil : i < l.length) {x : α}
    (hx : x ∈ l[i]) : x ∈ (l.take n).flatten :=
  List.mem_flatten.2 ⟨l[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩, hx⟩

theorem mem_flat_gt {α : Type} {l : List (List α)} {i n : Nat} (hin : n ≤ i) (hil : i < l.length) {x : α}
    (hx : x ∈ l[i]) : x ∈ (l.drop n).flatten :=
  List.mem_flatten.2 ⟨l[i], List.mem_iff_getElem.2 ⟨i - n, by simp; omega, by simp [Nat.add_sub_cancel' hin]⟩, hx⟩

/-! ## One form replaced -/

/-- **Form `k` of row `o`'s header** in the `Vec<Vec<Form>>` at `a`. -/
abbrev hdrAt (M : MachineState) (a : Word) (o k : Nat) : Word :=
  M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * o + 8)) + BitVec.ofNat 64 (24 * k)

/-- The 24 bytes from `h`. -/
def Win (h y : Word) : Prop := h.toNat ≤ y.toNat ∧ y.toNat < h.toNat + 24

theorem buf_word {ptr : Word} {n : Nat} {buf : List Hole} (hb : BufH ptr n buf) (hov : ptr.toNat + n < 2 ^ 64)
    {c : Nat} (hc : c + 8 ≤ n) : ptr.toNat + c < 2 ^ 64 ∧ ∃ b ∈ buf, b.addr = ptr.toNat ∧ ptr.toNat + n ≤ b.stop := by
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · have := le_alignSize n
    exact ⟨by omega, b, List.mem_singleton_self _, hba, by simp only [Hole.stop]; omega⟩

/-- **The forms with form `k` of row `o` replaced**: its header lies in its row's buffer `rb`; a memory that keeps
the outer header and every word of the other blocks off the header's 24 bytes, and holds a form `f'` owning `bufs`
at the header, holds the forms with `f'` there, owning the blocks with the form's `own` swapped for `bufs`, and their
terms' capacities with the new one there. -/
theorem formVecs_modify {M : MachineState} {a : Word} {fss : List (List Form)} {bs : List Hole}
    (h : FormVecsAtH M a fss bs) (hnd : bs.Nodup) (hdj : ∀ b ∈ bs, ∀ b' ∈ bs, b ≠ b' → Disj b b') {o k : Nat}
    (ho : o < fss.length) (hk : k < fss[o].length) :
    ∃ pre own post rb, bs = pre ++ own ++ post ∧ FormAtH M (hdrAt M a o k) fss[o][k] own ∧ rb ∈ pre ∧
      rb.addr ≤ (hdrAt M a o k).toNat ∧ (hdrAt M a o k).toNat + 24 ≤ rb.stop ∧
      ∀ M' : MachineState, HK M M' a →
        (∀ y, InBlocks (pre ++ post) y → ¬ Win (hdrAt M a o k) y → M'.getMem y = M.getMem y) →
        (∀ f' bufs, FormAtH M' (hdrAt M a o k) f' bufs →
          FormVecsAtH M' a (fss.modify o fun row => row.modify k fun _ => f') (pre ++ bufs ++ post)) ∧
        (∀ (caps : List (List Nat)) (c' : Nat), caps.length ≤ fss.length →
          (∀ i (hi : i < caps.length) (hi' : i < fss.length), caps[i].length ≤ fss[i].length) →
          FormCapsAt M a caps → M'.getMem (hdrAt M a o k) = BitVec.ofNat 64 c' →
          FormCapsAt M' a (caps.modify o fun row => row.modify k fun _ => c')) := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Vec.byteSize]
    at hc hp hl hov hbuf hel
  have hoe : o < ebs.length := by omega
  obtain ⟨cap', ptr', buf', fbs, hc', hp', hl', hle', hlt', hov', hbuf', hlen', hel', hrow⟩ := hel o ho hoe
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.Form.byteSize]
    at hc' hp' hl' hov' hbuf' hel'
  have hke : k < fbs.length := by omega
  -- the header
  have hp8 : M.getMem (a + 8#64) = ptr := hp
  have hhd : hdrAt M a o k = ptr' + BitVec.ofNat 64 (24 * k) := by
    simp only [hdrAt, hp8, ← addN]; rw [hp']
  have e24 : ∀ c, c ≤ 24 * cap' → (ptr' + BitVec.ofNat 64 c).toNat = ptr'.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have eo : ∀ c, c ≤ 24 * cap → (ptr + BitVec.ofNat 64 c).toNat = ptr.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have hkc : 24 * k + 24 ≤ 24 * cap' := by omega
  have hdN : (hdrAt M a o k).toNat = ptr'.toNat + 24 * k := by rw [hhd, e24 _ (by omega)]
  obtain ⟨-, rb, hrb, hrba, hrbs⟩ := buf_word hbuf' hov' (c := 24 * k) (by omega)
  have hb1 : buf' = [rb] := by
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, b, rfl, -, -⟩
    · omega
    · simp at hrb; rw [hrb]
  subst hb1
  -- the decomposition
  refine ⟨buf ++ (ebs.take o).flatten ++ [rb] ++ (fbs.take k).flatten, fbs[k],
    (fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten, rb, ?_, ?_, by simp, by rw [hdN]; omega,
    by rw [hdN]; omega, ?_⟩
  · rw [flatten_split ebs hoe, hrow, flatten_split fbs hke]; simp
  · rw [hhd]; exact hel' k hk hke
  intro M' hH hK
  have hbs : buf ++ ebs.flatten = buf ++ (ebs.take o).flatten ++ [rb] ++ (fbs.take k).flatten ++ fbs[k] ++
      ((fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten) := by
    rw [flatten_split ebs hoe, hrow, flatten_split fbs hke]; simp
  rw [hbs] at hnd hdj
  -- the other blocks miss the header's bytes
  have hrbne : ∀ b, b ∈ buf ++ (ebs.take o).flatten ∨ b ∈ (fbs.take k).flatten ∨ b ∈ fbs[k] ∨
      b ∈ (fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten → b ≠ rb := by
    have h' : (buf ++ (ebs.take o).flatten ++ rb :: ((fbs.take k).flatten ++ fbs[k] ++
        ((fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten))).Nodup := by
      simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hnd
    have hx := (List.nodup_cons.1 (List.nodup_middle.1 h')).1
    intro b hb he
    subst he
    exact hx (by simp only [List.mem_append] at hb ⊢; tauto)
  have hout : ∀ b, (b ∈ buf ++ (ebs.take o).flatten ∨ b ∈ (fbs.take k).flatten ∨ b ∈ fbs[k] ∨
      b ∈ (fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten) → ∀ y : Word, b.Mem y.toNat →
      ¬ Win (hdrAt M a o k) y := by
    intro b hb y hy hw
    have hd := hdj b (by simp only [List.mem_append, List.mem_singleton] at hb ⊢; tauto) rb (by simp)
      (hrbne b hb)
    unfold Win at hw
    unfold Hole.Mem at hy
    unfold Disj at hd
    rw [hdN] at hw
    omega
  have hKo : ∀ y, (∃ b, (b ∈ buf ++ (ebs.take o).flatten ∨ b ∈ (fbs.take k).flatten ∨
      b ∈ (fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten) ∧ b.Mem y.toNat) → M'.getMem y = M.getMem y := by
    rintro y ⟨b, hb, hy⟩
    refine hK y ⟨b, ?_, hy⟩ (hout b (by tauto) y hy)
    simp only [List.mem_append, List.mem_singleton] at hb ⊢; tauto
  have hKr : ∀ y : Word, rb.Mem y.toNat → ¬ Win (hdrAt M a o k) y → M'.getMem y = M.getMem y := fun y hy hw =>
    hK y ⟨rb, by simp, hy⟩ hw
  -- words of the outer buffer and of row `i`'s blocks
  have wOut : ∀ i, i < cap → ∀ c, c < 24 → c % 8 = 0 →
      M'.getMem (ptr + BitVec.ofNat 64 (24 * i + c)) = M.getMem (ptr + BitVec.ofNat 64 (24 * i + c)) := by
    intro i hi c hc hc8
    obtain ⟨-, b, hb, hba, hbs'⟩ := buf_word hbuf hov (c := 24 * i + c) (by omega)
    refine hKo _ ⟨b, .inl (List.mem_append_left _ hb), ?_⟩
    unfold Hole.Mem; rw [eo _ (by omega)]; omega
  have kRow : ∀ i (hi : i < ebs.length), i ≠ o → BKs M M' ebs[i] := by
    intro i hi hio b hb y h1 h2
    refine hKo y ⟨b, ?_, h1, h2⟩
    rcases Nat.lt_or_gt_of_ne hio with hlt | hgt
    · exact .inl (List.mem_append_right _ (mem_flat_lt hlt hi hb))
    · exact .inr (.inr (List.mem_append_right _ (mem_flat_gt (by omega) hi hb)))
  have hHo : ∀ i, i < cap → HK M M' (ptr + BitVec.ofNat 64 (24 * i)) := by
    intro i hi c hc
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rw [addN]
    rcases hc with rfl | rfl | rfl <;> exact wOut i hi _ (by decide) (by decide)
  refine ⟨fun f' bufs hf' => ?_, fun caps c' hcl hcl2 hC hnew => ?_⟩
  · -- the forms
    have hrow' : FormsAtH M' (ptr + BitVec.ofNat 64 (24 * o)) (fss[o].modify k fun _ => f')
        ([rb] ++ (fbs.set k bufs).flatten) := by
      refine ⟨cap', ptr', [rb], fbs.set k bufs, ?_, ?_, ?_, by simpa using hle', hlt', hov', hbuf',
        by simpa using hlen', fun j hj hj' => ?_, rfl⟩
      · simp only [GenF.Layouts.Vec.cap]; rw [hHo o (by omega) 0 (by simp)]; exact hc'
      · simp only [GenF.Layouts.Vec.ptr]; rw [hHo o (by omega) 8 (by simp)]; exact hp'
      · simp only [GenF.Layouts.Vec.len, List.length_modify]; rw [hHo o (by omega) 16 (by simp)]; exact hl'
      · simp only [List.length_modify, List.length_set] at hj hj'
        simp only [List.getElem_modify, List.getElem_set, GenF.Layouts.Form.byteSize]
        by_cases hjk : k = j
        · subst hjk; simp only [↓reduceIte]; rw [← hhd]; exact hf'
        · simp only [hjk, ↓reduceIte]
          refine form_keep (hel' j hj (by omega)) (fun c hc => ?_) (fun b hb y h1 h2 => hKo y ⟨b, ?_, h1, h2⟩)
          · simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons,
              List.not_mem_nil, or_false] at hc
            have hjc : 24 * j + 24 ≤ 24 * cap' := by omega
            rw [addN]
            rcases hc with rfl | rfl | rfl <;> refine hKr _ ?_ ?_ <;> simp only [Hole.Mem, Win, hdN] <;>
              rw [e24 _ (by omega)] <;> omega
          · rcases Nat.lt_or_gt_of_ne (Ne.symm hjk) with hlt | hgt
            · exact .inr (.inl (mem_flat_lt hlt (by omega) hb))
            · exact .inr (.inr (List.mem_append_left _ (mem_flat_gt (by omega) (by omega) hb)))
    have heq : buf ++ (ebs.take o).flatten ++ [rb] ++ (fbs.take k).flatten ++ bufs ++
        ((fbs.drop (k + 1)).flatten ++ (ebs.drop (o + 1)).flatten) =
        buf ++ (ebs.set o ([rb] ++ (fbs.set k bufs).flatten)).flatten := by
      rw [flatten_set ebs hoe, flatten_set fbs hke]; simp
    rw [heq]
    refine ⟨cap, ptr, buf, ebs.set o ([rb] ++ (fbs.set k bufs).flatten), ?_, ?_, ?_, by simpa using hle, hlt,
      hov, hbuf, by simpa using hlen, fun i hi hi' => ?_, rfl⟩
    · rw [hH _ (by simp)]; exact hc
    · rw [hH _ (by simp)]; exact hp
    · rw [hH _ (by simp), List.length_modify]; exact hl
    · simp only [List.length_modify, List.length_set] at hi hi'
      simp only [List.getElem_modify, List.getElem_set, GenF.Layouts.Vec.byteSize]
      by_cases hio : o = i
      · subst hio; simp only [↓reduceIte]; exact hrow'
      · simp only [hio, ↓reduceIte]
        exact forms_keep (hel i hi hi') (hHo i (by omega)) (kRow i hi' (Ne.symm hio))
  · -- the capacities
    intro i hi j hj
    simp only [List.length_modify] at hi
    have hi' : i < fss.length := by omega
    have hie : i < ebs.length := by omega
    have hj0 : j < caps[i].length := by
      rw [List.getElem_modify] at hj
      split at hj
      · simpa using hj
      · exact hj
    have hjf : j < fss[i].length := by have := hcl2 i (by omega) hi'; omega
    have r8 : M'.getMem (M'.getMem (a + 8#64) + BitVec.ofNat 64 (24 * i) + 8#64) =
        M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * i) + 8#64) := by
      have h8 := hH 8 (by simp)
      have hp8' : M.getMem (a + BitVec.ofNat 64 8) = ptr := hp8
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl]
      rw [h8, hp8', addN]; exact wOut i (by omega) 8 (by decide) (by decide)
    have hCi := hC i (by omega) j hj0
    simp only at hCi ⊢
    rw [r8]
    simp only [List.getElem_modify]
    obtain ⟨capi, ptri, bufi, fbsi, -, hpi, -, hlei, -, hovi, hbufi, -, -, hrowi⟩ := hel i hi' hie
    simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Form.byteSize] at hpi hovi hbufi
    have hpi' : M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * i) + 8#64) = ptri := by rw [hp8]; exact hpi
    rw [hpi'] at hCi ⊢
    have hjc : 24 * j + 24 ≤ 24 * capi := by omega
    by_cases hio : o = i
    · subst hio
      have hpe : ptri = ptr' := hpi.symm.trans hp'
      subst hpe
      by_cases hjk : k = j
      · subst hjk
        simp only [↓reduceIte, List.getElem_modify]
        rw [← hhd]; exact hnew
      · simp only [↓reduceIte, List.getElem_modify, hjk]
        rw [hKr _ ?_ ?_]
        · exact hCi
        · simp only [Hole.Mem]; rw [e24 _ (by omega)]; omega
        · simp only [Win, hdN]; rw [e24 _ (by omega)]; omega
    · simp only [hio, ↓reduceIte]
      obtain ⟨-, b, hb, hba, hbs'⟩ := buf_word hbufi hovi (c := 24 * j) (by omega)
      rw [kRow i hie (Ne.symm hio) b (by rw [hrowi]; exact List.mem_append_left _ hb) _
        (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
      exact hCi

/-! ## A heap call's writes -/

/-- **A heap call's writes as a step's**: its stack from `sp`, its `Out` (frame words of `W`, or words of blocks
`ex` in use), the allocator's static and the heap off the blocks it does not own are a step's writes over the blocks
in use neither owned nor in `ex`, or `W`. -/
theorem call_frame {env : EnvH} {live own ex : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m m' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {sp : Word}
    (r2 : regs .x2 = sp) {W : Word → Prop} (hex : ∀ b ∈ ex, b ∈ live)
    (hout : ∀ a, Out regs m a → W a ∨ ∃ b ∈ ex, b.Mem a.toNat)
    (hf : ∀ a, ¬ HeapW env live own Out regs m a → m'.getMem a = m.getMem a) :
    FrameW (fun x => StepW env (live.filter fun b => decide (b ∉ own ∧ b ∉ ex)) sp x ∨ W x) m m' := by
  intro a ha
  refine hf a fun hw => ha ?_
  rcases hw with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl (.inl (r2 ▸ h))
  · rcases hout a h with h | ⟨b, hb, hm⟩
    · exact .inr h
    · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex b hb)
      unfold Hole.Mem at hm
      simp only [Hole.stop] at hm
      refine .inl (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)))
      rintro ⟨b', hb', -, hm'⟩
      obtain ⟨hl', -, hx'⟩ := by simpa using List.mem_filter.1 hb'
      have hne : b ≠ b' := fun he => hx' (he ▸ hb)
      have hd := live_disj hA (hex b hb) hl' hne
      unfold Hole.Mem at hm'; unfold Disj at hd; simp only [Hole.stop] at hm' hd; omega
  · exact .inl (.inr (.inr (.inl h)))
  · refine .inl (.inr (.inr (.inr ⟨h1, h2, ?_⟩)))
    rintro ⟨b', hb', -, hm'⟩
    obtain ⟨hl', ho', -⟩ := by simpa using List.mem_filter.1 hb'
    exact h3 ⟨b', hl', ho', hm'⟩

/-- **A word of a block in use is no step's write** over the blocks holding it. -/
theorem notStep_blk {env : EnvH} {lv lvA : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA) {b : Hole} (hb : b ∈ lv) {y : Word}
    (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.stop) (sp : Word) : ¬ StepW env lv sp y := by
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hsub b hb)
  simp only [Hole.stop] at h2
  rintro (⟨h3, -⟩ | h3 | ⟨h3, h4⟩ | ⟨-, -, hp⟩)
  · omega
  · exact h3
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The allocator's top after a heap call**, from its `PostRel`. -/
theorem call_hi {env : EnvH} {live own live' : List Hole} {τ D : Nat} {g g' : Rv64mc.Heap.Llff.LHeap}
    {m m' : MachineState}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hA' : AllocAt env.alloc m' g' live')
    (hr : PostRel live own τ D live') : g'.list.hi ≤ τ + D := by
  have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
  have e1 := hA.1.1
  have e2 := hA'.1.1
  have e3 := hA'.1.2.1
  by_cases ht : τ + D ≤ env.alloc.top
  · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
    by_cases hbl : b ∈ live
    · have := hA.1.2.2.1.stop_le_hi hbl; omega
    · exact hr.2 b hb hbl
  · have := hA'.1.2.2.1.hi_le_top; omega

/-- **The live set after a heap call** that owned `own` among the blocks `P ++ own ++ S` and returned `bufs`. -/
theorem call_perm {live live' own bufs P S : List Hole} (hp : live.Perm (P ++ own ++ S)) (hnd : live.Nodup)
    (h' : live'.Perm (bufs ++ live.diff own)) : live'.Perm (P ++ bufs ++ S) := by
  have hn : (P ++ own ++ S).Nodup := hp.nodup_iff.1 hnd
  have d1 := List.disjoint_of_nodup_append hn.of_append_left
  have d2 := List.disjoint_of_nodup_append hn
  have e : (P ++ own ++ S).diff own = P ++ S := by
    rw [List.Nodup.sdiff_eq_filter hn, List.filter_append, List.filter_append, List.filter_eq_self.2,
      List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.append_nil]
    all_goals intro x hx
    all_goals first
      | simpa using hx
      | simpa using fun h => d1 hx h
      | simpa using fun h => d2 (List.mem_append_right _ h) hx
  refine (h'.trans ((hp.diff_right own).append_left bufs)).trans ?_
  rw [e, ← List.append_assoc]
  exact List.perm_append_comm.append_right S

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
