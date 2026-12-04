/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Tail

  **What the inner iteration's tail (P7) needs**: the Model one coordinate and one coefficient on (`innerAt_succ`,
  `frobAt_succ`, `passes_full`, `prodAt_zero`, `frobAt_zero`), the squared value's stores into `buf` (`elist_set`),
  the frame and `Bf` kept by stores into `buf` or into the slots from `0x28` below `0x118` (`keep_tail`), and `Ks`
  at the next coordinate or coefficient (`ks_coord`, `ks_next`).

  ## Main definitions

  * `TailW`

  ## Main results

  * `innerAt_succ`, `frobAt_succ`, `passes_full`, `prodAt_zero`, `frobAt_zero`
  * `elist_set`, `buf_wr`, `slot_ne`, `keep_tail`, `ks_coord`, `ks_next`, `buf_coef`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Coef
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir Rv64mc.ProofF.Auto
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-! ## The Model one coordinate, one coefficient on -/

/-- **Coefficient `k`'s inner loop one coordinate on.** -/
theorem innerAt_succ (X : Ctx) {k j : Nat} (hl : X.x.length = X.n) (hj : j < X.n) :
    X.innerAt k (j + 1) = ((X.innerAt k j).1 * X.sAt k j, (X.innerAt k j).2 ++ [Model.squareE (X.valAt k j)]) := by
  have h1 : j < (X.passes k).2.length := by rw [passes_len]; exact hj
  have h2 : j < X.x.length := by omega
  unfold Ctx.innerAt Ctx.sAt Ctx.valAt Ctx.chAt
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp only [Option.toList_some]
  rw [innerP_snoc _ _ _ _ _ (by simp only [List.length_take]; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **`frobenius` one coordinate on**: value `j` squared. -/
theorem frobAt_succ (X : Ctx) {k j : Nat} (hl : X.x.length = X.n) (hj : j < X.n) :
    X.frobAt k (j + 1) = (X.frobAt k j).set j (Model.squareE (X.valAt k j)) := by
  have h1 : j < (X.passes k).2.length := by rw [passes_len]; exact hj
  have hlen : (X.innerAt k j).2.length = j := by
    simp only [Ctx.innerAt, inner_len, List.length_take, passes_len]; omega
  unfold Ctx.frobAt
  rw [innerAt_succ X hl hj, List.set_append_right _ _ (by omega), hlen, Nat.sub_self,
    List.drop_eq_getElem_cons h1, List.set_cons_zero, List.append_assoc]
  rfl

/-- **The pass of coefficient `k`** after its last coordinate. -/
theorem passes_full (X : Ctx) {k : Nat} (hk : k < X.nc) (hl : X.x.length = X.n) :
    X.passes (k + 1) = ((X.passes k).1 + X.prodAt k X.n, X.frobAt k X.n) := by
  rw [passes_succ X hk]
  have hp : (X.passes k).2.take X.n = (X.passes k).2 := List.take_of_length_le (by rw [passes_len])
  have hx : X.x.take X.n = X.x := List.take_of_length_le (by omega)
  simp only [Model.ringWeightPass, Ctx.prodAt, Ctx.frobAt, Ctx.innerAt, hp, hx,
    List.drop_of_length_le (by rw [passes_len] : (X.passes k).2.length ≤ X.n), List.append_nil]

/-- The product at a coefficient's start is the coefficient. -/
theorem prodAt_zero (X : Ctx) (k : Nat) : X.prodAt k 0 = X.w.coefficients.getD k 0 := by
  simp only [Ctx.prodAt, Ctx.innerAt, List.take_zero]
  cases (X.passes k).2 <;> rfl

/-- `frobenius` at a coefficient's start. -/
theorem frobAt_zero (X : Ctx) (k : Nat) : X.frobAt k 0 = (X.passes k).2 := by
  simp only [Ctx.frobAt, Ctx.innerAt, List.take_zero, List.drop_zero]
  cases (X.passes k).2 <;> rfl

/-! ## Stores into `buf` -/

/-- **Element `j` replaced** by two stores, its low word then its high word. -/
theorem elist_set {M : MachineState} {ptr a b : Word} {es : List (Word × Word)} {j : Nat} (h : EListAtH M ptr es)
    (hj : j < es.length) (ha : a.toNat = ptr.toNat + 16 * j) (hb : b.toNat = ptr.toNat + 16 * j + 8)
    (e : Word × Word) : EListAtH ((M.setMem a e.1).setMem b e.2) ptr (es.set j e) := by
  obtain ⟨hlt, he⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hlt he ⊢
  refine ⟨by rw [List.length_set]; exact hlt, fun i hi => ?_⟩
  rw [List.length_set] at hi
  have ei : (ptr + BitVec.ofNat 64 (16 * i)).toNat = ptr.toNat + 16 * i := toNat_add_ofNat (by omega)
  have e8 : (ptr + BitVec.ofNat 64 (16 * i) + 8#64).toNat = ptr.toNat + 16 * i + 8 := by
    rw [toNat_add_ofNat (by omega), ei]
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, BitVec.add_zero] at he ⊢
  by_cases hij : i = j
  · subst hij
    simp only [List.getElem_set_self]
    have h0 : ptr + BitVec.ofNat 64 (16 * i) = a := BitVec.eq_of_toNat_eq (by rw [ei, ha])
    have h8 : ptr + BitVec.ofNat 64 (16 * i) + 8#64 = b := BitVec.eq_of_toNat_eq (by rw [e8, hb])
    rw [h8, h0, MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩
  · rw [List.getElem_set_ne (Ne.symm hij)]
    obtain ⟨h0, h1⟩ := he i hi
    have hij' : i < j ∨ j < i := by omega
    rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega)]
    exact ⟨h0, h1⟩

/-- **`buf`'s bytes are in the call's write set**, and their stores keep the ghost allocator. -/
theorem buf_wr {X : Ctx} {M : MachineState} {bB : List Hole} (hB : Bf X M bB) (hn : 0 < X.n) {a : Word}
    (h1 : (M.getMem (X.at_ 0x8)).toNat ≤ a.toNat) (h2 : a.toNat < (M.getMem (X.at_ 0x8)).toNat + 16 * X.n) :
    X.Wr a ∧ ∀ g lv, AllocAt X.env.alloc M g lv → lv.Perm (bB ++ X.live) → KeepA X.env g a := by
  have ht := bf_top hB hn
  simp only [GenF.Layouts.E.byteSize] at ht
  obtain ⟨hbuf, -, -, -, -, g0, lv0, hA0, hp0, hfr, -⟩ := hB
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hle := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hle hbs
  have hbm : b.Mem a.toNat := by unfold Hole.Mem Hole.stop; omega
  obtain ⟨-, -, hok, -⟩ := X.env.alloc_ok
  refine ⟨.inr (.inr (.inr ⟨by omega, by omega, ?_⟩)), fun g lv hA hp => ?_⟩
  · rintro ⟨c, hc, -, hcm⟩
    have e := hA0.1.2.2.1.eq_of_mem (List.mem_append_right _ (hp0.symm.subset (List.mem_append_right _ hc)))
      (List.mem_append_right _ (hp0.symm.subset (by simp))) hcm hbm
    exact hfr b (by simp) (e ▸ hc)
  · exact keepA_live hA.1 (by omega) (hp.symm.subset (by simp)) hbm

/-- A frame slot is above the heap. -/
theorem slot_ne {X : Ctx} {top : Word} (hs : SpOk X top) {o : Nat} (ho : o < 0x180) {a : Word}
    (ha : a.toNat < X.env.alloc.top) : X.at_ o ≠ a := fun e => by
  have h1 := at_toNat hs ho
  have := hs.2.1
  have hly := X.env.layout
  rw [e] at h1
  have := hs.1
  have := X.env.stackLimit.isLt
  omega

/-- **The writes of P7**: into `buf`, or into the frame's slots from `0x28` to `0x118`. -/
def TailW (X : Ctx) (bu : Word) (a : Word) : Prop :=
  (bu.toNat ≤ a.toNat ∧ a.toNat < bu.toNat + 16 * X.n) ∨ TmpW X 0x28 0x118 a

/-- **`Fr` and `Bf` kept by P7's writes.** -/
theorem keep_tail {X : Ctx} {top : Word} (hs : SpOk X top) {r r' : Reg → Word} {M M' : MachineState}
    {bB : List Hole} (hFr : Fr X r M) (hB : Bf X M bB) (hn : 0 < X.n)
    (hW : FrameW (TailW X (M.getMem (X.at_ 0x8))) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' ∧ Bf X M' bB := by
  have hwf := hs.2.2.2
  unfold WinFacts at hwf
  have hly := X.env.layout
  have ht := bf_top hB hn
  simp only [GenF.Layouts.E.byteSize] at ht
  have sl : ∀ o, o < 0x180 → (o < 0x28 ∨ 0x118 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn' =>
    hW _ fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨o', h1, h2, he⟩
      · have := at_toNat hs ho; have := hs.2.1; have := hs.1; omega
      · have := at_inj hs ho (by omega) he; omega
  have slk : ∀ {o : Nat} {v : Word}, o < 0x180 → (o < 0x28 ∨ 0x118 ≤ o) → M.getMem (X.at_ o) = v →
      M'.getMem (X.at_ o) = v := fun ho hn' h => (sl _ ho hn').trans h
  have hwr : ∀ a, TailW X (M.getMem (X.at_ 0x8)) a → X.Wr a := fun a h => by
    rcases h with ⟨h1, h2⟩ | h
    · exact (buf_wr hB hn h1 h2).1
    · have := tmpW_stack hs (by norm_num) h
      exact .inl ⟨this.1, by rw [hs.2.2.1]; exact this.2⟩
  obtain ⟨f2, f1, f8, f9, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, fW, fS, fC⟩ := hFr
  have fS' := X.env.static_frameW fS hW fun a h => by
    rcases h with ⟨h1, h2⟩ | h
    · exact .inl (by omega)
    · exact .inr (by have := tmpW_stack hs (by norm_num) h; omega)
  refine ⟨⟨h2, slk (by norm_num) (by norm_num) f1, slk (by norm_num) (by norm_num) f8,
    slk (by norm_num) (by norm_num) f9, slk (by norm_num) (by norm_num) f18, slk (by norm_num) (by norm_num) f19,
    slk (by norm_num) (by norm_num) f20, slk (by norm_num) (by norm_num) f21, slk (by norm_num) (by norm_num) f22,
    slk (by norm_num) (by norm_num) f23, slk (by norm_num) (by norm_num) f24, slk (by norm_num) (by norm_num) f25,
    slk (by norm_num) (by norm_num) f26, slk (by norm_num) (by norm_num) f27, fW.trans hW hwr, fS',
    by rw [hc, fC]⟩, ?_⟩
  have h8 := sl 0x8 (by norm_num) (by norm_num)
  obtain ⟨hbuf, hb64, b10, b18, b20, g, lv, hA, hperm, hfr, hhi⟩ := id hB
  refine ⟨by rw [h8]; exact hbuf, by rw [h8]; exact hb64, slk (by norm_num) (by norm_num) b10,
    slk (by norm_num) (by norm_num) b18, slk (by norm_num) (by norm_num) b20, g, lv,
    allocAt_frame hA hW fun a h => ?_, hperm, hfr, hhi⟩
  rcases h with ⟨h1, h2⟩ | h
  · exact (buf_wr hB hn h1 h2).2 g lv hA hperm
  · have := tmpW_stack hs (by norm_num) h
    have hst := X.env.stat_le_stack
    exact keepA_out hA.1 ⟨by omega, by omega⟩

/-- **`Ks` at another coordinate** of coefficient `k`, its slots kept and `buf` holding `frobAt k j'`. -/
theorem ks_coord {X : Ctx} {k j j' : Nat} {M M' : MachineState} {bB : List Hole} (hK : Ks X k j M)
    (hsl : ∀ o, o < 0x180 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (hB : Bf X M' bB)
    (hE : EListAtH M' (M.getMem (X.at_ 0x8)) ((X.frobAt k j').map Model.limbs)) (hj : j' < X.n) : Ks X k j' M' := by
  obtain ⟨hl, hn, hk, -, -, -, k28, k30, k38, k60, k48, k40, k50, k58, k68, k70, k78, kc0, kc8, kd0, kd8,
    ke0, ke8, kf0⟩ := hK
  have s : ∀ {o : Nat} {v : Word}, o < 0x180 → M.getMem (X.at_ o) = v → M'.getMem (X.at_ o) = v :=
    fun ho h => (hsl _ ho).trans h
  have h8 := hsl 0x8 (by norm_num)
  refine ⟨hl, hn, hk, hj, ⟨bB, hB⟩, by rw [h8]; exact hE, by rw [h8]; exact s (by norm_num) k28,
    s (by norm_num) k30, s (by norm_num) k38, s (by norm_num) k60, s (by norm_num) k48, s (by norm_num) k40,
    s (by norm_num) k50, s (by norm_num) k58, s (by norm_num) k68, s (by norm_num) k70, s (by norm_num) k78,
    s (by norm_num) kc0, s (by norm_num) kc8, s (by norm_num) kd0, s (by norm_num) kd8, s (by norm_num) ke0,
    s (by norm_num) ke8, s (by norm_num) kf0⟩

/-- **`Ks` at the next coefficient's start**: the slots other than `0x40`, `0x48`, `0x50` kept, those holding the
total after `k + 1` passes and the cursor `co + 16 (k + 1)`, `buf` holding `frobenius` after `k + 1` passes. -/
theorem ks_next {X : Ctx} {k j : Nat} {M M' : MachineState} {bB : List Hole} (hK : Ks X k j M)
    (hsl : ∀ o, o < 0x180 → o ≠ 0x40 → o ≠ 0x48 → o ≠ 0x50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (hB : Bf X M' bB) (hE : EListAtH M' (M.getMem (X.at_ 0x8)) ((X.passes (k + 1)).2.map Model.limbs))
    (hk : k + 1 < X.nc) (m48 : M'.getMem (X.at_ 0x48) = e0 (X.passes (k + 1)).1)
    (m40 : M'.getMem (X.at_ 0x40) = e1 (X.passes (k + 1)).1)
    (m50 : M'.getMem (X.at_ 0x50) = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (k + 1))) :
    Ks X (k + 1) 0 M' := by
  obtain ⟨hl, hn, -, -, -, -, k28, k30, k38, k60, -, -, -, k58, k68, k70, k78, kc0, kc8, kd0, kd8,
    ke0, ke8, kf0⟩ := hK
  have s : ∀ {o : Nat} {v : Word}, o < 0x180 → o ≠ 0x40 → o ≠ 0x48 → o ≠ 0x50 → M.getMem (X.at_ o) = v →
      M'.getMem (X.at_ o) = v := fun ho h1 h2 h3 h => (hsl _ ho h1 h2 h3).trans h
  have h8 := hsl 0x8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hl, hn, hk, hn, ⟨bB, hB⟩, by rw [h8, frobAt_zero]; exact hE, ?_, ?_, ?_, ?_, m48, m40, m50, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8]; exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k28
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k30
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k38
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k60
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k58
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k68
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k70
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) k78
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) kc0
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) kc8
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) kd0
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) kd8
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) ke0
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) ke8
  · exact s (by norm_num) (by norm_num) (by norm_num) (by norm_num) kf0

/-- **`buf` and the coefficients lie apart**: `buf` is the call's block, the coefficients' a caller's. -/
theorem buf_coef {X : Ctx} {need : Nat} {ret top : Word} (hE : Entry X need ret top) {M : MachineState}
    {bB : List Hole} (hB : Bf X M bB) (hn : 0 < X.n) (hnc : 0 < X.nc) :
    (M.getMem (X.at_ 0x8)).toNat + 16 * X.n ≤ X.cp.toNat ∨ X.cp.toNat + 16 * X.nc ≤ (M.getMem (X.at_ 0x8)).toNat := by
  obtain ⟨bc, ⟨cap, ptr, buf, ebs, -, hptr, -, hlc, -, -, hBc, -, -, rfl⟩, hbc⟩ := coef_vec hE
  have hcp : X.cp = ptr := by
    rw [← hptr, Ctx.cp, BitVec.ofNat_add, BitVec.add_assoc]
  simp only [List.length_map] at hlc
  unfold Ctx.nc at *
  rw [hcp]
  rcases hBc with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hcl := (hbc c (by simp)).1
  obtain ⟨hbuf, -, -, -, -, g0, lv0, hA0, hp0, hfr, -⟩ := hB
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hle := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  have hle' := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hle hbs hle' hcs
  by_contra hov
  have hm1 := hp0.symm.subset (List.mem_append_right _ hcl)
  have hm2 := hp0.symm.subset (show b ∈ [b] ++ X.live by simp)
  have e : c = b := by
    rcases le_total b.addr c.addr with h | h
    · exact hA0.1.2.2.1.eq_of_mem (List.mem_append_right _ hm1) (List.mem_append_right _ hm2) (x := c.addr)
        (by unfold Hole.Mem Hole.stop; omega) (by unfold Hole.Mem Hole.stop; omega)
    · exact hA0.1.2.2.1.eq_of_mem (List.mem_append_right _ hm1) (List.mem_append_right _ hm2) (x := b.addr)
        (by unfold Hole.Mem Hole.stop; omega) (by unfold Hole.Mem Hole.stop; omega)
  exact hfr b (by simp) (e ▸ hcl)

end Rv64mc.ProofF.Whir.RingWeight
