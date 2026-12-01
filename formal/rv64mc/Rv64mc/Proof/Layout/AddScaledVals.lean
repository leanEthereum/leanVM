/-
  Rv64mc.Proof.Layout.AddScaledVals

  The values `Form::add_scaled` keeps in memory (`AddScaledF`), apart from its runs. `self` holds the terms `acc`
  (`SelfV`): `Spec.Layout.FormIn` in `[lo, NEXT)` with, for each term (`Sep`), its monomial's indices below `2^64`
  and its monomial's words apart from `self`'s header and from the terms' buffer, which `add_scaled` writes. A term
  moves with its five words and its monomial's words (`termIn_copy`); `self`'s value is kept by whatever keeps the
  words below `NEXT` and its header (`selfV_keep`), moved to a new buffer (`selfV_reloc`), and its coefficient
  added (`selfV_coef`) or a term inserted in a gap (`gapV_move`, `selfV_store`) as `Model.addTermRust` does
  (`addTerm_eq_set`, `addTerm_eq_insert`).

  ## Main definitions

  * `Sep`, `SelfV`, `GapV`, `CloneV`

  ## Main results

  * `termIn_copy`, `formIn_mono`, `selfV_keep`, `selfV_coef`, `selfV_reloc`, `gapV_of_selfV`, `gapV_move`,
    `selfV_store`, `cloneV_of`, `cloneV_move`
  * `memcmpVal_ne`, `bytes_iff`, `cmp_iff`: `memcmp`'s sign-extended result is zero exactly on equal monomials
  * `partitionPoint_map`: the search over the monomials is the Model's over the terms
-/

import Rv64mc.Proof.Layout.FormInKeep
import Rv64mc.Proof.Layout.AddScaledSearchF
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.GrownWords

namespace Rv64mc.Proof.Layout.AddScaledVals

open RiscvZkvm.Rv64 Lprog Rv64mc.Spec.Layout Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-! ## Terms moved -/

theorem add_add {T : Word} {a b : Nat} :
    T + BitVec.ofNat 64 a + BitVec.ofNat 64 b = T + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **A term moved** from `T` in `M` to `T'` in `M'`: its five words and its monomial's words copied. -/
theorem termIn_copy {lo hi T T' : Word} {M M' : MachineState} {x : List Nat × E} (h : TermIn lo hi M T x)
    (hw : ∀ o, o < 40 → o % 8 = 0 → M'.getMem (T' + BitVec.ofNat 64 o) = M.getMem (T + BitVec.ofNat 64 o))
    (hm : ∀ k, k < x.1.length → M'.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k)) =
      M.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k))) :
    TermIn lo hi M' T' x := by
  obtain ⟨q, cap, hv, hb, he⟩ := h
  have hq : M.getMem (T + 8#64) = q := hv.ptr_eq
  refine ⟨q, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ⟨hv.elems.1, fun k hk => ?_⟩⟩, hb, ?_⟩
  · unfold vecPtr; rw [hw 8 (by omega) (by omega)]; exact hv.ptr_eq
  · unfold vecCap; rw [hw 0 (by omega) (by omega)]; exact hv.cap_eq
  · unfold vecLen; rw [hw 16 (by omega) (by omega)]; exact hv.len_eq
  · simp only [List.length_map] at hk
    rw [← hv.elems.2 k (by simpa using hk), ← hq]
    exact hm k hk
  · unfold EAt at he ⊢
    simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1] at he ⊢
    rw [add_add, add_add, hw _ (by omega) (by omega), hw _ (by omega) (by omega),
      ← add_add, ← add_add]
    exact he

/-- **A term kept** where its five words and its monomial's words are. -/
theorem termIn_keep' {lo hi T : Word} {M M' : MachineState} {x : List Nat × E} (h : TermIn lo hi M T x)
    (hw : ∀ o, o < 40 → o % 8 = 0 → M'.getMem (T + BitVec.ofNat 64 o) = M.getMem (T + BitVec.ofNat 64 o))
    (hm : ∀ k, k < x.1.length → M'.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k)) =
      M.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k))) :
    TermIn lo hi M' T x :=
  termIn_copy h hw hm

/-- A term's monomial's buffer, its length's words from its pointer, within its region and below `2^64`. -/
theorem termIn_mono {lo hi T : Word} {M : MachineState} {x : List Nat × E} (h : TermIn lo hi M T x) :
    (M.getMem (T + 8#64)).toNat + 8 * x.1.length < 2 ^ 64 ∧
      (x.1.length = 0 ∨ (lo.toNat ≤ (M.getMem (T + 8#64)).toNat ∧
        (M.getMem (T + 8#64)).toNat + 8 * x.1.length ≤ hi.toNat)) := by
  obtain ⟨q, cap, hv, hb, -⟩ := h
  have hq : M.getMem (T + 8#64) = q := hv.ptr_eq
  rw [hq]
  have h1 := hv.elems.1
  simp only [List.length_map] at h1
  refine ⟨h1, ?_⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · have := hv.len_le; left; omega
  · rcases Nat.eq_zero_or_pos x.1.length with h0 | h0
    · exact .inl h0
    · right; have := hv.len_le; have := Nat.mul_le_mul_left 8 this; exact ⟨hb1, by omega⟩

theorem termIn_mono_hi {lo hi hi' T : Word} {M : MachineState} {x : List Nat × E} (h : TermIn lo hi M T x)
    (hh : hi.toNat ≤ hi'.toNat) : TermIn lo hi' M T x := by
  obtain ⟨q, cap, hv, hb, he⟩ := h
  refine ⟨q, cap, hv, ?_, he⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact .inl hb
  · exact .inr ⟨hb1, by omega⟩

/-- **A `Form` in a larger region.** -/
theorem formIn_mono {lo hi hi' a : Word} {M : MachineState} {f : Form} (h : FormIn lo hi M a f)
    (hh : hi.toNat ≤ hi'.toNat) : FormIn lo hi' M a f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1,
    fun k hk => termIn_mono_hi (hv.elems.2 k hk) hh⟩, ?_⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact .inl hb
  · exact .inr ⟨hb1, by omega⟩

/-! ## `self`'s value -/

/-- **Term `x` at `T`, apart from what `add_scaled` writes**: its indices below `2^64`, its monomial's words apart
    from `self`'s header `a` and from the terms' buffer `[P, P + 40 cap)`. -/
def Sep (M : MachineState) (a P : Word) (cap : Nat) (T : Word) (x : List Nat × E) : Prop :=
  (∀ i ∈ x.1, i < 2 ^ 64) ∧ (x.1.length = 0 ∨
    (((M.getMem (T + 8#64)).toNat + 8 * x.1.length ≤ a.toNat ∨ a.toNat + 24 ≤ (M.getMem (T + 8#64)).toNat) ∧
      (cap = 0 ∨ (M.getMem (T + 8#64)).toNat + 8 * x.1.length ≤ P.toNat ∨
        P.toNat + 40 * cap ≤ (M.getMem (T + 8#64)).toNat)))

/-- **`self` at `a` holds the terms `acc`**: a `Form` in `[lo, NEXT)`, each term `Sep`. -/
def SelfV (env : Env) (lo a : Word) (M : MachineState) (acc : List (List Nat × E)) : Prop :=
  FormIn lo (env.next M) M a ⟨acc⟩ ∧ ∀ t (h : t < acc.length),
    Sep M a (vecPtr M a) (vecCap M a).toNat (vecPtr M a + BitVec.ofNat 64 (40 * t)) acc[t]

/-- `self`'s parts: its header, its terms, each term's region. -/
theorem selfV_parts {env : Env} {lo a : Word} {M : MachineState} {acc : List (List Nat × E)}
    (h : SelfV env lo a M acc) :
    (vecLen M a).toNat = acc.length ∧ acc.length ≤ (vecCap M a).toNat ∧
      (vecPtr M a).toNat + 40 * acc.length < 2 ^ 64 ∧
      ((vecCap M a).toNat = 0 ∨ (lo.toNat ≤ (vecPtr M a).toNat ∧
        (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ (env.next M).toNat)) ∧
      ∀ t (h : t < acc.length), TermIn lo (env.next M) M (vecPtr M a + BitVec.ofNat 64 (40 * t)) acc[t] := by
  obtain ⟨⟨q, cap, hv, hb⟩, -⟩ := h
  have hl := hv.len_eq
  have hc := hv.cap_eq
  have hp := hv.ptr_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have he := hv.elems
  rw [hp]
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, hle, he.1, ?_, he.2⟩
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact .inl hb
  · exact .inr ⟨hb1, by simpa using hb2⟩

/-- **`self` kept** by a memory agreeing below `NEXT` and on its header, `NEXT` no lower. -/
theorem selfV_keep {env : Env} {lo a : Word} {M M' : MachineState} {acc : List (List Nat × E)}
    (h : SelfV env lo a M acc) (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (ha : ∀ j, j < 3 → M'.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : SelfV env lo a M' acc := by
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨hF, hS⟩ := h
  have hp : vecPtr M' a = vecPtr M a := by
    have := ha 1 (by omega); simpa [vecPtr] using this
  have hc : vecCap M' a = vecCap M a := by
    have := ha 0 (by omega); simpa [vecCap] using this
  refine ⟨formIn_mono (FormInKeep.formIn_keep hF ha fun b _ h2 => hk b h2) hn, fun t ht => ?_⟩
  rw [hp, hc]
  have hT8 : (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64).toNat = (vecPtr M a).toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hk8 : M'.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) =
      M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) :=
    hk _ (by rcases hreg with h0 | ⟨-, h2⟩ <;> omega)
  obtain ⟨s1, s2⟩ := hS t ht
  exact ⟨s1, by rw [hk8]; exact s2⟩

/-- **A term with a new coefficient**: its monomial's header words copied from `T` to `T'`, its monomial's words
    kept, the coefficient `c'`'s limbs at `T' + 24`. -/
theorem termIn_set {lo hi T T' : Word} {M M' : MachineState} {ms : List Nat} {c c' : E} (h : TermIn lo hi M T (ms, c))
    (hw : ∀ o, o < 24 → o % 8 = 0 → M'.getMem (T' + BitVec.ofNat 64 o) = M.getMem (T + BitVec.ofNat 64 o))
    (hm : ∀ k, k < ms.length → M'.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k)) =
      M.getMem (M.getMem (T + 8#64) + BitVec.ofNat 64 (8 * k)))
    (h24 : M'.getMem (T' + 24#64) = (Model.limbs c').1) (h32 : M'.getMem (T' + 32#64) = (Model.limbs c').2) :
    TermIn lo hi M' T' (ms, c') := by
  obtain ⟨q, cap, hv, hb, -⟩ := h
  have hq : M.getMem (T + 8#64) = q := hv.ptr_eq
  refine ⟨q, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ⟨hv.elems.1, fun k hk => ?_⟩⟩, hb, ?_⟩
  · unfold vecPtr; rw [hw 8 (by omega) (by omega)]; exact hv.ptr_eq
  · unfold vecCap; rw [hw 0 (by omega) (by omega)]; exact hv.cap_eq
  · unfold vecLen; rw [hw 16 (by omega) (by omega)]; exact hv.len_eq
  · simp only [List.length_map] at hk
    rw [← hv.elems.2 k (by simpa using hk), ← hq]
    exact hm k hk
  · unfold EAt
    simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1]
    rw [add_add, add_add]
    exact ⟨h24, h32⟩

/-- Two term slots of the buffer `P`, `t` and `j`, apart unless equal. -/
theorem slot_ne {P : Word} {t j o o' : Nat} (hP : P.toNat + 40 * (max t j + 1) < 2 ^ 64) (hne : t ≠ j)
    (ho : o < 40) (ho' : o' < 40) :
    P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o ≠ P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o' := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)] at this
  rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega

/-- **The coefficient added**: term `j`'s coefficient words set to `c + d`'s limbs. -/
theorem selfV_coef {env : Env} {lo a : Word} {M : MachineState} {acc : List (List Nat × E)} {j : Nat}
    {ms : List Nat} {c d : E} (h : SelfV env lo a M acc) (hj : j < acc.length) (hx : acc[j] = (ms, c))
    (hha : a.toNat + 24 ≤ (vecPtr M a).toNat ∨ (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ a.toNat)
    (ha : a.toNat + 24 < 2 ^ 64)
    (hn : env.next ((M.setMem (vecPtr M a + BitVec.ofNat 64 (40 * j) + 24#64) (Model.limbs (c + d)).1).setMem
      (vecPtr M a + BitVec.ofNat 64 (40 * j) + 32#64) (Model.limbs (c + d)).2) = env.next M) :
    SelfV env lo a ((M.setMem (vecPtr M a + BitVec.ofNat 64 (40 * j) + 24#64) (Model.limbs (c + d)).1).setMem
      (vecPtr M a + BitVec.ofNat 64 (40 * j) + 32#64) (Model.limbs (c + d)).2) (acc.set j (ms, c + d)) := by
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨⟨q, cap, hv, hb⟩, hS⟩ := h
  set P := vecPtr M a with hP
  set T := P + BitVec.ofNat 64 (40 * j) with hT
  set M2 := (M.setMem (T + 24#64) (Model.limbs (c + d)).1).setMem (T + 32#64) (Model.limbs (c + d)).2 with hM2
  have hreg' := hreg.resolve_left (by omega)
  have eT : T.toNat = P.toNat + 40 * j := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = P.toNat + 40 * j + 24 := by rw [toNat_add_ofNat (by omega), eT]
  have e32 : (T + 32#64).toNat = P.toNat + 40 * j + 32 := by rw [toNat_add_ofNat (by omega), eT]
  -- every word outside `[T + 24, T + 40)` kept
  have hk : ∀ b : Word, (b.toNat < P.toNat + 40 * j + 24 ∨ P.toNat + 40 * j + 40 ≤ b.toNat ∨
      (b.toNat ≠ P.toNat + 40 * j + 24 ∧ b.toNat ≠ P.toNat + 40 * j + 32)) → M2.getMem b = M.getMem b := by
    intro b hb'
    rw [hM2, MachineState.getMem_setMem_ne (fun e => by rw [e, e32] at hb'; omega),
      MachineState.getMem_setMem_ne (fun e => by rw [e, e24] at hb'; omega)]
  have hha' : a.toNat + 24 ≤ P.toNat ∨ P.toNat + 40 * (vecCap M a).toNat ≤ a.toNat := hha
  have hcap' : (vecCap M a).toNat = cap := by
    rw [hv.cap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.cap_lt; omega)]
  have hhdr : ∀ i, i < 3 → M2.getMem (a + BitVec.ofNat 64 (8 * i)) = M.getMem (a + BitVec.ofNat 64 (8 * i)) :=
    fun i hi => hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hp2 : vecPtr M2 a = P := hhdr 1 (by omega)
  have hc2 : vecCap M2 a = vecCap M a := hhdr 0 (by omega)
  have hl2 : vecLen M2 a = vecLen M a := hhdr 2 (by omega)
  have hslot : ∀ t, t < acc.length → (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t :=
    fun t ht => toNat_add_ofNat (by omega)
  -- the monomials' words kept
  have hmk : ∀ t (ht : t < acc.length), ∀ k, k < acc[t].1.length →
      M2.getMem (M.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) =
        M.getMem (M.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) := by
    intro t ht k hk'
    have hm := termIn_mono (hterms t ht)
    obtain ⟨-, hsep⟩ := hS t ht
    have hsep := hsep.resolve_left (by omega)
    rw [hcap'] at hsep
    refine hk _ ?_
    rw [toNat_add_ofNat (by omega)]
    rcases hsep.2 with h | h | h
    · omega
    · left; omega
    · right; left
      have := Nat.mul_le_mul_left 40 (show j + 1 ≤ cap by omega)
      omega
  have hlen' : (acc.set j (ms, c + d)).length = acc.length := List.length_set ..
  rw [SelfV, hn]
  refine ⟨⟨q, cap, ⟨?_, ?_, ?_, by simp only [hlen']; exact hv.len_le, hv.cap_lt, ?_⟩, hb⟩, ?_⟩
  · rw [hp2]; exact hv.ptr_eq
  · rw [hc2]; exact hv.cap_eq
  · rw [hl2]; simp only [hlen']; exact hv.len_eq
  · refine ⟨by simp only [hlen']; exact hv.elems.1, fun t ht0 => ?_⟩
    have ht : t < acc.length := by simpa using ht0
    have hq : q = P := hv.ptr_eq.symm
    rw [hq]
    simp only [Layouts.VecUsizeE.byteSize]
    have hwk : ∀ o, o < 40 → o % 8 = 0 → (t ≠ j ∨ o < 24) → M2.getMem (P + BitVec.ofNat 64 (40 * t) +
        BitVec.ofNat 64 o) = M.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun o ho ho8 htj => by
      refine hk _ ?_
      rw [toNat_add_ofNat (by rw [hslot t ht]; omega), hslot t ht]
      rcases htj with htj | htj
      · rcases Nat.lt_or_gt_of_ne htj with h | h
        · left; omega
        · right; left; omega
      · rcases Nat.lt_or_ge t j with h | h
        · left; omega
        · rcases Nat.lt_or_ge j t with h' | h'
          · right; left; omega
          · left; omega
    by_cases htj : t = j
    · subst htj
      rw [List.getElem_set_self]
      have ht0 := hterms t ht
      rw [hx] at ht0
      refine termIn_set ht0 (fun o ho ho8 => hwk o (by omega) ho8 (.inr ho)) (fun k hk' => ?_) ?_ ?_
      · have := hmk t ht k (by rw [hx]; exact hk'); exact this
      · rw [hM2]; exact (MachineState.getMem_setMem_ne (fun e => by
          have := congrArg BitVec.toNat e
          rw [e32, toNat_add_ofNat (by rw [hslot t ht]; omega), hslot t ht] at this; omega)).trans
          MachineState.getMem_setMem_eq
      · rw [hM2]; exact MachineState.getMem_setMem_eq
    · rw [List.getElem_set_ne (Ne.symm htj)]
      exact termIn_copy (hterms t ht) (fun o ho ho8 => hwk o ho ho8 (.inl htj)) (hmk t ht)
  · intro t ht0
    have ht : t < acc.length := by simpa using ht0
    rw [hp2, hc2]
    have h8 : M2.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) = M.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) := by
      refine hk _ ?_
      rw [toNat_add_ofNat (by rw [hslot t ht]; omega), hslot t ht]
      rcases Nat.lt_or_ge t j with h | h
      · left; omega
      · rcases Nat.lt_or_ge j t with h' | h'
        · right; left; omega
        · right; right; omega
    unfold Sep
    rw [h8]
    by_cases htj : t = j
    · subst htj
      rw [List.getElem_set_self]
      have := hS t ht
      rw [hx] at this
      exact this
    · rw [List.getElem_set_ne (Ne.symm htj)]
      exact hS t ht

/-- **`self` with its terms' words copied** to a buffer `P'` of `cap'` at or above `NEXT`, its header saying so, its
    monomials' words kept. -/
theorem selfV_reloc {env : Env} {lo a P' : Word} {M M' : MachineState} {acc : List (List Nat × E)} {cap' : Nat}
    (h : SelfV env lo a M acc) (hp : vecPtr M' a = P') (hc : vecCap M' a = BitVec.ofNat 64 cap')
    (hl : vecLen M' a = vecLen M a) (hcap : acc.length ≤ cap') (hcap63 : cap' < 2 ^ 63)
    (hfr : (env.next M).toNat ≤ P'.toNat) (hfr' : P'.toNat + 40 * cap' ≤ (env.next M').toNat)
    (hw : ∀ t, t < acc.length → ∀ o, o < 40 → o % 8 = 0 →
      M'.getMem (P' + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
        M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o))
    (hm : ∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < a.toNat ∨ a.toNat + 24 ≤ b.toNat) →
      M'.getMem b = M.getMem b)
    (hlo : lo.toNat ≤ (env.next M).toNat) : SelfV env lo a M' acc := by
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨⟨q, cap, hv, -⟩, hS⟩ := h
  have hmono : ∀ t (ht : t < acc.length), ∀ k, k < acc[t].1.length →
      M'.getMem (M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) =
        M.getMem (M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) := by
    intro t ht k hk
    have hmn := termIn_mono (hterms t ht)
    obtain ⟨-, hsep⟩ := hS t ht
    have hsep := hsep.resolve_left (by omega)
    have hr := hmn.2.resolve_left (by omega)
    refine hm _ ?_ ?_ <;> rw [toNat_add_ofNat (by omega)]
    · omega
    · rcases hsep.1 with h | h <;> omega
  have e8 : ∀ t, t < acc.length → M'.getMem (P' + BitVec.ofNat 64 (40 * t) + 8#64) =
      M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) := fun t ht => hw t ht 8 (by omega) (by omega)
  have hP'b : P'.toNat + 40 * acc.length < 2 ^ 64 := by have := (env.next M').isLt; omega
  refine ⟨⟨P', cap', ⟨hp, hc, by rw [hl]; exact hv.len_eq, hcap, hcap63, ⟨hP'b, fun t ht => ?_⟩⟩, ?_⟩,
    fun t ht => ?_⟩
  · simp only [Layouts.VecUsizeE.byteSize] at ht ⊢
    exact termIn_mono_hi (termIn_copy (hterms t ht) (hw t ht) (hmono t ht)) (by omega)
  · rcases Nat.eq_zero_or_pos cap' with h0 | h0
    · exact .inl h0
    · exact .inr ⟨by omega, by simpa using hfr'⟩
  · rw [hp, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s1, s2⟩ := hS t ht
    refine ⟨s1, ?_⟩
    rw [e8 t ht]
    rcases Nat.eq_zero_or_pos acc[t].1.length with h0 | h0
    · exact .inl h0
    · right
      have hr := (termIn_mono (hterms t ht)).2.resolve_left (by omega)
      exact ⟨(s2.resolve_left (by omega)).1, .inr (.inl (by omega))⟩

/-! ## The insertion -/

/-- **The terms with a gap at `j`**, before the new term's stores: `self`'s header still says `acc.length`, with
    room; the terms before `j` in place, those from `j` one slot up. -/
def GapV (env : Env) (lo a : Word) (M : MachineState) (acc : List (List Nat × E)) (j : Nat) : Prop :=
  (vecLen M a).toNat = acc.length ∧ acc.length < (vecCap M a).toNat ∧ (vecCap M a).toNat < 2 ^ 63 ∧ j ≤ acc.length ∧
    lo.toNat ≤ (vecPtr M a).toNat ∧ (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ (env.next M).toNat ∧
    (∀ t (h : t < j) (h' : t < acc.length), TermIn lo (env.next M) M (vecPtr M a + BitVec.ofNat 64 (40 * t)) acc[t] ∧
      Sep M a (vecPtr M a) (vecCap M a).toNat (vecPtr M a + BitVec.ofNat 64 (40 * t)) acc[t]) ∧
    ∀ t (h : j ≤ t) (h' : t < acc.length),
      TermIn lo (env.next M) M (vecPtr M a + BitVec.ofNat 64 (40 * (t + 1))) acc[t] ∧
      Sep M a (vecPtr M a) (vecCap M a).toNat (vecPtr M a + BitVec.ofNat 64 (40 * (t + 1))) acc[t]

/-- **The clone `mo` at `S`**: a monomial's vector, its buffer in `[lo, NEXT)`, its indices below `2^64`, its words
    apart from `self`'s header `a` and terms' buffer. -/
def CloneV (env : Env) (lo a : Word) (M : MachineState) (S : Word) (mo : List Nat) : Prop :=
  ∃ qc capc, VecAt UsizesAt M S qc capc mo ∧ BufIn lo (env.next M) qc capc 8 ∧ (∀ i ∈ mo, i < 2 ^ 64) ∧
    (mo.length = 0 ∨ ((qc.toNat + 8 * mo.length ≤ a.toNat ∨ a.toNat + 24 ≤ qc.toNat) ∧
      ((vecCap M a).toNat = 0 ∨ qc.toNat + 8 * mo.length ≤ (vecPtr M a).toNat ∨
        (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ qc.toNat)))

/-- No later terms: the gap at the end. -/
theorem gapV_of_selfV {env : Env} {lo a : Word} {M : MachineState} {acc : List (List Nat × E)}
    (h : SelfV env lo a M acc) (hroom : acc.length < (vecCap M a).toNat)
    (hlo : lo.toNat ≤ (vecPtr M a).toNat) : GapV env lo a M acc acc.length := by
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨⟨q, cap, hv, -⟩, hS⟩ := h
  have hcap : (vecCap M a).toNat < 2 ^ 63 := by
    rw [hv.cap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.cap_lt; omega)]; exact hv.cap_lt
  refine ⟨hlen, hroom, hcap, le_refl _, hlo, (hreg.resolve_left (by omega)).2, fun t _ ht => ⟨hterms t ht, hS t ht⟩,
    fun t h1 h2 => absurd h2 (by omega)⟩

/-- **The later terms moved one slot up** (`memmove` of `40 (n - j)` bytes from slot `j` to slot `j + 1`), every
    other word below `NEXT` and `self`'s header kept: the gap at `j`. -/
theorem gapV_move {env : Env} {lo a : Word} {M M1 : MachineState} {acc : List (List Nat × E)} {j : Nat}
    (h : SelfV env lo a M acc) (hroom : acc.length < (vecCap M a).toNat) (hj : j < acc.length)
    (hlo : lo.toNat ≤ (vecPtr M a).toNat) (hP8 : (vecPtr M a).toNat % 8 = 0)
    (hcopy : ∀ k, k < 40 * (acc.length - j) →
      M1.getByte (vecPtr M a + BitVec.ofNat 64 (40 * j) + 40#64 + BitVec.ofNat 64 k) =
        M.getByte (vecPtr M a + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 k))
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat →
      (b.toNat < (vecPtr M a).toNat + 40 * j + 40 ∨ (vecPtr M a).toNat + 40 * (acc.length + 1) ≤ b.toNat) →
      M1.getMem b = M.getMem b)
    (hhdr : ∀ i, i < 3 → M1.getMem (a + BitVec.ofNat 64 (8 * i)) = M.getMem (a + BitVec.ofNat 64 (8 * i)))
    (hn : (env.next M).toNat ≤ (env.next M1).toNat) : GapV env lo a M1 acc j := by
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨⟨q, cap, hv, -⟩, hS⟩ := h
  have hreg := hreg.resolve_left (by omega)
  have hcap : (vecCap M a).toNat < 2 ^ 63 := by
    rw [hv.cap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.cap_lt; omega)]; exact hv.cap_lt
  have hp1 : vecPtr M1 a = vecPtr M a := hhdr 1 (by omega)
  have hc1 : vecCap M1 a = vecCap M a := hhdr 0 (by omega)
  have hl1 : vecLen M1 a = vecLen M a := hhdr 2 (by omega)
  rw [GapV, hp1, hc1, hl1]
  set P := vecPtr M a with hP
  set C := (vecCap M a).toNat with hC
  have hslot : ∀ t, t ≤ acc.length → (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t :=
    fun t ht => toNat_add_ofNat (by omega)
  have hmono : ∀ t (ht : t < acc.length), ∀ k, k < acc[t].1.length →
      M1.getMem (M.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) =
        M.getMem (M.getMem (P + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) := by
    intro t ht k hk'
    have hmn := termIn_mono (hterms t ht)
    obtain ⟨-, hsep⟩ := hS t ht
    have hsep := hsep.resolve_left (by omega)
    have hr := hmn.2.resolve_left (by omega)
    refine hk _ ?_ ?_ <;> rw [toNat_add_ofNat (by omega)]
    · omega
    · rcases hsep.2 with h | h | h
      · omega
      · left; omega
      · right; have := Nat.mul_le_mul_left 40 (show acc.length + 1 ≤ C by omega); omega
  have hlow : ∀ t, t < j → ∀ o, o < 40 → o % 8 = 0 → M1.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
      M.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun t ht o ho _ => by
    refine hk _ ?_ ?_ <;> rw [toNat_add_ofNat (by rw [hslot t (by omega)]; omega), hslot t (by omega)]
    · have := Nat.mul_le_mul_left 40 (show t + 1 ≤ C by omega); omega
    · left; omega
  have hup : ∀ t, j ≤ t → t < acc.length → ∀ o, o < 40 → o % 8 = 0 →
      M1.getMem (P + BitVec.ofNat 64 (40 * (t + 1)) + BitVec.ofNat 64 o) =
        M.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun t h1 h2 o ho ho8 => by
    have eS : (P + BitVec.ofNat 64 (40 * j)).toNat = P.toNat + 40 * j := hslot j (by omega)
    refine Runtime.GrownWords.getMem_eq_of_getByte ?_ ?_ fun k hk' => ?_
    · rw [toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega)]; omega
    · rw [toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega)]; omega
    · have e1 : P + BitVec.ofNat 64 (40 * (t + 1)) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
          P + BitVec.ofNat 64 (40 * j) + 40#64 + BitVec.ofNat 64 (40 * (t - j) + o + k) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega)]; omega),
          toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega),
          toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), eS]; omega), toNat_add_ofNat (by omega), eS]
        omega)
      have e2 : P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
          P + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 (40 * (t - j) + o + k) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega)]; omega),
          toNat_add_ofNat (by rw [hslot _ (by omega)]; omega), hslot _ (by omega), toNat_add_ofNat (by omega), eS]
        omega)
      rw [e1, e2]
      exact hcopy _ (by omega)
  refine ⟨hlen, hroom, hcap, by omega, hlo, by omega, fun t ht ht' => ⟨?_, ?_⟩, fun t ht ht' => ⟨?_, ?_⟩⟩
  · exact termIn_mono_hi (termIn_copy (hterms t ht') (hlow t ht) (hmono t ht')) hn
  · obtain ⟨s1, s2⟩ := hS t ht'
    refine ⟨s1, ?_⟩
    rw [hlow t ht 8 (by omega) (by omega)]
    exact s2
  · exact termIn_mono_hi (termIn_copy (hterms t ht') (hup t ht ht') (hmono t ht')) hn
  · obtain ⟨s1, s2⟩ := hS t ht'
    refine ⟨s1, ?_⟩
    rw [hup t ht ht' 8 (by omega) (by omega)]
    exact s2

/-- **The new term stored** in the gap at `j`, at `T`: the clone's header from `S`, the coefficient `c`'s limbs,
    the length one more. `self` holds `acc` with `(mo, c)` inserted at `j`. -/
theorem selfV_store {env : Env} {lo a S T n : Word} {M : MachineState} {acc : List (List Nat × E)} {j : Nat}
    {mo : List Nat} {c : E} (h : GapV env lo a M acc j) (hC : CloneV env lo a M S mo)
    (hT : T.toNat = (vecPtr M a).toNat + 40 * j) (hn : n.toNat = acc.length)
    (hha : a.toNat + 24 ≤ (vecPtr M a).toNat ∨ (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ a.toNat)
    (ha : a.toNat + 24 < 2 ^ 64)
    (hN : env.next ((((((M.setMem (T + 32#64) (Model.limbs c).2).setMem T (M.getMem S)).setMem (T + 8#64)
      (M.getMem (S + 8#64))).setMem (T + 16#64) (M.getMem (S + 16#64))).setMem (T + 24#64)
      (Model.limbs c).1).setMem (a + 16#64) (n + 1#64)) = env.next M) :
    SelfV env lo a ((((((M.setMem (T + 32#64) (Model.limbs c).2).setMem T (M.getMem S)).setMem (T + 8#64)
      (M.getMem (S + 8#64))).setMem (T + 16#64) (M.getMem (S + 16#64))).setMem (T + 24#64)
      (Model.limbs c).1).setMem (a + 16#64) (n + 1#64)) (acc.insertIdx j (mo, c)) := by
  obtain ⟨hlen, hroom, hcap, hj, hlo, hreg, hlow, hup⟩ := h
  obtain ⟨qc, capc, hv, hb, hbd, hsep⟩ := hC
  set P := vecPtr M a with hP
  set C := (vecCap M a).toNat with hCC
  set M6 := (((((M.setMem (T + 32#64) (Model.limbs c).2).setMem T (M.getMem S)).setMem (T + 8#64)
      (M.getMem (S + 8#64))).setMem (T + 16#64) (M.getMem (S + 16#64))).setMem (T + 24#64)
      (Model.limbs c).1).setMem (a + 16#64) (n + 1#64) with hM6
  have hslot : ∀ t, t ≤ acc.length → (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t :=
    fun t ht => toNat_add_ofNat (by omega)
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (T + 32#64).toNat = T.toNat + 32 := toNat_add_ofNat (by omega)
  have a16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have hk : ∀ x : Word, (x.toNat < T.toNat ∨ T.toNat + 40 ≤ x.toNat) →
      (x.toNat < a.toNat + 16 ∨ a.toNat + 24 ≤ x.toNat) → M6.getMem x = M.getMem x := fun x h1 h2 => by
    have ne : ∀ y : Word, x.toNat ≠ y.toNat → x ≠ y := fun y hxy e => hxy (by rw [e])
    rw [hM6, MachineState.getMem_setMem_ne (ne _ (by omega)), MachineState.getMem_setMem_ne (ne _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ (by omega)), MachineState.getMem_setMem_ne (ne _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ (by omega)), MachineState.getMem_setMem_ne (ne _ (by omega))]
  have hhdr : ∀ i, i < 2 → M6.getMem (a + BitVec.ofNat 64 (8 * i)) = M.getMem (a + BitVec.ofNat 64 (8 * i)) :=
    fun i hi => hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hp6 : vecPtr M6 a = P := hhdr 1 (by omega)
  have hc6 : vecCap M6 a = vecCap M a := hhdr 0 (by omega)
  have hl6 : vecLen M6 a = n + 1#64 := MachineState.getMem_setMem_eq
  have hlen' : (acc.insertIdx j (mo, c)).length = acc.length + 1 := List.length_insertIdx_of_le_length hj _
  -- a word of the buffer's slots or the monomials' words, kept unless in slot `j`
  have hmw : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < a.toNat ∨ a.toNat + 24 ≤ x.toNat) →
      (x.toNat < P.toNat + 40 * j ∨ P.toNat + 40 * j + 40 ≤ x.toNat) → M6.getMem x = M.getMem x :=
    fun x h1 h2 h3 => hk x (by omega) (by omega)
  have hslotw : ∀ t, t ≤ acc.length → t ≠ j → ∀ o, o < 40 →
      M6.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
        M.getMem (P + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun t ht htj o ho => by
    have := Nat.mul_le_mul_left 40 (show t + 1 ≤ C by omega)
    refine hmw _ ?_ ?_ ?_ <;> rw [toNat_add_ofNat (by rw [hslot t ht]; omega), hslot t ht]
    · omega
    · rcases hha with h | h <;> omega
    · rcases Nat.lt_or_gt_of_ne htj with h | h
      · left; have := Nat.mul_le_mul_left 40 (show t + 1 ≤ j by omega); omega
      · right; have := Nat.mul_le_mul_left 40 (show j + 1 ≤ t by omega); omega
  have hmonow : ∀ (T0 : Word) (x : List Nat × E), TermIn lo (env.next M) M T0 x →
      Sep M a P C T0 x → ∀ k, k < x.1.length →
      M6.getMem (M.getMem (T0 + 8#64) + BitVec.ofNat 64 (8 * k)) =
        M.getMem (M.getMem (T0 + 8#64) + BitVec.ofNat 64 (8 * k)) := fun T0 x ht hs k hk' => by
    have hmn := termIn_mono ht
    have hs := hs.2.resolve_left (by omega)
    have hr := hmn.2.resolve_left (by omega)
    refine hmw _ ?_ ?_ ?_ <;> rw [toNat_add_ofNat (by omega)]
    · omega
    · rcases hs.1 with h | h <;> omega
    · rcases hs.2 with h | h | h
      · omega
      · left; omega
      · right; have := Nat.mul_le_mul_left 40 (show j + 1 ≤ C by omega); omega
  have hqc : M.getMem (S + 8#64) = qc := hv.ptr_eq
  have hTP : T = P + BitVec.ofNat 64 (40 * j) := BitVec.eq_of_toNat_eq (by rw [hT, hslot j hj])
  have hTb : P.toNat + 40 * j + 40 ≤ P.toNat + 40 * C := by
    have := Nat.mul_le_mul_left 40 (show j + 1 ≤ C by omega); omega
  have hTa : T.toNat + 40 ≤ a.toNat ∨ a.toNat + 24 ≤ T.toNat := by rcases hha with h | h <;> omega
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y hxy e => hxy (by rw [e])
  have hT0 : T + BitVec.ofNat 64 0 = T := BitVec.add_zero T
  have hS0 : S + BitVec.ofNat 64 0 = S := BitVec.add_zero S
  -- the new term
  have hnew : TermIn lo (env.next M) M6 T (mo, c) := by
    refine ⟨qc, capc, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ⟨hv.elems.1, fun k hk' => ?_⟩⟩, hb, ?_⟩
    · show M6.getMem (T + 8#64) = qc
      rw [hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      exact hqc
    · show M6.getMem (T + BitVec.ofNat 64 0) = BitVec.ofNat 64 capc
      rw [hT0, hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      have := hv.cap_eq; unfold vecCap at this; rw [hS0] at this; exact this
    · show M6.getMem (T + 16#64) = BitVec.ofNat 64 mo.length
      rw [hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq]
      have := hv.len_eq; unfold vecLen at this; exact this
    · simp only [List.length_map] at hk'
      have hbd' := hv.elems.1
      simp only [List.length_map] at hbd'
      have hs := hsep.resolve_left (by omega)
      have hr : lo.toNat ≤ qc.toNat ∧ qc.toNat + 8 * mo.length ≤ (env.next M).toNat := by
        rcases hb with hb | ⟨hb1, hb2⟩
        · have := hv.len_le; omega
        · have := Nat.mul_le_mul_left 8 hv.len_le; exact ⟨hb1, by omega⟩
      rw [hmw _ (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]; rcases hs.1 with h | h <;> omega)
        (by rw [toNat_add_ofNat (by omega)]; rcases hs.2 with h | h | h <;> omega)]
      exact hv.elems.2 k (by simpa using hk')
    · unfold EAt
      simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1]
      rw [add_add, add_add]
      refine ⟨?_, ?_⟩
      · show M6.getMem (T + 24#64) = _
        rw [hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · show M6.getMem (T + 32#64) = _
        rw [hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  have hnew8 : M6.getMem (T + 8#64) = qc := by
    rw [hM6, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    exact hqc
  have hCe : vecCap M a = BitVec.ofNat 64 C :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e1 : n + 1#64 = BitVec.ofNat 64 (acc.length + 1) := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hn])
  have hup' : ∀ t (h1 : j < t) (h2 : t ≤ acc.length),
      TermIn lo (env.next M) M (P + BitVec.ofNat 64 (40 * t)) (acc[t - 1]'(by omega)) ∧
        Sep M a P C (P + BitVec.ofNat 64 (40 * t)) (acc[t - 1]'(by omega)) := fun t h1 h2 => by
    have := hup (t - 1) (by omega) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  have hbnd : P.toNat + Layouts.VecUsizeE.byteSize * (acc.insertIdx j (mo, c)).length < 2 ^ 64 := by
    simp only [hlen', Layouts.VecUsizeE.byteSize]
    have := (env.next M).isLt
    have := Nat.mul_le_mul_left 40 (show acc.length + 1 ≤ C by omega)
    omega
  rw [SelfV, hN, hp6, hc6]
  refine ⟨⟨P, C, ⟨hp6, by rw [hc6]; exact hCe, by rw [hl6, e1, hlen'], by rw [hlen']; omega, hcap,
    ⟨hbnd, fun t ht => ?_⟩⟩, .inr ⟨hlo, by simpa using hreg⟩⟩, fun t ht => ?_⟩
  · simp only [Layouts.VecUsizeE.byteSize]
    have ht' : t < acc.length + 1 := by simpa [hlen'] using ht
    rcases Nat.lt_trichotomy t j with htj | rfl | htj
    · rw [List.getElem_insertIdx_of_lt htj]
      obtain ⟨h1, h2⟩ := hlow t htj (by omega)
      exact termIn_copy h1 (fun o ho _ => hslotw t (by omega) (by omega) o ho) (hmonow _ _ h1 h2)
    · rw [List.getElem_insertIdx_self, ← hTP]; exact hnew
    · rw [List.getElem_insertIdx_of_gt htj]
      obtain ⟨h1, h2⟩ := hup' t htj (by omega)
      exact termIn_copy h1 (fun o ho _ => hslotw t (by omega) (by omega) o ho) (hmonow _ _ h1 h2)
  · have ht' : t < acc.length + 1 := by simpa [hlen'] using ht
    rcases Nat.lt_trichotomy t j with htj | rfl | htj
    · rw [List.getElem_insertIdx_of_lt htj]
      obtain ⟨h1, h2⟩ := hlow t htj (by omega)
      unfold Sep at h2 ⊢
      rw [hslotw t (by omega) (by omega) 8 (by omega)]; exact h2
    · rw [List.getElem_insertIdx_self, ← hTP]
      unfold Sep
      rw [hnew8]; exact ⟨hbd, hsep⟩
    · rw [List.getElem_insertIdx_of_gt htj]
      obtain ⟨h1, h2⟩ := hup' t htj (by omega)
      unfold Sep at h2 ⊢
      rw [hslotw t (by omega) (by omega) 8 (by omega)]; exact h2

/-! ## The Model's step -/

theorem predAt_map {α β : Type} (l : List α) (f : α → β) (pred : β → Bool) (i : Nat) :
    Model.predAt (l.map f) pred i = Model.predAt l (pred ∘ f) i := by
  simp [Model.predAt, List.getElem?_map]

theorem partitionLoop_map {α β : Type} (l : List α) (f : α → β) (pred : β → Bool) :
    ∀ size base, Model.partitionLoop (l.map f) pred size base = Model.partitionLoop l (pred ∘ f) size base := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro base
    conv_lhs => rw [Model.partitionLoop]
    conv_rhs => rw [Model.partitionLoop]
    rw [predAt_map]
    split
    · exact ih _ (by omega) _
    · rfl

/-- **The search over the monomials is the Model's over the terms.** -/
theorem partitionPoint_map (acc : List (List Nat × E)) (mo : List Nat) :
    Model.partitionPointRust (acc.map (·.1)) (AddScaledSearchF.lessP mo) =
      Model.partitionPointRust acc fun t => decide (t.1 < mo) := by
  unfold Model.partitionPointRust
  simp only [List.length_map, partitionLoop_map, predAt_map]
  rfl

/-- **`addTermRust` when the term at the index has the monomial**: its coefficient added. -/
theorem addTerm_eq_set {acc : List (List Nat × E)} {mo : List Nat} {c : E} {j : Nat} (hj : j < acc.length)
    (hidx : Model.partitionPointRust acc (fun t => decide (t.1 < mo)) = j) (hm : acc[j].1 = mo) :
    Model.addTermRust acc mo c = acc.set j (mo, acc[j].2 + c) := by
  unfold Model.addTermRust
  simp only [hidx, List.getElem?_eq_getElem hj]
  simp [hm]

/-- **`addTermRust` otherwise**: the term inserted at the index. -/
theorem addTerm_eq_insert {acc : List (List Nat × E)} {mo : List Nat} {c : E} {j : Nat}
    (hidx : Model.partitionPointRust acc (fun t => decide (t.1 < mo)) = j)
    (hm : ∀ h : j < acc.length, acc[j].1 ≠ mo) :
    Model.addTermRust acc mo c = acc.insertIdx j (mo, c) := by
  unfold Model.addTermRust
  simp only [hidx]
  rcases Nat.lt_or_ge j acc.length with hj | hj
  · simp only [List.getElem?_eq_getElem hj]
    simp [hm hj]
  · simp [List.getElem?_eq_none hj]

/-! ## `memcmp` -/

theorem memcmpVal_self : ∀ xs : List (BitVec 8), memcmpVal xs xs = 0
  | [] => rfl
  | x :: xs => by simp [memcmpVal, memcmpVal_self xs]

/-- `memcmp` of equal-length strings is zero only when they are equal, and then its sign extension too. -/
theorem memcmpVal_ne : ∀ xs ys : List (BitVec 8), xs.length = ys.length → xs ≠ ys →
    UnOp.eval (.sext .b4) (memcmpVal xs ys) ≠ 0
  | [], [], _, h => absurd rfl h
  | x :: xs, y :: ys, hl, h => by
    simp only [memcmpVal]
    split
    · next hxy =>
      subst hxy
      exact memcmpVal_ne xs ys (by simpa using hl) (fun e => h (by rw [e]))
    · next hxy =>
      simp only [UnOp.eval]
      intro e
      have h32 : (x.setWidth 64 - y.setWidth 64).setWidth 32 ≠ 0 := by
        intro e'
        apply hxy
        have := congrArg BitVec.toNat e'
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at this
        apply BitVec.eq_of_toNat_eq
        have hx := x.isLt; have hy := y.isLt
        simp at this
        omega
      apply h32
      have h1 := congrArg BitVec.toInt e
      rw [BitVec.toInt_signExtend_of_le (by decide)] at h1
      have : ((x.setWidth 64 - y.setWidth 64).setWidth 32).toInt = (0#32).toInt := by simpa [Width.bits] using h1
      exact BitVec.toInt_inj.mp this

/-- **Two monomials' bytes are equal exactly when the monomials are**, their words at aligned `q1` and `q2`. -/
theorem bytes_iff {M : MachineState} {q1 q2 : Word} {ms1 ms2 : List Nat} (hl : ms1.length = ms2.length)
    (h1 : q1.toNat % 8 = 0) (h2 : q2.toNat % 8 = 0) (hb1 : q1.toNat + 8 * ms1.length < 2 ^ 64)
    (hb2 : q2.toNat + 8 * ms1.length < 2 ^ 64) (hv1 : ∀ x ∈ ms1, x < 2 ^ 64) (hv2 : ∀ x ∈ ms2, x < 2 ^ 64)
    (hw1 : ∀ k (h : k < ms1.length), M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms1[k])
    (hw2 : ∀ k (h : k < ms2.length), M.getMem (q2 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms2[k]) :
    bytesFrom M q1 (8 * ms1.length) = bytesFrom M q2 (8 * ms1.length) ↔ ms1 = ms2 := by
  have e : ∀ q : Word, q.toNat + 8 * ms1.length < 2 ^ 64 → ∀ k t, k < ms1.length → t < 8 →
      q + BitVec.ofNat 64 (8 * k + t) = q + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t := fun q hq k t hk ht => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have al : ∀ q : Word, q.toNat % 8 = 0 → q.toNat + 8 * ms1.length < 2 ^ 64 → ∀ k, k < ms1.length →
      (q + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := fun q hq hqb k hk => by
    rw [toNat_add_ofNat (by omega)]; omega
  constructor
  · intro hb
    refine List.ext_getElem hl fun k hk1 hk2 => ?_
    have hw : M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = M.getMem (q2 + BitVec.ofNat 64 (8 * k)) :=
      Runtime.GrownWords.getMem_eq_of_getByte (al q1 h1 hb1 k hk1) (al q2 h2 hb2 k hk1) fun t ht => by
        have := congrArg (fun l => l[8 * k + t]?) hb
        simp only [bytesFrom, List.getElem?_map, List.getElem?_range (show 8 * k + t < 8 * ms1.length by omega),
          Option.map_some, Option.some.injEq] at this
        rw [← e q1 hb1 k t hk1 ht, ← e q2 hb2 k t hk1 ht]; exact this
    rw [hw1 k hk1, hw2 k hk2] at hw
    exact AddScaledSearchF.ofNat_inj (hv1 _ (List.getElem_mem hk1)) (hv2 _ (List.getElem_mem hk2)) hw
  · intro he
    subst he
    refine List.ext_getElem (by simp [bytesFrom]) fun i hi1 hi2 => ?_
    simp only [bytesFrom, List.length_map, List.length_range] at hi1
    simp only [bytesFrom, List.getElem_map, List.getElem_range]
    have hk : i / 8 < ms1.length := by omega
    have hi : i = 8 * (i / 8) + i % 8 := by omega
    rw [hi, e q1 hb1 _ _ hk (by omega), e q2 hb2 _ _ hk (by omega),
      getByte_aligned (al q1 h1 hb1 _ hk) (by omega), getByte_aligned (al q2 h2 hb2 _ hk) (by omega),
      hw1 _ hk, hw2 _ hk]

/-! ## The clone -/

/-- **The clone after `clone`**: the monomial's vector at `S`, its buffer new unless empty. -/
theorem cloneV_of {env : Env} {lo a S qc : Word} {M M1 : MachineState} {mo : List Nat}
    (hvec : VecAt UsizesAt M1 S qc mo.length mo)
    (hfr : mo.length = 0 ∨ ((env.next M).toNat ≤ qc.toNat ∧ qc.toNat + 8 * mo.length ≤ (env.next M1).toNat))
    (hbd : ∀ i ∈ mo, i < 2 ^ 64) (hlo : lo.toNat ≤ (env.next M).toNat)
    (hhdr : a.toNat + 24 ≤ (env.next M).toNat ∨ (env.next M1).toNat ≤ a.toNat)
    (hbuf : (vecCap M1 a).toNat = 0 ∨ (vecPtr M1 a).toNat + 40 * (vecCap M1 a).toNat ≤ (env.next M).toNat) :
    CloneV env lo a M1 S mo := by
  refine ⟨qc, mo.length, hvec, ?_, hbd, ?_⟩
  · rcases hfr with h | h
    · exact .inl h
    · exact .inr ⟨by omega, by omega⟩
  · rcases hfr with h | h
    · exact .inl h
    · right
      refine ⟨by rcases hhdr with h' | h' <;> omega, ?_⟩
      rcases hbuf with h' | h'
      · exact .inl h'
      · right; right; omega

/-- **The clone kept**: its header and its words kept, `NEXT` no lower, `self`'s buffer the same or new. -/
theorem cloneV_move {env : Env} {lo a S : Word} {M M' : MachineState} {mo : List Nat}
    (h : CloneV env lo a M S mo)
    (hS : ∀ i, i < 3 → M'.getMem (S + BitVec.ofNat 64 (8 * i)) = M.getMem (S + BitVec.ofNat 64 (8 * i)))
    (hw : ∀ k, k < mo.length → M'.getMem (vecPtr M S + BitVec.ofNat 64 (8 * k)) =
      M.getMem (vecPtr M S + BitVec.ofNat 64 (8 * k)))
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hbuf : (vecPtr M' a = vecPtr M a ∧ vecCap M' a = vecCap M a) ∨ (env.next M).toNat ≤ (vecPtr M' a).toNat) :
    CloneV env lo a M' S mo := by
  obtain ⟨qc, capc, hv, hb, hbd, hsep⟩ := h
  have hq : vecPtr M S = qc := hv.ptr_eq
  have hr : mo.length = 0 ∨ qc.toNat + 8 * mo.length ≤ (env.next M).toNat := by
    rcases hb with hb | ⟨-, hb2⟩
    · have := hv.len_le; left; omega
    · have := Nat.mul_le_mul_left 8 hv.len_le; right; omega
  refine ⟨qc, capc, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ⟨hv.elems.1, fun k hk => ?_⟩⟩, ?_, hbd, ?_⟩
  · exact (hS 1 (by omega)).trans hv.ptr_eq
  · exact (hS 0 (by omega)).trans hv.cap_eq
  · exact (hS 2 (by omega)).trans hv.len_eq
  · simp only [List.length_map] at hk
    rw [← hq, hw k hk, hq]; exact hv.elems.2 k (by simpa using hk)
  · rcases hb with hb | ⟨hb1, hb2⟩
    · exact .inl hb
    · exact .inr ⟨hb1, by omega⟩
  · rcases Nat.eq_zero_or_pos mo.length with h0 | h0
    · exact .inl h0
    rcases hsep with h | ⟨h1, h2⟩
    · exact .inl h
    · right
      refine ⟨h1, ?_⟩
      rcases hbuf with ⟨e1, e2⟩ | hb'
      · rw [e1, e2]; exact h2
      · right; left; rcases hr with h | h <;> omega

/-- **`add_scaled`'s monomial test**: the sign-extended `memcmp` of two monomials of the same length is zero
    exactly when they are equal. -/
theorem cmp_iff {M : MachineState} {T o lo hi lo2 hi2 : Word} {x y : List Nat × E} (hx : TermIn lo hi M T x)
    (hy : TermIn lo2 hi2 M o y) (hbx : ∀ i ∈ x.1, i < 2 ^ 64) (hby : ∀ i ∈ y.1, i < 2 ^ 64)
    (hl : M.getMem (T + 16#64) = M.getMem (o + 16#64))
    (ha1 : x.1.length = 0 ∨ (M.getMem (T + 8#64)).toNat % 8 = 0)
    (ha2 : y.1.length = 0 ∨ (M.getMem (o + 8#64)).toNat % 8 = 0) :
    UnOp.eval (.sext .b4) (memcmpVal (bytesFrom M (M.getMem (T + 8#64)) (M.getMem (T + 16#64) <<< 3).toNat)
      (bytesFrom M (M.getMem (o + 8#64)) (M.getMem (T + 16#64) <<< 3).toNat)) = 0 ↔ x.1 = y.1 := by
  obtain ⟨q1, c1, hv1, -, -⟩ := hx
  obtain ⟨q2, c2, hv2, -, -⟩ := hy
  have hl1 : M.getMem (T + 16#64) = BitVec.ofNat 64 x.1.length := hv1.len_eq
  have hl2 : M.getMem (o + 16#64) = BitVec.ofNat 64 y.1.length := hv2.len_eq
  have hc1 := hv1.cap_lt
  have hc2 := hv2.cap_lt
  have hle1 := hv1.len_le
  have hle2 := hv2.len_le
  have ex : (BitVec.ofNat 64 x.1.length).toNat = x.1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ey : (BitVec.ofNat 64 y.1.length).toNat = y.1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : x.1.length = y.1.length := by
    have := congrArg BitVec.toNat (hl1.symm.trans (hl.trans hl2))
    rwa [ex, ey] at this
  have h8 : (M.getMem (T + 16#64) <<< 3).toNat = 8 * x.1.length := by
    have hx8 : x.1.length * 2 ^ 3 < 2 ^ 64 := by
      have := hv1.elems.1; simp only [List.length_map] at this; omega
    rw [hl1, BitVec.toNat_shiftLeft, ex, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx8]; omega
  rw [h8]
  have hq1 : M.getMem (T + 8#64) = q1 := hv1.ptr_eq
  have hq2 : M.getMem (o + 8#64) = q2 := hv2.ptr_eq
  have hw1 := hv1.elems
  have hw2 := hv2.elems
  simp only [UsizesAt, WordsAt, List.length_map, List.getElem_map] at hw1 hw2
  rcases Nat.eq_zero_or_pos x.1.length with h0 | h0
  · have e1 : x.1 = [] := List.eq_nil_of_length_eq_zero h0
    have e2 : y.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e1, e2]
    simp [bytesFrom, memcmpVal, UnOp.eval, Width.bits]
  rw [hq1] at ha1 ⊢
  rw [hq2] at ha2 ⊢
  have hb := bytes_iff (M := M) (q1 := q1) (q2 := q2) hlen (ha1.resolve_left (by omega))
    (ha2.resolve_left (by omega)) hw1.1 (by rw [hlen]; exact hw2.1) hbx hby hw1.2 hw2.2
  constructor
  · intro h
    by_contra hne
    exact memcmpVal_ne _ _ (by simp [bytesFrom]) (fun e => hne (hb.1 e)) h
  · intro h
    rw [hb.2 h, memcmpVal_self]
    simp [UnOp.eval, Width.bits]

end Rv64mc.Proof.Layout.AddScaledVals
