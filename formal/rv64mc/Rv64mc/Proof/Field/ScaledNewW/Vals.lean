/-
  Rv64mc.Proof.Field.ScaledNewW.Vals

  The values `Scaled::new`'s parts carry. `Tab r q n M`: the tables' buffer `q` holds `T r i` (`Model`) below entry
  `n` and zero from `n` on; `Mono r t top M`: the chunk's monomial `r y^t` (`pw r t 0`) in the frame's words at
  `top - 144` and `top - 136`, where the code keeps it; `FW`: `ScaledNewT.Frm`, `Tab` and `Mono`, kept by the stores
  of an entry into the buffer (`FW.store2`) and by stores into the frame (`FW.stack`). The code's product by `x` is
  `Model.timesX` (`cx`; `cx2` where it takes the sign from the previous power shifted, as the code does).

  ## Main definitions

  * `TV`, `Tab`, `Mono`, `FW`

  ## Main results

  * `ashr63`, `cx`, `cx2`, `tab_store2`, `tab_skip`, `tab_setMem`, `tab_init`, `tab_final`, `FW.store2`, `FW.stack`
-/

import Rv64mc.Proof.Field.ScaledNewT
import Rv64mc.Proof.Field.ScaledNewW.Model

namespace Rv64mc.Proof.Field.ScaledNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model
open Rv64mc.Proof.Field.ScaledNewT (Frm Mem Hdr heap_ok)

/-! ## The product by `x` as the code computes it -/

/-- The code's arithmetic shift by `63`: all ones where the top bit is set. -/
theorem ashr63 (v : BitVec 64) : BinOp.ashr.eval v 63#64 = 0#64 - (v >>> 63) := by
  show v.sshiftRight 63 = _
  rcases hm : v.msb with _ | _
  · have hv : v.toNat < 2 ^ 63 := by
      have := (BitVec.msb_eq_false_iff_two_mul_lt (x := v)).1 hm; omega
    rw [BitVec.sshiftRight_eq_of_msb_false hm]
    have h0 : v >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [BitVec.toNat_ofNat]
      exact Nat.div_eq_of_lt hv)
    rw [h0]; decide
  · have hv : 2 ^ 63 ≤ v.toNat := by
      have := (BitVec.msb_eq_true_iff_two_mul_ge (x := v)).1 hm; omega
    rw [BitVec.sshiftRight_eq_of_msb_true hm]
    have hn : (~~~v).msb = false := by simp [hm]
    have hnv : (~~~v).toNat < 2 ^ 63 := by
      have := (BitVec.msb_eq_false_iff_two_mul_lt (x := ~~~v)).1 hn; omega
    have h0 : (~~~v) >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [BitVec.toNat_ofNat]
      exact Nat.div_eq_of_lt hnv)
    have h1 : v >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [BitVec.toNat_ofNat]
      have := v.isLt; omega)
    rw [h0, h1]; decide

/-- **The code's product by `x`** is `timesX`. -/
theorem cx (v : BitVec 64) : BinOp.ashr.eval v 63#64 &&& 27#64 ^^^ v <<< 1 = timesX v := by
  rw [ashr63, timesX, BitVec.xor_comm]

/-- The top bit of `timesX v` is that of `v <<< 1`. -/
theorem timesX_top (v : BitVec 64) : timesX v >>> 63 = (v <<< 1) >>> 63 := by
  rw [timesX, BitVec.ushiftRight_xor_distrib]
  have h0 : ((0#64 - v >>> 63) &&& 0x1B#64) >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]
    exact Nat.div_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (by decide)))
  rw [h0, BitVec.xor_zero]

/-- **The code's product by `x` of a power `timesX v`**, the sign taken from `v <<< 1`. -/
theorem cx2 (v : BitVec 64) :
    BinOp.ashr.eval (v <<< 1) 63#64 &&& 27#64 ^^^ timesX v <<< 1 = timesX (timesX v) := by
  show _ = timesX v <<< 1 ^^^ ((0#64 - (timesX v >>> 63)) &&& 0x1B#64)
  rw [ashr63, timesX_top, BitVec.xor_comm]

/-- **The code's product by `y`**'s second limb, `a ^^^ timesX v`, as it computes it. -/
theorem ytimes (v a : BitVec 64) : v <<< 1 ^^^ a ^^^ (BinOp.ashr.eval v 63#64 &&& 27#64) = a ^^^ timesX v := by
  rw [← cx, BitVec.xor_comm (v <<< 1) a, BitVec.xor_assoc, BitVec.xor_comm (v <<< 1)]

/-! ## The tables' buffer -/

/-- Entry `i` with the first `n` filled. -/
def TV (r : Limbs) (n i : ℕ) : Limbs := if i < n then T r i else eZero

/-- The buffer `q`'s `1408` entries: `T r i` below `n`, zero from `n` on. -/
def Tab (r : Limbs) (q : Word) (n : ℕ) (M : MachineState) : Prop :=
  ∀ i, i < 1408 → ∀ a : Word, (a.toNat = q.toNat + 16 * i → M.getMem a = (TV r n i).1) ∧
    (a.toNat = q.toNat + 16 * i + 8 → M.getMem a = (TV r n i).2)

/-- **An entry's two stores** fill entry `n`. -/
theorem tab_store2 {r : Limbs} {q b b8 v1 v2 : Word} {n : ℕ} {M : MachineState} (h : Tab r q n M)
    (hb : b.toNat = q.toNat + 16 * n) (hb8 : b8.toNat = b.toNat + 8) (hv1 : v1 = (T r n).1)
    (hv2 : v2 = (T r n).2) : Tab r q (n + 1) ((M.setMem b v1).setMem b8 v2) := by
  intro i hi a
  have hTV : TV r (n + 1) i = if i = n then T r n else TV r n i := by
    unfold TV
    by_cases e : i = n
    · subst e; simp
    · rw [ite_eq_right e]; by_cases h1 : i < n
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  rw [hTV]
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y h e => h (e ▸ rfl)
  constructor
  · intro ha
    by_cases e : i = n
    · subst e
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        show a = b from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, ite_eq_left rfl, hv1]
    · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        ite_eq_right e]
      exact (h i hi a).1 ha
  · intro ha
    by_cases e : i = n
    · subst e
      rw [show a = b8 from BitVec.eq_of_toNat_eq (by omega), MachineState.getMem_setMem_eq, ite_eq_left rfl, hv2]
    · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        ite_eq_right e]
      exact (h i hi a).2 ha

/-- An entry already zero in the run: the window's first. -/
theorem tab_skip {r : Limbs} {q : Word} {n : ℕ} {M : MachineState} (h : Tab r q n M) (hz : T r n = eZero) :
    Tab r q (n + 1) M := by
  intro i hi a
  have hTV : TV r (n + 1) i = TV r n i := by
    unfold TV
    by_cases e : i = n
    · subst e; simp [hz]
    · by_cases h1 : i < n
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  rw [hTV]; exact h i hi a

/-- A store above the buffer keeps it. -/
theorem tab_setMem {r : Limbs} {q x v : Word} {n : ℕ} {M : MachineState} (h : Tab r q n M)
    (hx : q.toNat + 16 * 1408 ≤ x.toNat) : Tab r q n (M.setMem x v) := by
  intro i hi a
  have ne : ∀ y : Word, y.toNat < x.toNat → x ≠ y := fun y hy e => by rw [e] at hy; omega
  exact ⟨fun ha => by rw [MachineState.getMem_setMem_ne (ne a (by omega)).symm]; exact (h i hi a).1 ha,
    fun ha => by rw [MachineState.getMem_setMem_ne (ne a (by omega)).symm]; exact (h i hi a).2 ha⟩

/-- A buffer of zeros (`from_elem`'s) holds nothing filled yet. -/
theorem tab_init {r : Limbs} {q : Word} {M : MachineState}
    (h : EListAt M q (List.replicate 1408 (0#64, 0#64))) : Tab r q 0 M := by
  intro i hi a
  have he := h.2 i (by rw [List.length_replicate]; exact hi)
  simp only [List.getElem_replicate, EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at he
  have h1 := h.1
  simp only [List.length_replicate, Layouts.E.byteSize] at h1
  have ek : (q + BitVec.ofNat 64 (16 * i)).toNat = q.toNat + 16 * i := toNat_add_ofNat (by omega)
  simp only [TV, Nat.not_lt_zero, ite_false, eZero]
  constructor
  · intro ha
    rw [show a = q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0 from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), ek, ha]; rfl)]
    exact he.1
  · intro ha
    rw [show a = q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), ek, ha])]
    exact he.2

/-- **The buffer filled is `Model.scaledNew r`.** -/
theorem tab_final {r : Limbs} {q : Word} {M : MachineState} (h : Tab r q 1408 M)
    (hq : q.toNat + 16 * 1408 < 2 ^ 64) : EListAt M q (scaledNew r) := by
  obtain ⟨hl, hg⟩ := scaledNew_getD r
  refine ⟨by rw [hl]; simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [hl] at hk
  have hv : (scaledNew r)[k]'(by rw [hl]; exact hk) = T r k := by
    have := hg k hk
    rwa [List.getD_eq_getElem _ _ (by rw [hl]; exact hk)] at this
  have ek : (q + BitVec.ofNat 64 (Layouts.E.byteSize * k)).toNat = q.toNat + 16 * k :=
    toNat_add_ofNat (by simp only [Layouts.E.byteSize]; omega)
  have ht := h k hk
  simp only [TV, hk, ↓reduceIte] at ht
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, hv]
  exact ⟨(ht _).1 (by rw [toNat_add_ofNat (by omega), ek]; rfl),
    (ht _).2 (by rw [toNat_add_ofNat (by omega), ek])⟩

/-! ## The frame's values -/

/-- The chunk's monomial `r y^t` in the frame, `c0` at `top - 144`, `c1` at `top - 136`. -/
def Mono (r : Limbs) (t : ℕ) (top : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551472#64) = (pw r t 0).1 ∧ M.getMem (top + 18446744073709551480#64) = (pw r t 0).2

/-- `Frm`, the buffer's values with `n` entries filled, the chunk's monomial. -/
def FW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (w : Nat) (r : Limbs)
    (t n : ℕ) (M : MachineState) : Prop :=
  Frm env ret top regs m cp q w M ∧ Tab r q n M ∧ Mono r t top M

/-- **An entry's two stores into the buffer** keep `FW` and fill entry `n`. -/
theorem FW.store2 {env : Env} {ret top cp q b b8 v1 v2 : Word} {regs : Reg → Word} {m M : MachineState} {w : Nat}
    {r : Limbs} {t n : ℕ} (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (h : FW env ret top regs m cp q w r t n M) (hn : n < 1408) (hb : b.toNat = q.toNat + 16 * n)
    (hb8 : b8.toNat = b.toNat + 8) (hv1 : v1 = (T r n).1) (hv2 : v2 = (T r n).2) :
    FW env ret top regs m cp q w r t (n + 1) ((M.setMem b v1).setMem b8 v2) := by
  obtain ⟨hF, hT, h144, h136⟩ := h
  obtain ⟨⟨-, -, -, -, -, hcp1, -, -, -, -, -⟩, hM, -⟩ := id hF
  have rd1 := (heap_ok hlim hF.1 hF.2.1 (a := b) (by omega) (by omega) v1).2.2
  have hF1 : Frm env ret top regs m cp q w (M.setMem b v1) := hF.store hlim (by omega) (by omega) v1
  have rd2 := (heap_ok hlim hF1.1 hF1.2.1 (a := b8) (by omega) (by omega) v2).2.2
  have hst : ∀ c : ℕ, c ≤ 176 → 0 < c → ((M.setMem b v1).setMem b8 v2).getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
      M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c hc hc0 => by
    have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [rd2 _ (by omega), rd1 _ (by omega)]
  refine ⟨hF1.store hlim (by omega) (by omega) v2, tab_store2 hT hb hb8 hv1 hv2, ?_, ?_⟩
  · rw [show (18446744073709551472#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 144) from rfl, hst 144 (by omega)
      (by omega)]; exact h144
  · rw [show (18446744073709551480#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 136) from rfl, hst 136 (by omega)
      (by omega)]; exact h136

/-! ## Windows and powers as the parts name them -/

/-- The first entry of window `11 - k` of limb `2 - c`: `c` chunks and `k` blocks left. -/
def bs (c k : ℕ) : ℕ := ((2 - c) * 11 + (11 - k)) * 64

/-- **Entry `2^b + m` of the current window** is entry `m` plus its power `b`. -/
theorem T_addB (r : Limbs) {c k b m : ℕ} (hk1 : 1 ≤ k) (hb : b < 6) (hm : m < 2 ^ b) :
    T r (bs c k + 2 ^ b + m) = eAdd (T r (bs c k + m)) (pw r (2 - c) (6 * (11 - k) + b)) :=
  T_add r (by omega) hb hm

theorem pwX1 (r : Limbs) (t n : ℕ) : (pw r t (n + 1)).1 = timesX (pw r t n).1 := by rw [pw_succ]; rfl
theorem pwX2 (r : Limbs) (t n : ℕ) : (pw r t (n + 1)).2 = timesX (pw r t n).2 := by rw [pw_succ]; rfl

/-- The code's next power from the two before it, `c0`. -/
theorem step2a (r : Limbs) (t n : ℕ) :
    BinOp.ashr.eval ((pw r t n).1 <<< 1) 63#64 &&& 27#64 ^^^ (pw r t (n + 1)).1 <<< 1 = (pw r t (n + 2)).1 := by
  rw [pwX1 r t (n + 1), pwX1 r t n, cx2]

/-- The code's next power from the two before it, `c1`. -/
theorem step2b (r : Limbs) (t n : ℕ) :
    BinOp.ashr.eval ((pw r t n).2 <<< 1) 63#64 &&& 27#64 ^^^ (pw r t (n + 1)).2 <<< 1 = (pw r t (n + 2)).2 := by
  rw [pwX2 r t (n + 1), pwX2 r t n, cx2]

/-- An entry read below `n`: `T`. -/
theorem tab_read {r : Limbs} {q : Word} {n i : ℕ} {M : MachineState} (h : Tab r q n M) (hi : i < 1408)
    (hin : i < n) {a b : Word} (ha : a.toNat = q.toNat + 16 * i) (hb : b.toNat = q.toNat + 16 * i + 8) :
    M.getMem a = (T r i).1 ∧ M.getMem b = (T r i).2 := by
  have e : TV r n i = T r i := by simp only [TV, hin, ↓reduceIte]
  exact ⟨e ▸ (h i hi a).1 ha, e ▸ (h i hi b).2 hb⟩

/-- An entry read from `n` on: zero. -/
theorem tab_zero {r : Limbs} {q : Word} {n i : ℕ} {M : MachineState} (h : Tab r q n M) (hi : i < 1408)
    (hin : n ≤ i) {a b : Word} (ha : a.toNat = q.toNat + 16 * i) (hb : b.toNat = q.toNat + 16 * i + 8) :
    M.getMem a = 0#64 ∧ M.getMem b = 0#64 := by
  have e : TV r n i = eZero := by simp only [TV, show ¬ i < n by omega, ↓reduceIte]
  have h1 := (h i hi a).1 ha
  have h2 := (h i hi b).2 hb
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- A store below the stack keeps the monomial. -/
theorem Mono.heap {env : Env} {r : Limbs} {t : ℕ} {top a v : Word} {M : MachineState}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (h : Mono r t top M) (ha : a.toNat < env.stackLimit.toNat) :
    Mono r t top (M.setMem a v) := by
  have e1 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ne : ∀ y : Word, a.toNat < y.toNat → y ≠ a := fun y hy e => by rw [e] at hy; omega
  exact ⟨by rw [MachineState.getMem_setMem_ne (ne _ (by omega))]; exact h.1,
    by rw [MachineState.getMem_setMem_ne (ne _ (by omega))]; exact h.2⟩

/-! ## A window's first sixteen entries -/

theorem ent_lit (P : ℕ → Limbs) {n k m : ℕ} (h : n = 2 ^ k + m) (hm : m < 2 ^ k) :
    ent P n = eAdd (ent P m) (P k) := h ▸ ent_add P hm

theorem ent1 (P : ℕ → Limbs) : ent P 1 = eAdd (ent P 0) (P 0) := ent_lit P (k := 0) rfl (by decide)
theorem ent2 (P : ℕ → Limbs) : ent P 2 = eAdd (ent P 0) (P 1) := ent_lit P (k := 1) rfl (by decide)
theorem ent3 (P : ℕ → Limbs) : ent P 3 = eAdd (ent P 1) (P 1) := ent_lit P (k := 1) rfl (by decide)
theorem ent4 (P : ℕ → Limbs) : ent P 4 = eAdd (ent P 0) (P 2) := ent_lit P (k := 2) rfl (by decide)
theorem ent5 (P : ℕ → Limbs) : ent P 5 = eAdd (ent P 1) (P 2) := ent_lit P (k := 2) rfl (by decide)
theorem ent6 (P : ℕ → Limbs) : ent P 6 = eAdd (ent P 2) (P 2) := ent_lit P (k := 2) rfl (by decide)
theorem ent7 (P : ℕ → Limbs) : ent P 7 = eAdd (ent P 3) (P 2) := ent_lit P (k := 2) rfl (by decide)
theorem ent8 (P : ℕ → Limbs) : ent P 8 = eAdd (ent P 0) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent9 (P : ℕ → Limbs) : ent P 9 = eAdd (ent P 1) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent10 (P : ℕ → Limbs) : ent P 10 = eAdd (ent P 2) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent11 (P : ℕ → Limbs) : ent P 11 = eAdd (ent P 3) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent12 (P : ℕ → Limbs) : ent P 12 = eAdd (ent P 4) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent13 (P : ℕ → Limbs) : ent P 13 = eAdd (ent P 5) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent14 (P : ℕ → Limbs) : ent P 14 = eAdd (ent P 6) (P 3) := ent_lit P (k := 3) rfl (by decide)
theorem ent15 (P : ℕ → Limbs) : ent P 15 = eAdd (ent P 7) (P 3) := ent_lit P (k := 3) rfl (by decide)

theorem pw1a (r : Limbs) (t n : ℕ) : (pw r t (n + 1)).1 = timesX (pw r t n).1 := pwX1 r t n
theorem pw2a (r : Limbs) (t n : ℕ) : (pw r t (n + 2)).1 = timesX (pw r t (n + 1)).1 := pwX1 r t (n + 1)
theorem pw3a (r : Limbs) (t n : ℕ) : (pw r t (n + 3)).1 = timesX (pw r t (n + 2)).1 := pwX1 r t (n + 2)
theorem pw4a (r : Limbs) (t n : ℕ) : (pw r t (n + 4)).1 = timesX (pw r t (n + 3)).1 := pwX1 r t (n + 3)
theorem pw1b (r : Limbs) (t n : ℕ) : (pw r t (n + 1)).2 = timesX (pw r t n).2 := pwX2 r t n
theorem pw2b (r : Limbs) (t n : ℕ) : (pw r t (n + 2)).2 = timesX (pw r t (n + 1)).2 := pwX2 r t (n + 1)
theorem pw3b (r : Limbs) (t n : ℕ) : (pw r t (n + 3)).2 = timesX (pw r t (n + 2)).2 := pwX2 r t (n + 2)
theorem pw4b (r : Limbs) (t n : ℕ) : (pw r t (n + 4)).2 = timesX (pw r t (n + 3)).2 := pwX2 r t (n + 3)

end Rv64mc.Proof.Field.ScaledNewW
