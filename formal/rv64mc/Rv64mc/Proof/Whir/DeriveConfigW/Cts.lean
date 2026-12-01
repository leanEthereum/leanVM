/-
  Rv64mc.Proof.Whir.DeriveConfigW.Cts

  The contents of `derive_config`'s two vectors (`Cts`): `folds`' words at the pointer in its header's slot
  `top - 184`, `log_inv_rates`' at the pointer in `top - 160`, and the two buffers apart (each one's capacity ends
  before the other starts). Carried across what the code does to them: a store into the frame (`Cts.stk`), a push
  onto either vector (`Cts.push_f`, `Cts.push_r`), `grow_one` of either (`Cts.grow_f`, `Cts.grow_r`: the moved
  buffer's words by `WBufW.of_grown`, the other kept by the call's frame, the moved one fresh so apart).

  ## Main definitions

  * `fv`, `rv`, `Cts`

  ## Main results

  * `fv_succ`, `rv_succ`, `fv_get`, `rv_get`, `adm`
  * `Cts.keep`, `Cts.stk`, `Cts.push_f`, `Cts.push_r`, `Cts.push_r_stk`, `Cts.push_f_stk`, `Cts.stk_push_f`,
    `Cts.grow_f`, `Cts.grow_r`, `Hd.live`
-/

import Rv64mc.Proof.Whir.DeriveConfigT
import Rv64mc.Proof.Whir.DeriveConfigW.Model
import Rv64mc.Proof.Runtime.WBufW

namespace Rv64mc.Proof.Whir.DeriveConfigW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT)

/-- The first `n` folds of the ladder of size `logN`, as words. -/
def fv (logN n : Nat) : List Word := ((foldsOf logN).take n).map (BitVec.ofNat 64)

/-- The first `n` rates of the ladder of size `logN` from `r`, as words. -/
def rv (logN r n : Nat) : List Word := ((ratesOf logN r).take n).map (BitVec.ofNat 64)

/-- **The two vectors' contents**: `fs` at `folds`' pointer (slot `top - 184`), `rs` at `log_inv_rates`' (slot
    `top - 160`), and their buffers apart over their capacities (slots `top - 192`, `top - 168`). -/
def Cts (top : Word) (fs rs : List Word) (M : MachineState) : Prop :=
  WordsAt M (M.getMem (top + 18446744073709551432#64)) fs ∧ WordsAt M (M.getMem (top + 18446744073709551456#64)) rs ∧
    ((M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
        (M.getMem (top + 18446744073709551456#64)).toNat ∨
      (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
        (M.getMem (top + 18446744073709551432#64)).toNat)

theorem length_foldsOf (logN : Nat) : (foldsOf logN).length = (logN - 12) / 4 + 2 := by
  simp [foldsOf]

theorem length_ratesOf (logN r : Nat) : (ratesOf logN r).length = (logN - 12) / 4 + 2 := by
  simp [ratesOf]

theorem length_fv {logN n : Nat} (h : n ≤ (logN - 12) / 4 + 2) : (fv logN n).length = n := by
  simp only [fv, List.length_map, List.length_take, length_foldsOf]; omega

theorem length_rv {logN r n : Nat} (h : n ≤ (logN - 12) / 4 + 2) : (rv logN r n).length = n := by
  simp only [rv, List.length_map, List.length_take, length_ratesOf]; omega

/-- The next fold: `6` first, `4` after. -/
theorem fv_succ {logN n : Nat} (h : n < (logN - 12) / 4 + 2) :
    fv logN (n + 1) = fv logN n ++ [BitVec.ofNat 64 (if n = 0 then 6 else 4)] := by
  have h' : n < (foldsOf logN).length := by rw [length_foldsOf]; exact h
  rw [fv, fv, List.take_add_one, List.getElem?_eq_getElem h', List.map_append]
  congr
  cases n <;> simp [foldsOf]

/-- The next rate: `r + 3 n`. -/
theorem rv_succ {logN r n : Nat} (h : n < (logN - 12) / 4 + 2) :
    rv logN r (n + 1) = rv logN r n ++ [BitVec.ofNat 64 (r + 3 * n)] := by
  have h' : n < (ratesOf logN r).length := by rw [length_ratesOf]; exact h
  rw [rv, rv, List.take_add_one, List.getElem?_eq_getElem h', List.map_append]
  simp [ratesOf]

/-- A fold after the first, read back: `4`. -/
theorem fv_get {M : MachineState} {p : Word} {logN n k : Nat} (h : WordsAt M p (fv logN n)) (hk : k < n)
    (hk' : k < (logN - 12) / 4 + 2) (h0 : 0 < k) {b : Word} (hb : b.toNat = p.toNat + 8 * k) : M.getMem b = 4#64 := by
  have hl : k < (fv logN n).length := by simp only [fv, List.length_map, List.length_take, length_foldsOf]; omega
  rw [Runtime.WBufW.get h hl hb]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [fv, foldsOf]

/-- A rate read back: `r + 3 k`. -/
theorem rv_get {M : MachineState} {p : Word} {logN r n k : Nat} (h : WordsAt M p (rv logN r n)) (hk : k < n)
    (hk' : k < (logN - 12) / 4 + 2) {b : Word} (hb : b.toNat = p.toNat + 8 * k) :
    M.getMem b = BitVec.ofNat 64 (r + 3 * k) := by
  have hl : k < (rv logN r n).length := by simp only [rv, List.length_map, List.length_take, length_ratesOf]; omega
  rw [Runtime.WBufW.get h hl hb]
  simp [rv, ratesOf]

/-- The size and rate admissible, wherever `whir_queries` answered. -/
theorem adm {env : Env} {logN r : Nat} {qp ql : Word} (h : DeriveConfigT.QueriesOk env logN r qp ql) :
    16 ≤ logN ∧ logN ≤ 30 ∧ 1 ≤ r ∧ r ≤ 4 := by
  obtain ⟨qs, hq, -, -⟩ := h
  exact (of_queries hq).2.2

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {top : Word} {fs rs : List Word} {M M' : MachineState}

/-- `Cts` in a memory keeping the four header words and both buffers. -/
theorem Cts.keep (h : Cts top fs rs M)
    (e1 : M'.getMem (top + 18446744073709551424#64) = M.getMem (top + 18446744073709551424#64))
    (e2 : M'.getMem (top + 18446744073709551432#64) = M.getMem (top + 18446744073709551432#64))
    (e3 : M'.getMem (top + 18446744073709551448#64) = M.getMem (top + 18446744073709551448#64))
    (e4 : M'.getMem (top + 18446744073709551456#64) = M.getMem (top + 18446744073709551456#64))
    (kf : Keeps M M' (M.getMem (top + 18446744073709551432#64)) (8 * fs.length))
    (kr : Keeps M M' (M.getMem (top + 18446744073709551456#64)) (8 * rs.length)) : Cts top fs rs M' := by
  obtain ⟨hf, hr, ha⟩ := h
  exact ⟨by rw [e2]; exact hf.keep kf, by rw [e4]; exact hr.keep kr, by rw [e1, e2, e3, e4]; exact ha⟩

/-- **`Cts` across a store into the stack** outside the four header words, both buffers below the heap's end. -/
theorem Cts.stk (h : Cts top fs rs M) {a v : Word} (ha : env.stackLimit.toNat ≤ a.toNat)
    (h1 : top + 18446744073709551424#64 ≠ a) (h2 : top + 18446744073709551432#64 ≠ a)
    (h3 : top + 18446744073709551448#64 ≠ a) (h4 : top + 18446744073709551456#64 ≠ a)
    (bf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * fs.length ≤ env.heapEnd.toNat)
    (br : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * rs.length ≤ env.heapEnd.toNat) :
    Cts top fs rs (M.setMem a v) := by
  have hlay := env.layout
  exact h.keep (MachineState.getMem_setMem_ne h1) (MachineState.getMem_setMem_ne h2)
    (MachineState.getMem_setMem_ne h3) (MachineState.getMem_setMem_ne h4)
    (Keeps.setMem fun hc => by unfold InRange at hc; omega) (Keeps.setMem fun hc => by unfold InRange at hc; omega)

/-- **A push onto `folds`**: a store just past its words, within its capacity, below the heap's end. -/
theorem Cts.push_f (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {b : Word} (v : Word)
    (hb : b.toNat = (M.getMem (top + 18446744073709551432#64)).toNat + 8 * fs.length)
    (hlt : fs.length < (M.getMem (top + 18446744073709551424#64)).toNat)
    (bf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
      env.heapEnd.toNat)
    (hrl : rs.length ≤ (M.getMem (top + 18446744073709551448#64)).toNat) :
    Cts top (fs ++ [v]) rs (M.setMem b v) := by
  have hlay := env.layout
  have ne : ∀ c : Word, env.stackLimit.toNat ≤ (top + c).toNat → (M.setMem b v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne fun e => by rw [e] at hc; omega
  obtain ⟨hf, hr, ha⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [ne _ (by tn)]; exact Runtime.WBufW.push hf v hb (by omega)
  · rw [ne _ (by tn)]
    exact hr.keep (Keeps.setMem fun hc => by unfold InRange at hc; omega)
  · rw [ne _ (by tn), ne _ (by tn), ne _ (by tn), ne _ (by tn)]; exact ha

/-- **A push onto `log_inv_rates`**: a store just past its words, within its capacity, below the heap's end. -/
theorem Cts.push_r (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {b : Word} (v : Word)
    (hb : b.toNat = (M.getMem (top + 18446744073709551456#64)).toNat + 8 * rs.length)
    (hlt : rs.length < (M.getMem (top + 18446744073709551448#64)).toNat)
    (br : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
      env.heapEnd.toNat)
    (hfl : fs.length ≤ (M.getMem (top + 18446744073709551424#64)).toNat) :
    Cts top fs (rs ++ [v]) (M.setMem b v) := by
  have hlay := env.layout
  have ne : ∀ c : Word, env.stackLimit.toNat ≤ (top + c).toNat → (M.setMem b v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne fun e => by rw [e] at hc; omega
  obtain ⟨hf, hr, ha⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [ne _ (by tn)]
    exact hf.keep (Keeps.setMem fun hc => by unfold InRange at hc; omega)
  · rw [ne _ (by tn)]; exact Runtime.WBufW.push hr v hb (by omega)
  · rw [ne _ (by tn), ne _ (by tn), ne _ (by tn), ne _ (by tn)]; exact ha

/-- A header's buffer below `NEXT`, over its capacity, when it holds an element. -/
theorem _root_.Rv64mc.Proof.Whir.DeriveConfigT.Hd.live {m : MachineState} {ac ap al : Word} {n : Nat}
    (h : DeriveConfigT.Hd env m ac ap al n M) (hn : 0 < n) :
    (M.getMem ap).toNat + 8 * (M.getMem ac).toNat ≤ (env.next M).toNat := by
  obtain ⟨hb, -, -, hnc, -⟩ := h
  obtain ⟨-, hl, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hl; omega

/-- **A push onto `log_inv_rates`, then a store into the frame** (its length's slot). -/
theorem Cts.push_r_stk (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {b a w : Word}
    (v : Word) (hb : b.toNat = (M.getMem (top + 18446744073709551456#64)).toNat + 8 * rs.length)
    (hlt : rs.length < (M.getMem (top + 18446744073709551448#64)).toNat)
    (br : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
      env.heapEnd.toNat)
    (hfl : fs.length ≤ (M.getMem (top + 18446744073709551424#64)).toNat)
    (bf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
      env.heapEnd.toNat)
    (ha : env.stackLimit.toNat ≤ a.toNat)
    (h1 : top + 18446744073709551424#64 ≠ a) (h2 : top + 18446744073709551432#64 ≠ a)
    (h3 : top + 18446744073709551448#64 ≠ a) (h4 : top + 18446744073709551456#64 ≠ a) :
    Cts top fs (rs ++ [v]) ((M.setMem b v).setMem a w) := by
  have hlay := env.layout
  have ne : ∀ c : Word, env.stackLimit.toNat ≤ (top + c).toNat → (M.setMem b v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne fun e => by rw [e] at hc; omega
  refine (h.push_r hlim v hb hlt br hfl).stk ha h1 h2 h3 h4 ?_ ?_
  · rw [ne _ (by tn)]; omega
  · rw [ne _ (by tn)]; simp only [List.length_append, List.length_singleton]; omega

/-- **A push onto `folds`, then a store into the frame** (its length's slot). -/
theorem Cts.push_f_stk (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {b a w : Word}
    (v : Word) (hb : b.toNat = (M.getMem (top + 18446744073709551432#64)).toNat + 8 * fs.length)
    (hlt : fs.length < (M.getMem (top + 18446744073709551424#64)).toNat)
    (bf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
      env.heapEnd.toNat)
    (hrl : rs.length ≤ (M.getMem (top + 18446744073709551448#64)).toNat)
    (br : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
      env.heapEnd.toNat)
    (ha : env.stackLimit.toNat ≤ a.toNat)
    (h1 : top + 18446744073709551424#64 ≠ a) (h2 : top + 18446744073709551432#64 ≠ a)
    (h3 : top + 18446744073709551448#64 ≠ a) (h4 : top + 18446744073709551456#64 ≠ a) :
    Cts top (fs ++ [v]) rs ((M.setMem b v).setMem a w) := by
  have hlay := env.layout
  have ne : ∀ c : Word, env.stackLimit.toNat ≤ (top + c).toNat → (M.setMem b v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne fun e => by rw [e] at hc; omega
  refine (h.push_f hlim v hb hlt bf hrl).stk ha h1 h2 h3 h4 ?_ ?_
  · rw [ne _ (by tn)]; simp only [List.length_append, List.length_singleton]; omega
  · rw [ne _ (by tn)]; omega

/-- **A store into the frame** (`folds`' length's slot), **then a push onto `folds`**. -/
theorem Cts.stk_push_f (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {b a w : Word}
    (v : Word) (hb : b.toNat = (M.getMem (top + 18446744073709551432#64)).toNat + 8 * fs.length)
    (hlt : fs.length < (M.getMem (top + 18446744073709551424#64)).toNat)
    (bf : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
      env.heapEnd.toNat)
    (hrl : rs.length ≤ (M.getMem (top + 18446744073709551448#64)).toNat)
    (br : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
      env.heapEnd.toNat)
    (ha : env.stackLimit.toNat ≤ a.toNat)
    (h1 : top + 18446744073709551424#64 ≠ a) (h2 : top + 18446744073709551432#64 ≠ a)
    (h3 : top + 18446744073709551448#64 ≠ a) (h4 : top + 18446744073709551456#64 ≠ a) :
    Cts top (fs ++ [v]) rs ((M.setMem a w).setMem b v) := by
  have hlay := env.layout
  have e1 := MachineState.getMem_setMem_ne (s := M) (v := w) h1
  have e2 := MachineState.getMem_setMem_ne (s := M) (v := w) h2
  have e3 := MachineState.getMem_setMem_ne (s := M) (v := w) h3
  have e4 := MachineState.getMem_setMem_ne (s := M) (v := w) h4
  have hs := h.stk (v := w) ha h1 h2 h3 h4 (by omega) (by omega)
  refine hs.push_f hlim v (by rw [e2]; exact hb) (by rw [e1]; exact hlt) (by rw [e1, e2]; exact bf)
    (by rw [e3]; exact hrl)

/-- **`Cts` across `grow_one` of `log_inv_rates`** (header at `top - 168`): its words moved to the new buffer, which is
    fresh, so apart from `folds`', which the call keeps. -/
theorem Cts.grow_r (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {r : Reg → Word}
    (hr10 : r .x10 = top + 18446744073709551448#64)
    (hf : env.Frame (top + 18446744073709551424#64) (GrowOut r M) M M')
    (hg : Grown env M M' (top + 18446744073709551448#64)
      ((M.getMem (rvCapAt (top + 18446744073709551448#64))).toNat + 1) 8)
    (hb : BufT env M (M.getMem (top + 18446744073709551448#64)) (M.getMem (top + 18446744073709551456#64)) 8)
    (hb' : BufT env M' (M'.getMem (top + 18446744073709551448#64)) (M'.getMem (top + 18446744073709551456#64)) 8)
    (hrl : rs.length ≤ (M.getMem (top + 18446744073709551448#64)).toNat)
    (hfl : fs.length ≤ (M.getMem (top + 18446744073709551424#64)).toNat)
    (hfv : (M.getMem (top + 18446744073709551432#64)).toNat + 8 * (M.getMem (top + 18446744073709551424#64)).toNat ≤
      (env.next M).toNat) :
    Cts top fs rs M' := by
  have hlay := env.layout
  have hnx := hf.1
  have hnx' := hf.2.1
  obtain ⟨c1, p1⟩ := DeriveConfigT.hdr_r top
  have ho : ∀ b, GrowOut r M b → b = top + 18446744073709551448#64 ∨ b = top + 18446744073709551456#64 := by
    intro b hb; simp only [GrowOut, hr10, c1, p1] at hb; exact hb
  have hk : ∀ c : Word, top.toNat - 192 ≤ (top + c).toNat → c ≠ 18446744073709551448#64 →
      c ≠ 18446744073709551456#64 → M'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 =>
    hf.getMem_above (by tn) (by rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn]; omega)
      fun hb => by
        rcases ho _ hb with e | e
        · exact h2 ((BitVec.add_right_inj top).1 e)
        · exact h3 ((BitVec.add_right_inj top).1 e)
  obtain ⟨hfw, hrw, -⟩ := h
  rw [← c1, ← p1] at hb hb'
  rw [← c1] at hrl
  rw [← p1] at hrw
  refine ⟨?_, ?_, ?_⟩
  · rw [hk _ (by tn) (by decide) (by decide)]
    exact hfw.keep (hf.keeps_live (by omega) (by unfold Env.Live; omega) fun b hb' hb => by
      rcases ho _ hb with e | e <;> (rw [e] at hb'; unfold InRange at hb'; have := (by tn :
        (top + 18446744073709551448#64).toNat = top.toNat - 168); have := (by tn :
        (top + 18446744073709551456#64).toNat = top.toNat - 160); omega))
  · rw [← p1]; exact Runtime.WBufW.of_grown hrw hrl hb hb' hg
  · left
    rw [hk _ (by tn) (by decide) (by decide), hk _ (by tn) (by decide) (by decide)]
    have := hg.2.1.1
    rw [p1] at this
    omega

/-- **`Cts` across `grow_one` of `folds`** (header at `top - 192`): its words moved to the new buffer, which is fresh,
    so apart from `log_inv_rates`', which the call keeps. -/
theorem Cts.grow_f (h : Cts top fs rs M) (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) {r : Reg → Word}
    (hr10 : r .x10 = top + 18446744073709551424#64)
    (hf : env.Frame (top + 18446744073709551424#64) (GrowOut r M) M M')
    (hg : Grown env M M' (top + 18446744073709551424#64)
      ((M.getMem (rvCapAt (top + 18446744073709551424#64))).toNat + 1) 8)
    (hb : BufT env M (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 8)
    (hb' : BufT env M' (M'.getMem (top + 18446744073709551424#64)) (M'.getMem (top + 18446744073709551432#64)) 8)
    (hfl : fs.length ≤ (M.getMem (top + 18446744073709551424#64)).toNat)
    (hrl : rs.length ≤ (M.getMem (top + 18446744073709551448#64)).toNat)
    (hrv : (M.getMem (top + 18446744073709551456#64)).toNat + 8 * (M.getMem (top + 18446744073709551448#64)).toNat ≤
      (env.next M).toNat) :
    Cts top fs rs M' := by
  have hlay := env.layout
  have hnx := hf.1
  have hnx' := hf.2.1
  obtain ⟨c1, p1⟩ := DeriveConfigT.hdr_f top
  have ho : ∀ b, GrowOut r M b → b = top + 18446744073709551424#64 ∨ b = top + 18446744073709551432#64 := by
    intro b hb; simp only [GrowOut, hr10, c1, p1] at hb; exact hb
  have hk : ∀ c : Word, top.toNat - 192 ≤ (top + c).toNat → c ≠ 18446744073709551424#64 →
      c ≠ 18446744073709551432#64 → M'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 =>
    hf.getMem_above (by tn) (by rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn]; omega)
      fun hb => by
        rcases ho _ hb with e | e
        · exact h2 ((BitVec.add_right_inj top).1 e)
        · exact h3 ((BitVec.add_right_inj top).1 e)
  obtain ⟨hfw, hrw, -⟩ := h
  rw [← c1, ← p1] at hb hb'
  rw [← c1] at hfl
  rw [← p1] at hfw
  refine ⟨?_, ?_, ?_⟩
  · rw [← p1]; exact Runtime.WBufW.of_grown hfw hfl hb hb' hg
  · rw [hk _ (by tn) (by decide) (by decide)]
    exact hrw.keep (hf.keeps_live (by omega) (by unfold Env.Live; omega) fun b hb' hb => by
      rcases ho _ hb with e | e <;> (rw [e] at hb'; unfold InRange at hb'; have := (by tn :
        (top + 18446744073709551424#64).toNat = top.toNat - 192); have := (by tn :
        (top + 18446744073709551432#64).toNat = top.toNat - 184); omega))
  · right
    rw [hk _ (by tn) (by decide) (by decide), hk _ (by tn) (by decide) (by decide)]
    have := hg.2.1.1
    rw [p1] at this
    omega

end Rv64mc.Proof.Whir.DeriveConfigW
