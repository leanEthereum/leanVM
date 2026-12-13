/-
  Guest.CoreMode.Fn.verify_sub.Sound

  `verify_sub`'s own routing facts and families, sound (`CoreMode/FnReg.lean`): its exponent family.
-/

module

import Guest.EndExecCoreRes
import Guest.CoreMode.Fn.verify_sub.ResVs
public import Guest.CoreMode.Fn.verify_sub.Fam
import Guest.ValRef
import Guest.Data.ValNames.verify_sub
public import Guest.Data.NameStrings
public import Guest.EndExecCoreFn
import Guest.CoreMode.Fam.ResF
import Guest.EndExecW
import Guest.CoreMode.CoreLink
import Guest.CoreMode.HeapCRun
import Guest.Functions.VerifySub.Body
import Guest.Functions.Sig.Decide
import Clean.Circuit.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide.Normalize.Prop

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.CoreMode (CFun CRes CIdx ResF LtF rep_of capE resFam idxC baseC vw csSub)

public section

/-- `verify_sub`'s exponents by value, from its values (`vs_valsI`). -/
def vsE (hs : List ℕ) (lm d n sl : ℕ) (v : ℕ) : ℕ :=
  if v = val% «verify_sub» "kb[2]" then hs.getD 0 0 else if v = val% «verify_sub» "kb[3]" then hs.getD 1 0
  else if v = val% «verify_sub» "kb[4]" then hs.getD 2 0 else if v = val% «verify_sub» "kb[5]" then hs.getD 3 0
  else if v = val% «verify_sub» "kb[6]" then hs.getD 4 0 else if v = val% «verify_sub» "kb[7]" then hs.getD 5 0
  else if v = val% «verify_sub» "tau_keccak_g" then hs.getD 5 0 else if v = val% «verify_sub» "g_bus_mu" then d
  else if v = val% «verify_sub» "g_zc_n" then n else if v = val% «verify_sub» "gmv" then sl
  else if v = val% «verify_sub» "size_sel" then sl - 20 else lm - 1

/-- **`verify_sub`'s exponents** (`vsPows`, `vsLes`): each listed value `g^(E v)` within its bounds, the orders, the
cursors. The memory's log less one, `s17#2`, is `g_log_mem = g^lm` (`dims_g[0]`) over the constant `g`. -/
theorem vs_exps {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node fn_idx% «verify_sub» σ bufs kids)
    (hall : ∀ a ∈ Res.topAtoms (fn% «verify_sub»).body, a.Holds r.img.read σ) :
    ∃ E : ℕ → ℕ, (∀ v lo hi, (v, lo, hi) ∈ CoreMode.vsPows → lo ≤ E v ∧ E v ≤ hi ∧
        σ (V.n v) = Common.Parameters.gen ^ E v) ∧
      (∀ x y c, (x, y, c) ∈ CoreMode.vsLes → E x ≤ E y + c) ∧
      ∃ gK, (∀ x ∈ CoreMode.vsCurs, ∃ gX ≤ gK, σ (V.n x) = σ (.n (val% «verify_sub» "stream")) * Common.Parameters.gen ^ gX) ∧
        gK + 208 ≤ 8192 := by
  obtain ⟨W⟩ := vs_valsI hr hI ht
  have hroom := W.hroom
  have hsL := W.hsL
  -- the dims' words, read at `dims_g`'s cells by the top-level loads
  have hld : ∀ v t, Atom.load (.n v) (.n (val% «verify_sub» "dims_g")) (t + 1) ∈ Res.topAtoms (fn% «verify_sub»).body → t < 6 →
      σ (.n v) = Common.Parameters.gen ^ W.hs.getD t 0 := by
    intro v t hm ht6
    have hx : (Atom.load (.n v) (.n (val% «verify_sub» "dims_g")) (t + 1)).Holds r.img.read σ := hall _ hm
    have hy : LoadHolds r.img.read (σ (.n (val% «verify_sub» "dims_g"))) (t + 1)
        ((Common.Parameters.gen ^ W.lm :: W.hs.map (Common.Parameters.gen ^ ·))[t + 1]'(by simp [W.hsL]; omega)) :=
      W.hdims (t + 1) (by simp [W.hsL]; omega)
    have := loadHolds_det hx hy
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < W.hs.length by rw [W.hsL]; omega)]
  have hm : ([(val% «verify_sub» "kb[2]", 0), (val% «verify_sub» "kb[3]", 1), (val% «verify_sub» "kb[4]", 2), (val% «verify_sub» "kb[5]", 3), (val% «verify_sub» "kb[6]", 4),
      (val% «verify_sub» "kb[7]", 5), (val% «verify_sub» "tau_keccak_g", 5)] : List (ℕ × ℕ)).all
      (fun p ↦ (Res.topAtoms (fn% «verify_sub»).body).contains (Atom.load (.n p.1) (.n (val% «verify_sub» "dims_g")) (p.2 + 1))) = true := by
    decide +kernel
  have hm' : ∀ v t, (v, t) ∈ ([(val% «verify_sub» "kb[2]", 0), (val% «verify_sub» "kb[3]", 1), (val% «verify_sub» "kb[4]", 2), (val% «verify_sub» "kb[5]", 3), (val% «verify_sub» "kb[6]", 4),
      (val% «verify_sub» "kb[7]", 5), (val% «verify_sub» "tau_keccak_g", 5)] : List (ℕ × ℕ)) →
      t < 6 → σ (.n v) = Common.Parameters.gen ^ W.hs.getD t 0 := fun v t hvt ht6 ↦
    hld v t (List.contains_iff_mem.mp (List.all_eq_true.mp hm (v, t) hvt)) ht6
  -- `g_log_mem = s17#2·g`, `g_log_mem = dims_g[0] = g^lm`
  have hs17 : σ (.n (val% «verify_sub» "s17#2")) = Common.Parameters.gen ^ (W.lm - 1) := by
    have ha : ([Atom.load (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "dims_g")) 0,
        Atom.mul (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "s17#2")) (.n (val% «verify_sub» "s17#1")),
        Atom.const (.n (val% «verify_sub» "s17#1")) (word 2 0)] : List Atom).all
        (fun a ↦ (Res.topAtoms (fn% «verify_sub»).body).contains a) = true := by
      decide +kernel
    have hat : ∀ a ∈ ([Atom.load (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "dims_g")) 0,
        Atom.mul (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "s17#2")) (.n (val% «verify_sub» "s17#1")),
        Atom.const (.n (val% «verify_sub» "s17#1")) (word 2 0)] : List Atom), a.Holds r.img.read σ :=
      fun a h ↦ hall a (List.contains_iff_mem.mp (List.all_eq_true.mp ha a h))
    have hx : (Atom.load (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "dims_g")) 0).Holds r.img.read σ :=
      hat _ List.mem_cons_self
    have hmul : σ (.n (val% «verify_sub» "g_log_mem")) =
        σ (.n (val% «verify_sub» "s17#2")) * σ (.n (val% «verify_sub» "s17#1")) :=
      hat (.mul (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "s17#2")) (.n (val% «verify_sub» "s17#1")))
        (by simp)
    have hg : σ (.n (val% «verify_sub» "s17#1")) = word 2 0 :=
      hat (.const (.n (val% «verify_sub» "s17#1")) (word 2 0)) (by simp)
    have hy : LoadHolds r.img.read (σ (.n (val% «verify_sub» "dims_g"))) 0 (Common.Parameters.gen ^ W.lm) :=
      W.hdims 0 (by simp)
    rw [loadHolds_det hx hy, hg, Functions.word_gen] at hmul
    have hlm : Common.Parameters.gen ^ W.lm = Common.Parameters.gen ^ (W.lm - 1) * Common.Parameters.gen := by
      rw [← pow_succ]; congr 1; have := W.hlm1; omega
    exact mul_right_cancel₀ Value.gen_ne_zero (hmul.symm.trans hlm)
  have h31 : ∀ t < 6, W.hs.getD t 0 < 31 := fun t ht ↦
    W.hs31 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  refine ⟨vsE W.hs W.lm W.d W.n W.sl, fun v lo hi hv ↦ ?_, fun x y c hl ↦ ?_, W.gK, fun x hx ↦ ?_, hroom⟩
  · simp only [CoreMode.vsPows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact ⟨Nat.zero_le _, by have := h31 0 (by omega); show W.hs.getD 0 0 ≤ 30; omega,
        hm' (val% «verify_sub» "kb[2]") 0 (by simp) (by omega)⟩
    · exact ⟨Nat.zero_le _, by have := h31 1 (by omega); show W.hs.getD 1 0 ≤ 30; omega,
        hm' (val% «verify_sub» "kb[3]") 1 (by simp) (by omega)⟩
    · exact ⟨Nat.zero_le _, by have := h31 2 (by omega); show W.hs.getD 2 0 ≤ 30; omega,
        hm' (val% «verify_sub» "kb[4]") 2 (by simp) (by omega)⟩
    · exact ⟨Nat.zero_le _, by have := h31 3 (by omega); show W.hs.getD 3 0 ≤ 30; omega,
        hm' (val% «verify_sub» "kb[5]") 3 (by simp) (by omega)⟩
    · exact ⟨Nat.zero_le _, by have := h31 4 (by omega); show W.hs.getD 4 0 ≤ 30; omega,
        hm' (val% «verify_sub» "kb[6]") 4 (by simp) (by omega)⟩
    · exact ⟨W.hτ9, W.hτ24, hm' (val% «verify_sub» "kb[7]") 5 (by simp) (by omega)⟩
    · exact ⟨W.hτ9, W.hτ24, hm' (val% «verify_sub» "tau_keccak_g") 5 (by simp) (by omega)⟩
    · exact ⟨W.hd20, by have := W.hd34; show W.d ≤ 33; omega, W.hmu⟩
    · exact ⟨by have := W.hτ9; have := W.hτn; show 9 ≤ W.n; omega,
        by have := W.hnd; have := W.hd34; show W.n ≤ 33; omega, W.hzc⟩
    · exact ⟨W.hsl20, W.hsl30, W.hgmv⟩
    · exact ⟨Nat.zero_le _, by have := W.hsl30; show W.sl - 20 ≤ 10; omega, W.hsize⟩
    · exact ⟨Nat.zero_le _, by have := W.hlm30; show W.lm - 1 ≤ 29; omega, hs17⟩
  · simp only [CoreMode.vsLes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show W.hs.getD 5 0 ≤ W.n + 0; have := W.hτn; omega
    · show W.hs.getD 5 0 ≤ W.n + 0; have := W.hτn; omega
    · show W.sl ≤ W.sl - 20 + 20; have := W.hsl20; omega
  · simp only [CoreMode.vsCurs, List.mem_cons, List.not_mem_nil, or_false] at hx
    have := W.hGT; have := W.hTK
    rcases hx with rfl | rfl | rfl
    · exact ⟨W.gG, by omega, W.hc2⟩
    · exact ⟨W.gT, by omega, W.hc3⟩
    · exact ⟨W.gK, le_rfl, W.hc4⟩

/-- `verify_sub`'s index as its value times `g^c` (`vsBase`): its word's exponent plus `c`. -/
theorem vsBase_rep {σ : Val} (hM : σ (.n (val% «verify_sub» "size_sel")) = σ (.n (val% «verify_sub» "gmv")) * σ (.n (val% «verify_sub» "size_sel~0"))) {i : CIdx} {x c : ℕ}
    (h : CoreMode.vsBase i = some (x, c)) {e : ℕ} (hσ : σ (V.n x) = Common.Parameters.gen ^ e) (hc : e + c < capE) :
    CoreMode.rep ((idxC i).valW (vw σ)) = some (e + c) := by
  cases i with
  | num n => simp [CoreMode.vsBase] at h
  | val v =>
    simp only [CoreMode.vsBase, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact rep_val_gen hσ (by omega)
  | mono m =>
    obtain ⟨cb, o⟩ := m
    simp only [CoreMode.vsBase] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact rep_mono_gen hσ hc
    · rename_i a b
      obtain ⟨x', hx', hxe⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      have hm := CoreMode.lookup_memL hx'
      simp only [CoreMode.vsMuls, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
      have := rep_mono_gen (c := o) (x := val% «verify_sub» "size_sel") hσ hc
      simpa [idxC, CoreMode.CCell.valW, CoreMode.prodW, vw, hM, mul_assoc] using this
    · cases h

/-- **A run within the room past a cursor is in the stream** (`vsRoom`), at exponents `E` within `vsPows` and the
cursors `g^gX` past the stream's base, `gX ≤ gK`, `gK + 208 ≤ 8192`. -/
theorem vsRoom_sub {σ : Val} {E : ℕ → ℕ}
    (hP : ∀ v lo hi, (v, lo, hi) ∈ CoreMode.vsPows → lo ≤ E v ∧ E v ≤ hi ∧ σ (V.n v) = Common.Parameters.gen ^ E v)
    {gK : ℕ} (hC : ∀ x ∈ CoreMode.vsCurs, ∃ gX ≤ gK,
      σ (V.n x) = σ (.n (val% «verify_sub» "stream")) * Common.Parameters.gen ^ gX)
    (hroom : gK + 208 ≤ 8192) {q : CoreMode.CRun} {t : ℕ} (hq : CoreMode.vsRoom q = some t) (ht : t < 208) :
    (CRes.subR q ⟨⟨[(val% «verify_sub» "stream", 1)], 0⟩, 1, .num 0, .num 8192⟩).Holds σ := by
  obtain ⟨⟨bs, o⟩, S, lo, hi⟩ := q
  simp only [CoreMode.vsRoom, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
  obtain ⟨u, hu, H, hH, rfl⟩ := hq
  have h33 : ∀ p ∈ CoreMode.vsPows, p.2.2 ≤ 33 := by decide +kernel
  -- the base: the stream's, `g^(gX + c)` past it, `c ≤ u`
  have hbase : ∃ gX ≤ gK, ∃ c ≤ u,
      CoreMode.prodW (vw σ) bs = σ (.n (val% «verify_sub» "stream")) * Common.Parameters.gen ^ (gX + c) := by
    unfold CoreMode.vsExt at hu
    split at hu
    · rename_i x a
      split at hu
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
        obtain ⟨hx, rfl⟩ := hc
        cases hu
        obtain ⟨gX, hgX, hσ⟩ := hC x hx
        exact ⟨gX, hgX, 0, le_rfl, by simp [CoreMode.prodW, vw, hσ]⟩
      · cases hu
    · rename_i x a y e
      split at hu
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
        obtain ⟨hx, rfl⟩ := hc
        obtain ⟨⟨l, h⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
        obtain ⟨-, hEh, hσy⟩ := hP y l h (CoreMode.lookup_memL hl)
        obtain ⟨gX, hgX, hσ⟩ := hC x hx
        refine ⟨gX, hgX, e * E y, Nat.mul_le_mul_left _ hEh, ?_⟩
        simp only [CoreMode.prodW, vw, pow_one, mul_one, hσ, hσy, ← pow_mul, pow_add, mul_assoc, mul_comm (E y) e]
      · split at hu
        · rename_i _ hc
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
          obtain ⟨hy, rfl⟩ := hc
          obtain ⟨⟨l, h⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
          obtain ⟨-, hEh, hσx⟩ := hP x l h (CoreMode.lookup_memL hl)
          obtain ⟨gX, hgX, hσ⟩ := hC y hy
          refine ⟨gX, hgX, a * E x, Nat.mul_le_mul_left _ hEh, ?_⟩
          simp only [CoreMode.prodW, vw, pow_one, mul_one, hσ, hσx, ← pow_mul, pow_add, mul_comm (E x) a]
          ring
        · cases hu
    · cases hu
  -- the upper bound: at most `H`
  have htop : ∀ y, CoreMode.rep ((idxC hi).valW (vw σ)) = some y → y ≤ H := by
    intro y hy
    cases hi with
    | num h =>
      simp only [CoreMode.vsTop] at hH
      split at hH
      · rename_i hc
        simp only [Option.some.injEq] at hH
        subst hH
        rw [show idxC (.num h) = ⟨[], h⟩ from rfl, CoreMode.rep_const hc, Option.some.injEq] at hy
        omega
      · cases hH
    | val v =>
      simp only [CoreMode.vsTop] at hH
      obtain ⟨⟨l, h⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hH
      have hm := CoreMode.lookup_memL hl
      obtain ⟨-, hEh, hσv⟩ := hP v l h hm
      have h33' : h ≤ 33 := h33 _ hm
      have e1 : (idxC (.val v)).valW (vw σ) = ofK (addressOfIndex (E v)) := by
        simp only [idxC, CoreMode.valW_baseC, vw, hσv, Value.gen_pow_eq_ofK]
      rw [e1, CoreMode.rep_of (by unfold capE; omega), Option.some.injEq] at hy
      omega
    | mono c => simp [CoreMode.vsTop] at hH
  obtain ⟨gX, hgX, c, hcu, hpb⟩ := hbase
  intro x hx
  obtain ⟨ylo, yhi, j, -, hyhi, -, hj, rfl⟩ := hx
  have hjH : S * j ≤ S * (H - 1) := Nat.mul_le_mul_left _ (by have := htop _ hyhi; omega)
  refine (CoreMode.runSet_const (q := ⟨⟨[(val% «verify_sub» "stream", 1)], 0⟩, 1, .num 0, .num 8192⟩) rfl rfl
    (by norm_num) (by norm_num)).mpr ⟨gX + c + o + S * j, Nat.zero_le _, by omega, ?_⟩
  simp only [CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one, hpb, Value.gen_pow_eq_ofK, addressOfIndex, pow_zero, one_mul,
    pow_add, Common.Parameters.ofK_mul, show ofK (1 : Common.Parameters.K) = 1 from map_one (algebraMap Common.Parameters.K Common.Parameters.E),
    mul_assoc]

/-- **`verify_sub`'s exponent family holds** at an honest instance (`vsExp`). -/
theorem vsExp_inst {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) : ∀ x : CRes, CoreMode.vsExp fn x = true → x.Holds σ
  | .under gs r', h => fun _ ↦ vsExp_inst hr hI ht hf r' h
  | .lt a b, h => by
    simp only [CoreMode.vsExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hn, h⟩ := h
    have hf' : f = fn_idx% «verify_sub» := by rw [← Program.id_of_find? hf, hn]
    subst hf'
    obtain rfl : fn = fn% «verify_sub» := Option.some.inj (hf.symm.trans Functions.VerifySub.find_vs)
    obtain ⟨args, rets, fn', hf'', -, es, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
    obtain rfl : fn% «verify_sub» = fn' := Option.some.inj (Functions.VerifySub.find_vs.symm.trans hf'')
    have hall : ∀ a ∈ Res.topAtoms (fn% «verify_sub»).body, a.Holds r.img.read σ :=
      fun a ha ↦ hh _ (topAtoms_on_path hw ha)
    obtain ⟨E, hP, hL, -⟩ := vs_exps hr hI ht hall
    have hM : σ (.n (val% «verify_sub» "size_sel")) = σ (.n (val% «verify_sub» "gmv")) * σ (.n (val% «verify_sub» "size_sel~0")) :=
      hall (.mul (.n (val% «verify_sub» "size_sel")) (.n (val% «verify_sub» "gmv")) (.n (val% «verify_sub» "size_sel~0"))) (by decide +kernel)
    -- an index's exponent, within its bounds
    have hiv : ∀ i l h', CoreMode.vsIv i = some (l, h') → h' < capE → ∃ y, l ≤ y ∧ y ≤ h' ∧
        CoreMode.rep ((idxC i).valW (vw σ)) = some y ∧ ∀ x c, CoreMode.vsBase i = some (x, c) → y = E x + c := by
      intro i l h' hi hc
      cases i with
      | num n =>
        simp only [CoreMode.vsIv, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨_, le_rfl, le_rfl, CoreMode.rep_const hc, fun x c hb ↦ by simp [CoreMode.vsBase] at hb⟩
      | _ =>
        simp only [CoreMode.vsIv] at hi
        obtain ⟨⟨x, c⟩, hb, hp⟩ := Option.bind_eq_some_iff.mp hi
        obtain ⟨⟨lo, hi'⟩, hl, he⟩ := Option.map_eq_some_iff.mp hp
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨h1, h2, hσ⟩ := hP x lo hi' (CoreMode.lookup_memL hl)
        exact ⟨E x + c, by omega, by omega, vsBase_rep hM hb hσ (by omega),
          fun x' c' hb' ↦ by rw [hb] at hb'; cases hb'; rfl⟩
    simp only [CoreMode.vsLt] at h
    split at h
    · rename_i la ha lb hb hia hib
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨⟨hca, hcb⟩, h⟩ := h
      obtain ⟨ya, -, hya, hra, hea⟩ := hiv a _ _ hia hca
      obtain ⟨yb, hyb, -, hrb, heb⟩ := hiv b _ _ hib hcb
      refine ⟨ya, yb, hra, hrb, ?_⟩
      rcases h with h | h
      · omega
      · split at h
        · rename_i x ca y cb hba hbb
          obtain ⟨⟨lx, ly, lc⟩, hl, hle⟩ := List.any_eq_true.mp h
          simp only [decide_eq_true_eq] at hle
          obtain ⟨rfl, rfl, hlt⟩ := hle
          have := hL _ _ _ hl
          rw [hea _ _ hba, heb _ _ hbb]
          omega
        · cases h
    · cases h
  | .sub c q, h => by
    simp only [CoreMode.vsExp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, rfl⟩, hcx⟩, hco⟩ := h
    have hf' : f = fn_idx% «verify_sub» := by rw [← Program.id_of_find? hf, hn]
    subst hf'
    obtain rfl : fn = fn% «verify_sub» := Option.some.inj (hf.symm.trans Functions.VerifySub.find_vs)
    obtain ⟨args, rets, fn', hf'', -, es, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
    obtain rfl : fn% «verify_sub» = fn' := Option.some.inj (Functions.VerifySub.find_vs.symm.trans hf'')
    have hall : ∀ a ∈ Res.topAtoms (fn% «verify_sub»).body, a.Holds r.img.read σ :=
      fun a ha ↦ hh _ (topAtoms_on_path hw ha)
    obtain ⟨E, -, -, gK, hC, hroom⟩ := vs_exps hr hI ht hall
    obtain ⟨cb, k⟩ := c
    simp only at hcx hco
    split at hcx
    · rename_i x
      obtain ⟨gX, hgX, hσ⟩ := hC x (List.contains_iff_mem.mp hcx)
      refine (CoreMode.runSet_const (q := ⟨⟨[(val% «verify_sub» "stream", 1)], 0⟩, 1, .num 0, .num 8192⟩) rfl rfl (by norm_num)
        (by norm_num)).mpr ⟨gX + k, Nat.zero_le _, by omega, ?_⟩
      simp only [CoreMode.CCell.addrW, CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one, hσ,
        Value.gen_pow_eq_ofK, addressOfIndex, pow_zero, one_mul, pow_add, Common.Parameters.ofK_mul,
        show ofK (1 : Common.Parameters.K) = 1 from map_one (algebraMap Common.Parameters.K Common.Parameters.E), mul_one, mul_assoc]
    · cases hcx
  | .subR q rq, h => by
    simp only [CoreMode.vsExp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.any_eq_true] at h
    obtain ⟨⟨hn, rfl⟩, t, hq, ht208⟩ := h
    have hf' : f = fn_idx% «verify_sub» := by rw [← Program.id_of_find? hf, hn]
    subst hf'
    obtain rfl : fn = fn% «verify_sub» := Option.some.inj (hf.symm.trans Functions.VerifySub.find_vs)
    obtain ⟨args, rets, fn', hf'', -, es, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
    obtain rfl : fn% «verify_sub» = fn' := Option.some.inj (Functions.VerifySub.find_vs.symm.trans hf'')
    have hall : ∀ a ∈ Res.topAtoms (fn% «verify_sub»).body, a.Holds r.img.read σ :=
      fun a ha ↦ hh _ (topAtoms_on_path hw ha)
    obtain ⟨E, hP, -, gK, hC, hroom⟩ := vs_exps hr hI ht hall
    exact vsRoom_sub hP hC hroom hq ht208
  | .nz _, h | .subP _ _, h => by simp [CoreMode.vsExp] at h

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.CoreMode.Own.verify_sub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open Common.Parameters
open Common.Parameters (gen)

public section

/-- **Its family.** -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf x h ↦ vsExp_inst hr hI ht hf x h

end

end LeanVM.Guest.CoreMode.Own.verify_sub
