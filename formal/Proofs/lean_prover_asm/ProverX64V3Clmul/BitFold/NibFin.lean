module

public import ProverX64V3Clmul.BitFold.NibEdge

/-!
# `BitFold::new`, x86v3clmul: a pass of the nibble loop

`nib_step`: from entry `e` of the nibble loop, the next entry in the chunk or the next chunk's
first, or, after the last, the return with `NewPost` (`nib_ret`). The vector's `grow_one` is never
called: the vector's length `e` stays below its capacity `24 n_chunks`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

theorem eq_beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem eq_beq_add {w : BitVec 64} {a b : Nat} (h : w.toNat + max a b ≤ 2 ^ 64) (ha : 0 < a)
    (hb : 0 < b) : (w + BitVec.ofNat 64 a == w + BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · simp only [e, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

/-- The words of the result after the bytes a leaf wrote. -/
theorem usize_of {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf x))) (hx : x.toNat = n) : UsizeAt d a n := by
  refine ⟨hx ▸ x.isLt, ?_⟩
  rw [wordBytes_eq]
  have : n.toUInt64.toBitVec = x := by
    subst hx
    apply BitVec.eq_of_toNat_eq
    simp
  rw [this]
  exact h

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {i : Nat}
    (h : σ.lookup i = none) : gOf σ env i = env.vars i := by
  simp [gOf, sv, h]
  rfl

omit [Host] in
theorem lookup_none_of {σ : List (Nat × Sym)} {i : Nat} (h : ∀ q ∈ σ, q.1 ≠ i) : σ.lookup i = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.lookup_cons, show (i == q.1) = false from by
      simpa using Ne.symm (h q List.mem_cons_self)]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

omit [Host] in
theorem eval_e1 [Kraken.Labels] (env : Env) : e1.eval env = env.vars 28 + BitVec.ofNat 64 1 := by
  show BinOp.apply .add .W64 (env.vars 28) (BitVec.ofNat 64 1) = _
  simp [BinOp.apply]

omit [Host] in
theorem eval_nibAt1 [Kraken.Labels] (env : Env) :
    nibAt1.eval env = env.vars 26 + BitVec.ofNat 64 (64 * ((env.vars 28).toNat + 1)) := by
  unfold nibAt1
  rw [eval_mkAdd64, eval_mkBin, eval_e1]
  show env.vars 26 + BinOp.apply .shl .W64 (env.vars 28 + BitVec.ofNat 64 1) (BitVec.ofNat 64 6) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 6) = 6 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

omit [Host] in
/-- The facts the loop's conditions read: `e` (ghost 28), `o = e % 24` (ghost 30), the chunk's end
and the weights' end, the vector's capacity. -/
theorem nib_conds [Kraken.Labels] {env : Env} {e jj nc : Nat} {w : BitVec 64}
    (hnc : nc < 129) (he : e < 24 * nc) (hjj : jj = e / 24)
    (hwnw : w.toNat + 192 * nc ≤ 2 ^ 64)
    (h28 : (env.vars 28).toNat = e) (h30 : env.vars 30 = BitVec.ofNat 64 (e % 24))
    (h32 : env.vars 32 = w + BitVec.ofNat 64 (192 * (jj + 1)))
    (h34 : env.vars 34 = BitVec.ofNat 64 (24 * nc))
    (h35 : env.vars 35 = w + BitVec.ofNat 64 (192 * nc)) :
    (SBool.cmp .eq .W64 (.var 28) (.var 34)).eval env = false ∧
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.lit 24)).eval env =
      decide (e % 24 = 23) ∧
    (SBool.cmp .eq .W64 (.var 32) (.var 35)).eval env = decide (jj + 1 = nc) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  refine ⟨?_, ?_, ?_⟩
  · rw [h34]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [h28, BitVec.toNat_ofNat] at this
    omega
  · rw [h30]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [eq_beq_ofNat (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  · rw [h32, h35, eq_beq_add (by omega) (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega

/-- **The return**: after the last entry, `NewPost`. -/
theorem nib_ret (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st (rtRel c.σ.own))
    (hm : Match (nib.envAt k g st.data) wNib.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (nib.envAt k g st.data)))
    (hlast : (g 28).toNat + 1 = 24 * c.nc) : Q c st' := by
  obtain ⟨hokR, hnR, -, -, -, -, -, -, hWR, -, -, hout⟩ := ok_nib
  have hP := hA.p
  have hN := nib_at (k := k) he hA
  have hnc := hP.rows.nc_lt
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := limR) hokR
  obtain ⟨⟨σ', hrt⟩, htabs, hnibs⟩ := nib_leaf he hA hm hnR (fun _ h => h) hWR
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  have hheap : ∀ a, Heapish c a → c.σ.own a ∨ scratch c.m0 c.n a ∨ InRange c.out outBytes a ∨
      (c.m0.dmem.get? a).isNone := fun a h => h.elim .inl fun h => .inr (.inr (.inr h))
  have hwords : ∀ o v, (o, v) ∈ outWords → BytesAt st'.data.dmem (c.out + BitVec.ofNat 64 o)
      ((List.range 8).map (Sym.byteOf (v.eval (nib.envAt k g st.data)))) := fun o v hov => by
    rw [← hN.h5]
    refine hm.bytesAt_write (sz := 56) rfl ?_ (hout _ hov)
    simp only [outWords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hov
    omega
  have g22 : (g 22).toNat = c.nc := by rw [hP.g22, BitVec.toNat_ofNat]; omega
  have w22 := hwords 0 (.var 22) (by simp [outWords])
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w22
  refine .inl ⟨h1, h2, hP.rows.1, hP.rows.2, σ', g 21, g 26,
    ⟨rtPost_saved h3 fun _ h => h, hrt.at'.1, hrt.at'.2.1, h4.mono fun q h => ?_, fun p hp => (hrt.own p hp).elim .inl fun h => .inr (.inl h),
      hrt.at'.2.2, hrt.threads⟩, hrt.handed (g 21, tabsLen c) (by simp), hrt.handed (g 26, nibsLen c) (by simp), hrt.live,
    usize_of w22 g22, usize_of (hwords 8 (.var 21) (by simp [outWords])) rfl,
    usize_of (hwords 16 (.var 22) (by simp [outWords])) g22,
    usize_of (hwords 24 (.var 34) (by simp [outWords]))
      (by show (g 34).toNat = _; rw [hP.g34, BitVec.toNat_ofNat]; simp only [Call.nc, Call.len] at *; omega),
    usize_of (hwords 32 (.var 26) (by simp [outWords])) rfl,
    usize_of (hwords 40 e1 (by simp [outWords]))
      (by rw [eval_e1, BitVec.toNat_add, BitVec.toNat_ofNat]; show ((g 28).toNat + _) % _ = _; simp only [Call.nc, Call.len] at *; omega),
    usize_of (hwords 48 (.var 22) (by simp [outWords])) g22, htabs, by rw [← hlast]; exact hnibs⟩
  rcases h with ⟨r, hr, b, sz, hb, ha1, ha2⟩ | h | h | h
  · simp only [nib, limR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have hframe : r = (0, 0, 6560) → c.σ.own q ∨ scratch c.m0 c.n q ∨ InRange c.out outBytes q ∨
        (c.m0.dmem.get? q).isNone := fun hr0 => by
      subst hr0
      rw [region0 hA rfl] at hb; cases hb
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [r3]; omega), r3]
      simp only at ha1 ha2
      omega
    have h6 : r = (6, 0, 64) → c.σ.own q ∨ scratch c.m0 c.n q ∨ InRange c.out outBytes q ∨
        (c.m0.dmem.get? q).isNone := fun hr6 => by
      subst hr6
      rw [hN.h6] at hb; cases hb
      obtain ⟨t, ht, rfl⟩ := addr_of_range (n := 64) ha1 (by simp only at ha2; omega)
      refine hheap _ ?_
      rw [addr_add]
      exact hN.hN _ (by simp only [nibsLen, entryBytes]; have := hN.e_lt; omega)
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hframe rfl
    · exact h6 rfl
    · exact hframe rfl
    · change (nib.regions g)[1]? = _ at hb
      rw [nib_regions] at hb; cases hb
      refine .inr (.inr (.inl ?_))
      rw [hN.h5] at ha1 ha2
      have := he.out_clean.1
      unfold NoWrap at this
      rw [inRange_iff this]
      simp only at ha1 ha2
      exact ⟨by omega, by simp only [outBytes]; omega⟩
    · exact h6 rfl
  · obtain ⟨t, ht, rfl⟩ := inRange_idx hN.hNnw h
    exact hheap _ (hN.hN t ht)
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      unfold InRange at h ⊢
      change (q - (rspOf c.m0 - BitVec.ofNat 64 c.n)).toNat < c.n
      have : c.S ≤ c.n := by simp only [Call.n, newStack]; omega
      omega
  · exact .inr (.inr (.inr h))

/-- **A pass of the nibble loop.** -/
theorem nib_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hn c) nib (Pn c) g st (rtRel c.σ.own)) : Goal k c 7 g st := by
  obtain ⟨hokR, hnR, hokJ, hcvJ, hnJ, hokO, hcvO, hnO, hWR, hWJ, hWO, hout⟩ := ok_nib
  have hP := hA.p
  have hN := nib_at (k := k) he hA
  have hnc := hP.rows.nc_lt
  have hlen := hP.rows.1
  have hwnw : c.w.toNat + 192 * c.nc ≤ 2 ^ 64 := by
    have := he.w_clean.1; unfold NoWrap at this; omega
  set e := (g 28).toNat with he_def
  have hel := hN.e_lt
  have hconds := nib_conds (env := nib.envAt k g st.data) (e := e) (jj := e / 24) (w := c.w)
    hnc hel rfl hwnw rfl hN.h30 hP.g32 hP.g34 hP.g35
  obtain ⟨c28, c30, c32⟩ := hconds
  refine At2.walk hp hA wNib ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have ho : e % 24 = 23 := by have := hc.2.1; dsimp only at this; rw [c30] at this; simpa using this
    have hj : e / 24 + 1 = c.nc := by have := hc.1; dsimp only at this; rw [c32] at this; simpa using this
    exact .done _ (.inl (nib_ret he hA hm hpc (by omega)))
  · -- the next chunk's first entry
    have ho : e % 24 = 23 := by have := hc.2.1; dsimp only at this; rw [c30] at this; simpa using this
    have hj : e / 24 + 1 ≠ c.nc := by have := hc.1; dsimp only at this; rw [c32] at this; simpa using this
    have he1 : e + 1 < 24 * c.nc := by omega
    have hdiv : (e + 1) / 24 = e / 24 + 1 := by omega
    have hg : ∀ i, i ∉ [24, 28, 29, 30, 32] → gOf σNj (nib.envAt k g st.data) i = g i :=
      fun i hi => gOf_none (lookup_none_of fun q hq h => hi (by
        simp only [σNj, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [← h]))
    have g28 : (gOf σNj (nib.envAt k g st.data) 28).toNat = e + 1 := by
      show (e1.eval _).toNat = _
      rw [eval_e1, BitVec.toNat_add, BitVec.toNat_ofNat]
      show ((g 28).toNat + 1 % 2 ^ 64) % 2 ^ 64 = _
      omega
    obtain ⟨hnext, hμ⟩ := nib_next he hA hm hpc (σ := σNj) (p := 5) (le_refl _) hokJ hcvJ hnJ hWJ hg
      he1 g28 (by show nibAt1.eval _ = _; rw [eval_nibAt1]; rfl) (by show (0 : Nat) = _; omega)
      (by show g 32 = _; rw [hP.g32, hdiv])
      (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 32) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hP.g32, hdiv, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2)
    exact .done _ (.inr ⟨7, _, hnext, hμ⟩)
  · -- the next entry of the chunk
    have ho : e % 24 ≠ 23 := by have := hc.1; dsimp only at this; rw [c30] at this; simpa using this
    have he1 : e + 1 < 24 * c.nc := by omega
    have hdiv : (e + 1) / 24 = e / 24 := by omega
    have hg : ∀ i, i ∉ [24, 28, 29, 30, 32] → gOf σNo (nib.envAt k g st.data) i = g i :=
      fun i hi => gOf_none (lookup_none_of fun q hq h => hi (by
        simp only [σNo, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [← h]))
    have g28 : (gOf σNo (nib.envAt k g st.data) 28).toNat = e + 1 := by
      show (e1.eval _).toNat = _
      rw [eval_e1, BitVec.toNat_add, BitVec.toNat_ofNat]
      show ((g 28).toNat + 1 % 2 ^ 64) % 2 ^ 64 = _
      omega
    have h30 := hN.h30
    obtain ⟨hnext, hμ⟩ := nib_next he hA hm hpc (σ := σNo) (p := 6) (by decide) hokO hcvO hnO hWO hg
      he1 g28 (by show nibAt1.eval _ = _; rw [eval_nibAt1]; rfl)
      (by
        show (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, h30]
        omega)
      (by
        rw [gOf_none (lookup_none_of fun q hq h => by
          simp only [σNo, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at h)]
        show g 24 = _; rw [hP.g24, hdiv])
      (by
        rw [gOf_none (lookup_none_of fun q hq h => by
          simp only [σNo, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at h)]
        show g 32 = _; rw [hP.g32, hdiv])
    exact .done _ (.inr ⟨7, _, hnext, hμ⟩)
  · -- `grow_one`: the length is below the capacity
    exfalso
    have := hc.1
    dsimp only at this
    rw [show (SBool.not (SBool.cmp .eq .W64 (.var 28) (.var 34))).eval (nib.envAt k g st.data) =
      !(SBool.cmp .eq .W64 (.var 28) (.var 34)).eval (nib.envAt k g st.data) from rfl, c28] at this
    exact absurd this (by decide)

end

end ProverX64V3Clmul.BitFold
