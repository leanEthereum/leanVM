module

public import ProverX64V3Clmul.Field.Inv.Frame

/-!
# `F64::inv`'s calls of `frobenius` (x86-64)

`call_next`: a walk's call leaf, `frobenius` on table `j` of `FROBENIUS` (`frobenius64_spec`),
reaches the cut after the call. Its precondition holds at the call: the callee's stack, the 88
bytes below the frame, is data memory (`InvPre`'s stack), and the table's bytes are the entry's
(`frob_kept`: no walk writes outside the frame, and the frame, the callee's stack and
`FROBENIUS` are apart). Its effects lie in the outer memory `Out`.

The addresses: the frame's base, ghost 17, is `rsp0 - 96` (`base17`); the callee's RSP is it.
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Calib.Frobenius (TableAt FrobeniusPre)
open ProverX64V3Clmul.Field.Frobenius
open ProverAsm.Runtime (addrOf)

public section

/-! ## Addresses -/

theorem toNat_add_of {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

theorem add_add_ofNat (a : BitVec 64) (n m : Nat) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 m = a + BitVec.ofNat 64 (n + m) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Bytes the same in a second memory are there too. -/
theorem BytesAt.of_same {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hs i hi).trans (h i hi)

/-- `FROBENIUS`'s bytes are data memory. -/
theorem frob_mapped {d : DataMem} {f : BitVec 64} (h : FrobeniusAt d f) :
    ∀ i < 6144, (d.get? (f + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hw := h (i / 2048) (by omega) ((i % 2048) / 8) (by omega) (i % 8)
    (by simp only [List.length_map, List.length_range]; omega)
  rw [add_add_ofNat, add_add_ofNat,
    show 2048 * (i / 2048) + (8 * (i % 2048 / 8) + i % 8) = i by omega] at hw
  rw [hw]
  rfl

/-- A table of `FROBENIUS` whose bytes another memory keeps. -/
theorem tableAt_of_same {d d' : DataMem} {f : BitVec 64} (h : FrobeniusAt d f) {j : Nat}
    (hj : j < 3)
    (hs : ∀ i < 6144, d'.get? (f + BitVec.ofNat 64 i) = d.get? (f + BitVec.ofNat 64 i)) :
    TableAt d' (f + BitVec.ofNat 64 (2048 * j)) (tableVec (frobeniusTable (sqCount j))) := by
  intro i hi
  refine BytesAt.of_same (h j hj i hi) fun t ht ↦ ?_
  simp only [List.length_map, List.length_range] at ht
  rw [add_add_ofNat, add_add_ofNat]
  exact hs _ (by omega)

variable [Host] {k : Nat} {m0 : MachineData} {x : BitVec 64}

omit [Host] in
/-- The regions of a cut with `invRs`. -/
theorem regions_inv {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 104), (g 18, 6144), (g 19, 16)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, invRs]

omit [Host] in
/-- The regions of a cut with `invRs`, at ghosts `g`. -/
theorem cutRegions_inv {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64} :
    c.regions g = [(g 17, 104), (g 18, 6144), (g 19, 16)] := by
  simp [Cut.regions, hrs, invRs]

omit [Host] in
/-- An address of the frame's range `lim0`. -/
theorem inLim0 {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {a : BitVec 64} (h : InLim (c.env g d ret) lim0 a) :
    (g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 96 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [regions_inv hrs] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The frame's base is `96` below the entry's RSP. -/
theorem base17 (hpre : InvPre m0) {g : Nat → BitVec 64}
    (h : g 17 + BitVec.ofNat 64 96 = rspOf m0) : (g 17).toNat = (rspOf m0).toNat - 96 := by
  obtain ⟨⟨hge, -⟩, -⟩ := hpre
  unfold invStack invFrame at hge
  rw [← h]
  bv_omega

theorem stackBelow184 (hpre : InvPre m0) :
    (stackBelow m0 invStack).toNat = (rspOf m0).toNat - 184 := by
  obtain ⟨⟨hge, -⟩, -⟩ := hpre
  unfold stackBelow invStack invFrame at *
  bv_omega

/-- The entry's stack and a static of `n` bytes at `a` the precondition puts apart from it. -/
theorem apart_stack (hpre : InvPre m0) {a : BitVec 64} {n : Nat}
    (h : Apart (stackBelow m0 invStack) (invStack + 8) a n) :
    a.toNat + n ≤ (rspOf m0).toNat - 184 ∨ (rspOf m0).toNat + 8 ≤ a.toNat := by
  have hs := stackBelow184 hpre
  obtain ⟨⟨hge, -⟩, -⟩ := hpre
  unfold Apart invStack invFrame at *
  omega

/-- `Layout` from the precondition. -/
theorem layout_of (hpre : InvPre m0) : Layout m0 := by
  obtain ⟨⟨hge, -⟩, h16, -, -, -, -, hs16, -⟩ := hpre
  exact ⟨h16, hge, hs16⟩

/-- **`FROBENIUS`'s bytes at a call** are the entry's: no walk writes outside the frame, the frame's
dirty range is in it, and the frame, the callee's stack and `FROBENIUS` are apart. -/
theorem frob_kept (hpre : InvPre m0) {A : Cut2} (hrs : A.rs = invRs)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m0 96 (Out m0) NoH A P g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hw : writesWithin S lim0 = true) :
    ∀ i < 6144, st1.data.dmem.get? (addrOf frobLabel + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf frobLabel + BitVec.ofNat 64 i) := by
  have h17 := base17 hpre hA.fixed.base
  have hsep := apart_stack hpre hpre.2.2.2.2.1
  have hnw := hpre.2.2.2.1
  have hfa := hpre.2.2.1
  have hge := hpre.1.1
  unfold NoWrap at hnw
  unfold invStack invFrame at hge
  intro i hi
  have ha : (addrOf frobLabel + BitVec.ofNat 64 i).toNat = (addrOf frobLabel).toNat + i :=
    toNat_add_of (by omega)
  have hnot : ¬InLim (A.envAt k g st.data) lim0 (addrOf frobLabel + BitVec.ofNat 64 i) :=
    fun h ↦ by have := inLim0 hrs h; omega
  rw [hm.sameOutside_within hA.wf hw _ hnot]
  refine hA.frame _ fun h ↦ ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, rest⟩ := h
    exact hnot ⟨q, by rw [hAd q hq]; exact List.mem_singleton_self _, rest⟩
  · exact h
  · unfold Out InRange at h
    have hr := (rspOf m0).isLt
    rw [BitVec.toNat_sub, ha] at h
    have : (rspOf m0 - BitVec.ofNat 64 184).toNat = (rspOf m0).toNat - 184 := by bv_omega
    rw [this] at h
    omega
  · have := frob_mapped hfa i hi
    simp only [Unm] at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    cases this

omit [Host] in
/-- A ghost below 20 after a call whose results are from 20 on. -/
theorem gC_low {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (20 ≤ q.1)) = true) {r : Nat}
    (hr : 20 ≤ r) {j : Nat} (hj : j < 20) [Kraken.Labels] {c : Cut} {g : Nat → BitVec 64}
    {d d2 : MachineData} {ret : BitVec 64} :
    gC σ [(.rax, r)] [] (c.env g d ret) d2 j = g j := by
  have hne : (r == j) = false := beq_false_of_ne (by omega)
  simp only [gC, List.find?_cons, hne, List.find?_nil]
  exact gOf_low hσ hj

/-- `frobAt j`'s value: table `j`'s address. -/
theorem eval_frobAt {env : Env} {j : Nat} (hj : j < 3) :
    (frobAt j).eval env = addrOf frobLabel + BitVec.ofNat 64 (2048 * j) := by
  match j, hj with
  | 0, _ => exact (BitVec.add_zero _).symm
  | 1, _ => simp [frobAt, Sym.eval, BinOp.apply, addrOf]
  | 2, _ => simp [frobAt, Sym.eval, BinOp.apply, addrOf]

/-- The callee's stack is the entry's, `184` below its RSP. -/
theorem callee_stack (hpre : InvPre m0) {g : Nat → BitVec 64} {rsp1 : BitVec 64}
    (h : g 17 + BitVec.ofNat 64 96 = rspOf m0) (h1 : rsp1 = g 17) :
    rsp1 - BitVec.ofNat 64 88 = rspOf m0 - BitVec.ofNat 64 184 ∧
      (rsp1 - BitVec.ofNat 64 88).toNat = (rspOf m0).toNat - 184 ∧
      rsp1.toNat = (rspOf m0).toNat - 96 := by
  have h17 := base17 hpre h
  have hge := hpre.1.1
  unfold invStack invFrame at hge
  subst h1
  refine ⟨?_, ?_, h17⟩
  · rw [← h]
    bv_omega
  · bv_omega

/-- **No region of a cut meets the callee's stack**, the 88 bytes `184` below the entry's RSP. -/
theorem regions_apart (hpre : InvPre m0) {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64}
    (h17 : g 17 + BitVec.ofNat 64 96 = rspOf m0)
    (h18 : g 18 = addrOf frobLabel) (h19 : g 19 = addrOf spillLabel) :
    ∀ (rr : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[rr]? = some (b, n) →
      ∀ t < n, ¬InRange (rspOf m0 - BitVec.ofNat 64 184) 88 (b + BitVec.ofNat 64 t) := by
  intro rr b n hb t ht h
  have h17' := base17 hpre h17
  have hnw := hpre.2.2.2.1
  have hsep := apart_stack hpre hpre.2.2.2.2.1
  have hssep := apart_stack hpre hpre.2.2.2.2.2.2.2.2
  have hsnw := hpre.2.2.2.2.2.2.2.1
  have hge := hpre.1.1
  have hr0 := hpre.1.2.1
  unfold NoWrap at hnw hsnw
  unfold invStack invFrame at hge
  unfold InRange at h
  rw [cutRegions_inv hrs] at hb
  have hsub : (rspOf m0 - BitVec.ofNat 64 184).toNat = (rspOf m0).toNat - 184 := by bv_omega
  match rr, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have : (g 17 + BitVec.ofNat 64 t).toNat = (g 17).toNat + t := toNat_add_of (by omega)
    rw [BitVec.toNat_sub, this, hsub] at h
    omega
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h18] at h
    have : (addrOf frobLabel + BitVec.ofNat 64 t).toNat = (addrOf frobLabel).toNat + t :=
      toNat_add_of (by omega)
    rw [BitVec.toNat_sub, this, hsub] at h
    omega
  | 2, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h19] at h
    have : (addrOf spillLabel + BitVec.ofNat 64 t).toNat = (addrOf spillLabel).toNat + t :=
      toNat_add_of (by omega)
    rw [BitVec.toNat_sub, this, hsub] at h
    omega
  | _ + 3, hb => simp at hb

/-- **A call of `frobenius` on table `j`**: from a walk's call leaf, the callee's contract reaches
`B`, RAX's ghost `r` the callee's result, given the facts of `B` from that result's. -/
theorem call_next (hpre : InvPre m0) {kf : Nat} (hpF : Placed Gf264Frobenius.code kf)
    {A B : Cut2} {la lb : List (Nat × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S : SState} {σ : List (Nat × Sym)} {j i r e : Nat} (hj : j < 3)
    (hA : At2 k m0 96 (Out m0) NoH A (Facts m0 x la) g st)
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call Gf264Frobenius.entryLabel i))
    (hi : B.i = i) (hrsA : A.rs = invRs) (hAd : A.dirty = lim0)
    (hrsB : B.rs = invRs) (halB : B.aliases = []) (hbdB : B.bounds = invBounds)
    (hok : callOk2 σ [(.rax, r)] [] A B 3 S lim0 [] [] = true)
    (hw : writesWithin S lim0 = true)
    (hcv : (A.dirty ++ lim0 ++ []).all (covered σ (exOf [(.rax, r)] []) A B) = true)
    (hσ : σ.all (fun q ↦ decide (20 ≤ q.1)) = true) (hr : 20 ≤ r)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrsi : S.reg .rsi = some (frobAt j))
    (hrdi : kOf (st1.data.regs.get64 .rdi) = kOf x ^ e)
    (hP : ∀ d2 : MachineData, kOf (d2.regs.get64 .rax) = kOf x ^ (e * 2 ^ sqCount j) →
      ∀ p ∈ lb, kOf (gC σ [(.rax, r)] [] (A.envAt k g st.data) d2 p.1) = kOf x ^ p.2) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k m0 96 (Out m0) NoH B (Facts m0 x lb)
      (gC σ [(.rax, r)] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hL := layout_of hpre
  have h17 := base17 hpre hA.fixed.base
  have hrsp1 : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [show (A.envAt k g st.data).base 0 = g 17 by
      simp [Env.base, Cut.envAt, regions_inv hrsA]]
    exact BitVec.add_zero _
  obtain ⟨hcs, hcsN, hrsN⟩ := callee_stack hpre hA.fixed.base hrsp1
  have hrsi1 : reg st1.data .rsi = addrOf frobLabel + BitVec.ofNat 64 (2048 * j) := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi, eval_frobAt hj]
  have hnw := hpre.2.2.2.1
  have hsep := apart_stack hpre hpre.2.2.2.2.1
  have hssep := apart_stack hpre hpre.2.2.2.2.2.2.2.2
  have hsnw := hpre.2.2.2.2.2.2.2.1
  have hge := hpre.1.1
  unfold NoWrap at hnw hsnw
  unfold invStack invFrame at hge
  have hfr : (addrOf frobLabel + BitVec.ofNat 64 (2048 * j)).toNat =
      (addrOf frobLabel).toNat + 2048 * j := toNat_add_of (by omega)
  have hkept : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPre : FrobPre (frobeniusTable (sqCount j)) st1.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show 88 ≤ (rspOf st1.data).toNat
      omega
    · show (rspOf st1.data).toNat + 8 ≤ 2 ^ 64
      have := (rspOf m0).isLt
      omega
    · intro t ht
      show (st1.data.dmem.get? (rspOf st1.data - BitVec.ofNat 64 88 + BitVec.ofNat 64 t)).isSome
      simp only [Calib.Frobenius.frobeniusStack] at ht
      rw [hcs]
      have := hpre.1.2.2 t (by simp only [invStack, invFrame]; omega)
      simp only [invStack, invFrame] at this
      exact hkept _ this
    · show TableAt st1.data.dmem (reg st1.data .rsi) _
      rw [hrsi1]
      exact tableAt_of_same hpre.2.2.1 hj
        (frob_kept hpre hrsA (fun q hq ↦ by rw [hAd] at hq; exact List.mem_singleton.mp hq) hA hm hw)
    · show NoWrap (reg st1.data .rsi) 2048
      unfold NoWrap
      rw [hrsi1, hfr]
      omega
    · show Apart (rspOf st1.data - BitVec.ofNat 64 88) (88 + 8) (reg st1.data .rsi) 2048
      unfold Apart
      rw [hrsi1, hfr, hcsN]
      omega
  refine At2.call hA hm hpc (frobenius64_spec hpF (frobeniusTable (sqCount j))) hPre hi hok
    (Rc := InRange (stackBelow st1.data 88) 88) fun st2 ⟨hrax, hso, hsv, hdf2⟩ ↦ ?_
  have hg17 : gC σ [(.rax, r)] [] (A.envAt k g st.data) st2.data 17 = g 17 := gC_low hσ hr (by decide)
  have hg19 : gC σ [(.rax, r)] [] (A.envAt k g st.data) st2.data 19 = g 19 := gC_low hσ hr (by decide)
  have hg18 : gC σ [(.rax, r)] [] (A.envAt k g st.data) st2.data 18 = g 18 := gC_low hσ hr (by decide)
  have hb : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ [(.rax, r)] [] (A.envAt k g st.data)
      st2.data) st2.data)).toNat < q.2 := by
    rw [hbdB]
    exact bounds_ok hL hrsB (by rw [hg17]; exact hA.fixed.base) (by rw [hg19]; exact hA.p.2.1)
  refine ⟨⟨hso.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl ?_, fun rr b n hb t ht h ↦ ?_,
      hsv.2, hsv.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by rw [hrsB]; rfl),
    (by rw [halB]; intro q hq; cases hq), hb,
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, r)] []) (gC_gok _ _ _ _ _) hcv
      (h.elim id False.elim)),
    by rw [hg18]; exact hA.p.1, by rw [hg19]; exact hA.p.2.1, hP st2.data ?_,
    ((hA.p.2.2.2.1.trans (hm.sameOutside_within hA.wf hw)).trans hso).mono fun a h ↦
      h.elim (fun h ↦ h.elim id (lim0_stack hL hrsA hA.fixed.base)) fun h ↦ out_stack (by
        unfold Out
        change InRange (stackBelow st1.data 88) 88 a at h
        unfold stackBelow at h
        rwa [hcs] at h), hdf2.trans (hm.df.trans hA.p.2.2.2.2)⟩
  · unfold Out
    unfold stackBelow at h
    rwa [hcs] at h
  · unfold stackBelow at h
    rw [hcs] at h
    exact regions_apart hpre hrsA hA.fixed.base hA.p.1 hA.p.2.1 rr b n hb t ht h
  · show kOf (reg st2.data .rax) = _
    rw [hrax, kOf_frobenius64, hrdi, ← pow_mul]

end

end ProverX64V3Clmul.Field.Inv
