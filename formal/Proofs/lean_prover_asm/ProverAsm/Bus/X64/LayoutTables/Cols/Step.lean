module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Edge

/-!
# `cols`: the edges into the cuts

A leaf that meets an edge's checks (`edgeOk2`, its writes the frame's) is at an outer head (`to_O`), an inner head
(`to_I`) or the stores (`to_D`) once it meets the cut's invariant. The new regions: column `i`'s `&str` inside the
columns' table, byte `k` of the column and of the name inside their bytes, each data memory apart from the frame and
the result; the aliases are the bases the invariant gives. A leaf that writes only the frame keeps memory off the
scratch stack (`same_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

theorem edgeOk2_fix {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p Sy lim = true) : σ.all (fun q => decide (18 ≤ q.1)) = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

section
variable [Host] {k S fsz n : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {B : Cut2} {p : Nat}

/-- The fixed ghosts across an edge. -/
theorem low_g (hok : edgeOk2 σ A B p Sy lim = true) {j : Nat} (hj : j < 18) :
    gOf σ (A.envAt k g st.data) j = g j := by
  simp only [gOf, fixed_sv (edgeOk2_fix hok) hj]
  rfl

/-- The fixed ghosts' values across an edge: the frame's base, `columns`, the result. -/
theorem fixed_vals (hA : At2 k m0 fsz NoOut NoH A P g st) (hok : edgeOk2 σ A B p Sy lim = true) :
    gOf σ (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 fsz ∧
      gOf σ (A.envAt k g st.data) 3 = reg m0 .rdx ∧ gOf σ (A.envAt k g st.data) 5 = reg m0 .rdi ∧
      gOf σ (A.envAt k g st.data) 2 = reg m0 .rcx :=
  ⟨(low_g hok (by decide)).trans (base17 hA), (low_g hok (by decide)).trans (hA.fixed.regs .rdx),
    (low_g hok (by decide)).trans (hA.fixed.regs .rdi), (low_g hok (by decide)).trans (hA.fixed.regs .rcx)⟩

/-- A leaf's dirty ranges covered by the next cut's. -/
theorem cov_of {B : Cut2} (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) :
    ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt k g st.data)) a :=
  fun _ h => h.elim (fun h => .inl (covered_all (fun _ _ => rfl) hcov h)) fun h => h.elim

/-- **A leaf's writes on the frame** keep memory as at the entry off the scratch stack. -/
theorem same_leaf (hst : StackOk m0 S) (hfs : fsz ≤ S) (hA : At2 k m0 fsz NoOut NoH A P g st)
    (h0 : A.rs[0]? = some (17, fsz + 8)) (hS : SameOutside m0.dmem st.data.dmem (scratch m0 S))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, fsz)] = true) :
    SameOutside m0.dmem st'.data.dmem (scratch m0 S) := by
  refine (hS.trans (hm.sameOutside_within hA.wf hw)).mono fun a h => h.elim id fun h => ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA] at h1 h2
  simp only at h1 h2
  obtain ⟨hS0, -, -⟩ := hst
  unfold scratch InRange
  rw [BitVec.toNat_sub, rsp_sub hS0]
  rw [rsp_sub (by omega)] at h1 h2
  have := a.isLt
  have := (rspOf m0).isLt
  omega

/-- **A leaf into an outer head** before column `i`: column `i`'s `&str` new. -/
theorem to_O (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n)
    (hA : At2 k m0 fsz NoOut NoH A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data) {pcB : Nat}
    {regs : List (Reg64 × Sym)} {w : List Write} (hpc : st'.pc = Host.addrOf (k + pcB))
    (hok : edgeOk2 σ A (oCut n fsz pcB regs w) 2 Sy lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A (oCut n fsz pcB regs w)) = true) {j i : Nat}
    (hP : PO S cs ns pn m0 j i (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz NoOut NoH (oCut n fsz pcB regs w) (PO S cs ns pn m0 j i) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨h17, h3, h5, -⟩ := fixed_vals hA hok
  obtain ⟨-, -, hi, h20, h25, -⟩ := id hP
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hap, ho⟩ := pre_cs hpre
  have hol : 16 * i + 16 ≤ 16 * cs.length := by omega
  have hnw : NoWrap (off (reg m0 .rdx) (16 * i)) 16 := nowrap_sub ho.1 hol (by decide)
  have hmap : Mapped st'.data.dmem (off (reg m0 .rdx) (16 * i)) 16 := fun t ht => by
    rw [off, addr_add]
    exact hk _ (strs_mapped hpre.2.2.1 _ (by omega))
  have a0 : Apart (off (reg m0 .rdx) (16 * i)) 16 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) :=
    off_frame hpre.1 hfs (offStack_sub ho hol (by decide))
  have a1 : Apart (off (reg m0 .rdx) (16 * i)) 16 (reg m0 .rdi) (8 * n) := by
    rw [← hn]; exact apart_sub hap ho.1 hol (by decide)
  refine At2.next (B := oCut n fsz pcB regs w) (H' := NoH) (P' := PO S cs ns pn m0 j i) hA hm hpc hok ?_ ?_
    (fun q hq => by cases hq) (cov_of hcov) hP
  · intro r hr b nb hb
    have hlt := regions_lt (B := (oCut n fsz pcB regs w).toCut) hb
    have hl : (oCut n fsz pcB regs w).rs.length = 3 := rfl
    obtain rfl : r = 2 := by omega
    have hb' : some (gOf σ (A.envAt k g st.data) 25, 16) = some (b, nb) := hb
    rw [h25, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ => ?_, fun _ _ _ h => h, fun h => by cases h⟩
    have hlt2 := regions_lt (B := (oCut n fsz pcB regs w).toCut) hb2
    match r2, hlt2, hne with
    | 0, _, _ =>
      have hb2' : some (gOf σ (A.envAt k g st.data) 17, fsz + 8) = some (b2, n2) := hb2
      rw [h17, Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact a0
    | 1, _, _ =>
      have hb2' : some (gOf σ (A.envAt k g st.data) 5, 8 * n) = some (b2, n2) := hb2
      rw [h5, Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact a1
    | 2, _, hne => exact absurd rfl hne
  · intro q hq
    simp only [oCut, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 3)
      (BinOp.apply .shl .W64 (gOf σ (A.envAt k g st.data) 20) (BitVec.ofNat 64 4)) =
        gOf σ (A.envAt k g st.data) 25 + BitVec.ofInt 64 0
    rw [h3, h20, shl4, addW, h25, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A leaf into an inner head** before byte `k` of column `i` and name `j`: the two bytes new. -/
theorem to_I (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n)
    (hA : At2 k m0 fsz NoOut NoH A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data) {pcB : Nat}
    {regs : List (Reg64 × Sym)} {w : List Write} (hpc : st'.pc = Host.addrOf (k + pcB))
    (hok : edgeOk2 σ A (iCut n fsz pcB regs w) 2 Sy lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A (iCut n fsz pcB regs w)) = true) {j i kk : Nat}
    (hP : PI S cs ns pc pn m0 j i kk (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz NoOut NoH (iCut n fsz pcB regs w) (PI S cs ns pc pn m0 j i kk) (gOf σ (A.envAt k g st.data))
      st' := by
  obtain ⟨h17, -, h5, -⟩ := fixed_vals hA hok
  obtain ⟨⟨-, hj, hi, -, -, -, -, ⟨h28, -⟩, -⟩, -, h22, h23, -, h26, h27, hkk, -⟩ := id hP
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, bc⟩ := strs_at hpre.2.2.1 hi
  obtain ⟨-, -, bn⟩ := strs_at hpre.2.1 hj
  have hlc : kk + 1 ≤ (colAt cs i).utf8ByteSize := by omega
  have hln : kk + 1 ≤ (colAt ns j).utf8ByteSize := by
    show kk + 1 ≤ (nameAt ns j).utf8ByteSize
    omega
  obtain ⟨apc, opc⟩ := pre_col hpre hi
  obtain ⟨apn, opn⟩ := pre_name hpre hj
  have e2 : gOf σ (A.envAt k g st.data) 26 = pc.getD i 0 + BitVec.ofNat 64 kk := by rw [h26, h22, h23]
  have e3 : gOf σ (A.envAt k g st.data) 27 = pn.getD j 0 + BitVec.ofNat 64 kk := by rw [h27, h28, h23]
  -- a byte of a string: data memory, apart from the frame and the result
  have byte_ok : ∀ {p : BitVec 64} {s : String}, BytesAt m0.dmem p (bytes s) → kk + 1 ≤ s.utf8ByteSize →
      Apart p s.utf8ByteSize (reg m0 .rdi) (8 * ns.length) → OffStack m0 S p s.utf8ByteSize →
      Mapped st'.data.dmem (p + BitVec.ofNat 64 kk) 1 ∧ NoWrap (p + BitVec.ofNat 64 kk) 1 ∧
        Apart (p + BitVec.ofNat 64 kk) 1 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) ∧
        Apart (p + BitVec.ofNat 64 kk) 1 (reg m0 .rdi) (8 * n) := by
    intro p s hb hl hap ho
    refine ⟨fun t ht => ?_, nowrap_sub ho.1 hl (by decide), off_frame hpre.1 hfs (offStack_sub ho hl (by decide)),
      by rw [← hn]; exact apart_sub hap ho.1 hl (by decide)⟩
    rw [addr_add]
    exact hk _ (bytes_mapped hb _ (by rw [bytes_length]; omega))
  obtain ⟨m2, w2, f2, r2⟩ := byte_ok bc hlc apc opc
  obtain ⟨m3, w3, f3, r3⟩ := byte_ok bn hln apn opn
  refine At2.next (B := iCut n fsz pcB regs w) (H' := NoH) (P' := PI S cs ns pc pn m0 j i kk) hA hm hpc hok ?_ ?_
    (fun q hq => by cases hq) (cov_of hcov) hP
  · intro r hr b nb hb
    have hlt := regions_lt (B := (iCut n fsz pcB regs w).toCut) hb
    have hl : (iCut n fsz pcB regs w).rs.length = 4 := rfl
    -- the other regions of the cut, for a new region at `b`, `1` byte, apart from the frame and the result
    have others : ∀ {r b}, r ∈ [2, 3] → Apart b 1 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) →
        Apart b 1 (reg m0 .rdi) (8 * n) → ∀ r2 b2 n2, r2 ≠ r →
          ((iCut n fsz pcB regs w).regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) →
          (r ∉ (iCut n fsz pcB regs w).ro ∨ r2 ∉ (iCut n fsz pcB regs w).ro) → Apart b 1 b2 n2 := by
      intro r b hr af ar r2 b2 n2 hne hb2 hro
      have hlt2 := regions_lt (B := (iCut n fsz pcB regs w).toCut) hb2
      match r2, hlt2, hne with
      | 0, _, _ =>
        have hb2' : some (gOf σ (A.envAt k g st.data) 17, fsz + 8) = some (b2, n2) := hb2
        rw [h17, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact af
      | 1, _, _ =>
        have hb2' : some (gOf σ (A.envAt k g st.data) 5, 8 * n) = some (b2, n2) := hb2
        rw [h5, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact ar
      | 2, _, _ | 3, _, _ =>
        exact (hro.elim (fun h => h hr) fun h => h (by simp [iCut])).elim
    match r, hr, hlt with
    | 2, _, _ =>
      have hb' : some (gOf σ (A.envAt k g st.data) 26, 1) = some (b, nb) := hb
      rw [e2, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨m2, w2, others (by simp) f2 r2, fun _ _ _ h => h, fun h => by cases h⟩
    | 3, _, _ =>
      have hb' : some (gOf σ (A.envAt k g st.data) 27, 1) = some (b, nb) := hb
      rw [e3, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨m3, w3, others (by simp) f3 r3, fun _ _ _ h => h, fun h => by cases h⟩
  · intro q hq
    simp only [iCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 22) (gOf σ (A.envAt k g st.data) 23) =
        gOf σ (A.envAt k g st.data) 26 + BitVec.ofInt 64 0
      rw [addW, h26, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 28) (gOf σ (A.envAt k g st.data) 23) =
        gOf σ (A.envAt k g st.data) 27 + BitVec.ofInt 64 0
      rw [addW, h27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A leaf into the stores** after the last name. -/
theorem to_D (hA : At2 k m0 fsz NoOut NoH A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data) {pcB : Nat}
    {regs : List (Reg64 × Sym)} {w : List Write} (hpc : st'.pc = Host.addrOf (k + pcB))
    (hok : edgeOk2 σ A (dCut n fsz pcB regs w) 2 Sy lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A (dCut n fsz pcB regs w)) = true)
    (hP : PD S cs ns m0 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz NoOut NoH (dCut n fsz pcB regs w) (PD S cs ns m0) (gOf σ (A.envAt k g st.data)) st' :=
  At2.next (B := dCut n fsz pcB regs w) (H' := NoH) (P' := PD S cs ns m0) hA hm hpc hok (fresh2_none (Nat.le_refl _))
    (fun q hq => by cases hq) (fun q hq => by cases hq) (cov_of hcov) hP

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
