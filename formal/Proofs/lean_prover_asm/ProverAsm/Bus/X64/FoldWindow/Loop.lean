module

public import ProverAsm.Bus.X64.FoldWindow.Inv
public import ProverAsm.Bus.X64.FoldWindow.Entry
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Entry

/-!
# `fold_scalar`'s window: what the loops' steps share

A walk of the loops writes the frame but its stage (`limS`, `FrameW`): the output and the stage keep
their bytes (`done_keep`, `staged_keep`). `lstep`: such a leaf at the next cut, `Bs` carried, with
the memory the walk kept. `exit_post`: a `ret` leaf with every row done meets the contract.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr

@[expose] public section

/-- A byte of the frame but its stage: what a walk of the loops may write. -/
def FrameW (m0 : MachineData) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 440 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 344) ∨
    ((rspOf m0).toNat - 152 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat)

/-- **The window's return**: to the caller, every row at the output. -/
def Ret [Host] (S n : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    TaskPost S [(reg m0 .rdx, 24 * (4 * n))]
      (fun d => EsAt d (reg m0 .rdx) (LayerState.foldedRows values r identity base n).toList) m0 st.data

end

public section

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- A byte of `limS` is a byte of the frame but its stage. -/
theorem limS_frameW (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {c : Cut2}
    (h0 : c.rs[0]? = some (17, 448)) {g : Nat → BitVec 64} (hf : Fixed m0 440 g) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) limS a) : FrameW m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have := stack_facts hI
  simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
  · rw [cut_region0 h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [hf.base_eq, rsp_sub hI hS] at h1 h2
    simp only at h1 h2
    unfold FrameW
    omega

omit [Host] in
/-- `limS` lies in the frame. -/
theorem limS_frame {env : Env} {a : BitVec 64} (h : InLim env limS a) : InLim env [(0, 0, 440)] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
  refine ⟨(0, 0, 440), List.mem_singleton_self _, b, sz, ?_, ?_, ?_⟩ <;> rcases hq with rfl | rfl <;>
    simp_all <;> omega

/-- **The rows done** keep their bytes when memory changes only on the frame. -/
theorem done_keep (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {d d' : MachineData}
    (hk : ∀ a, ¬((rspOf m0).toNat - 440 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) →
      d'.dmem.get? a = d.dmem.get? a) {j : Nat} (hj : j ≤ n)
    (h : Done values r identity base m0 j d) : Done values r identity base m0 j d' := by
  refine esAt_keep h fun i hi => hk _ fun hw => ?_
  rw [rowsL_length] at hi
  have ho := hI.outOff.1
  unfold NoWrap at ho
  have := out_apart hI
  have := stack_facts hI
  have hon : outN n = 24 * (4 * n) := rfl
  rw [toNat_add_ofNat _ _ (by omega)] at hw
  omega

/-- **The rows staged** keep their bytes when memory changes only on the frame but its stage. -/
theorem staged_keep (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {g : Nat → BitVec 64}
    (hf : Fixed m0 440 g) {d d' : MachineData} (hk : ∀ a, ¬FrameW m0 a → d'.dmem.get? a = d.dmem.get? a)
    {b j : Nat} (hj : j ≤ 2) (h : Staged values r identity g b j d) : Staged values r identity g b j d' := by
  refine esAt_keep h fun i hi => hk _ fun hw => ?_
  rw [rowsL_length] at hi
  have := stack_facts hI
  have h17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI hS]
  unfold FrameW at hw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), h17] at hw
  omega

/-- **A half's memory** through a change only on the frame but its stage. -/
theorem QH.mem (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {k0 j fl : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : QH n identity values r base m0 k0 j fl g d) (hf : Fixed m0 440 g)
    (hk : ∀ a, ¬FrameW m0 a → d'.dmem.get? a = d.dmem.get? a) :
    Done values r identity base m0 k0 d' ∧ Staged values r identity g (base + k0) j d' := by
  have hj : j ≤ 2 := by have := h.left; have := h.sl.sz; omega
  exact ⟨done_keep hI hS (fun a ha => hk a fun h => ha (by unfold FrameW at h; omega)) h.sl.lt.le h.done,
    staged_keep hI hS hf hk hj h.staged⟩

/-- **The constants' alignment** at a cut whose label regions are the constants. -/
theorem alignC_ok (hI : Inp S identity values r base n m0) {c : Cut2} (hc : c.rs.take rs0.length = rs0)
    {g : Nat → BitVec 64} (hlb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1) {d : MachineData} :
    ∀ q ∈ alignC, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  have h : ∀ j < 4, (c.envAt k g d).regions[3 + j]? = some (lab (cTabs.getD j default).1, 32) ∧
      (lab (cTabs.getD j default).1).toNat % 32 = 0 := fun j hj => by
    have ht : cTabs.getD j default ∈ cTabs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cTabs]; omega)]; exact List.getElem_mem _
    have ha := (table_at hI ht).1.2.2
    have e : tableAlign (cTabs.getD j default).1 = 32 := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    rw [e] at ha
    refine ⟨?_, ha⟩
    rw [region_rs hc (by simp [rs0]; omega)]
    match j, hj with
    | 0, _ => show some (g 19, 32) = _; rw [hlb 1 (by decide)]; rfl
    | 1, _ => show some (g 20, 32) = _; rw [hlb 2 (by decide)]; rfl
    | 2, _ => show some (g 21, 32) = _; rw [hlb 3 (by decide)]; rfl
    | 3, _ => show some (g 22, 32) = _; rw [hlb 4 (by decide)]; rfl
  simp only [alignC, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  · exact ProductsInto.Kernel.align_bound (h 0 (by decide)).1 (h 0 (by decide)).2
  · exact ProductsInto.Kernel.align_bound (h 1 (by decide)).1 (h 1 (by decide)).2
  · exact ProductsInto.Kernel.align_bound (h 2 (by decide)).1 (h 2 (by decide)).2
  · exact ProductsInto.Kernel.align_bound (h 3 (by decide)).1 (h 3 (by decide)).2

/-- **A leaf of the loops at the next cut**, its writes on the frame but its stage: `Bs` carried,
the target's facts from the memory the walk kept. -/
theorem lstep (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH A (fun g d => Bs S n m0 g d ∧ Q g d) g st)
    (hA0 : A.rs[0]? = some (17, 448)) (hB0 : B.rs[0]? = some (17, 448))
    (hAd : A.dirty = [(0, 0, 440)]) (hBd : B.dirty = [(0, 0, 440)])
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOk2 σ A B p Sy limS = true)
    (hkeep : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none) = true)
    (hfr : Fresh2 m0 st'.data (Out S n m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : Mem S n m0 st'.data → ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : (∀ a, ¬FrameW m0 a → st'.data.dmem.get? a = st.data.dmem.get? a) →
      Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 440 (Out S n m0) NoH B (fun g d => Bs S n m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st' := by
  have hw : writesWithin Sy limS = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hso := hm.sameOutside_within hA.wf hw
  exact fstep hI hS hA hA0 hB0 hAd hBd hm hpc hok hkeep (fun a h => .inl (limS_frame h)) hfr hal hbd
    (hQ fun a ha => hso a fun h => ha (limS_frameW hI (by omega) hA0 hA.fixed h))

/-- **The regions `rs1` are of their kinds** (`ks1`). -/
theorem rs1_inK (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {c : Cut2}
    (hc : c.rs.take rs1.length = rs1) {g : Nat → BitVec 64} (hf : Fixed m0 440 g)
    (hlb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1) (h23 : g 23 = cA m0) (h24 : g 24 = fA m0)
    (h27 : g 27 = g 17 - BitVec.ofNat 64 8) (h25 : g 25 = vA m0) (h26 : g 26 = xA m0) {d : MachineData} :
    ∀ j < rs1.length, ∀ b len, (c.envAt k g d).regions[j]? = some (b, len) →
      InK S n m0 identity values (ks1.getD j .frm) b len ∧ 0 < len := by
  intro j hj b len h
  rcases Nat.lt_or_ge j 10 with hj' | hj'
  · have hc0 : c.rs.take rs0.length = rs0 := by
      rw [show rs0.length = min rs0.length rs1.length from rfl, ← List.take_take, hc]; rfl
    have := rs0_inK hI hS hc0 hf hlb h23 h24 h27 j (by simp [rs0]; omega) b len h
    rwa [show ks1.getD j .frm = ks0.getD j .frm by
      simp only [ks1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ks0]; omega : j < ks0.length)]]
  · rw [region_rs hc hj, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hj2 : j = 10 ∨ j = 11 := by simp [rs1, rs0] at hj; omega
    rcases hj2 with rfl | rfl
    · exact ⟨⟨(vA m0, 24), by simp [objs], by show _ ≤ (g 25).toNat; rw [h25],
        by show (g 25).toNat + 24 ≤ _; rw [h25]⟩, by simp [rs1, rs0]⟩
    · exact ⟨⟨(xA m0, 24), by simp [objs], by show _ ≤ (g 26).toNat; rw [h26],
        by show (g 26).toNat + 24 ≤ _; rw [h26]⟩, by simp [rs1, rs0]⟩

/-- **The return** with every row done: the contract's return. -/
theorem exit_post (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {c : Cut2}
    (h0 : c.rs[0]? = some (17, 448))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c (fun g d => Bs S n m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 440 c.toCut Sy (.var 16) limS = true)
    (hdone : Done values r identity base m0 n st.data) : Ret S n identity values r base m0 st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy limS = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hso := hm.sameOutside_within hA.wf hw
  have hk : ∀ a, ¬FrameW m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha => hso a fun h => ha (limS_frameW hI (by omega) h0 hA.fixed h)
  have hB := hA.p.1
  refine ⟨h1, h2, (hm.df).trans hB.df, h3, fun a ha => ?_, ?_⟩
  · have hs : ¬scratch m0 S a := fun h => ha (.inr h)
    have hfw : ¬FrameW m0 a := fun h => hs ((scratch_iff hI).mpr (by
      have := stack_facts hI; unfold FrameW at h; omega))
    rw [hk a hfw]
    exact hB.mem a fun h => h.elim hs fun h => ha (.inl ⟨_, List.mem_singleton_self _, h⟩)
  · rw [foldedRows_eq hI.sorted]
    exact done_keep hI (by omega) (fun a ha => hk a fun h => ha (by unfold FrameW at h; omega)) le_rfl hdone

end

end

end ProverAsm.Bus.X64.FoldWindow
