module

public import ProverAsm.Layout.FillJob.Block.Set.Kit
public import ProverAsm.Layout.FillJob.Block.InitLeaf

/-!
# `SET`'s block closure: `OnceLock::initialize`'s calls

`init_set`: a leaf at `OnceLock::initialize`'s call from a cut of `SET`'s shape (`SetCut`) to the cut after it
(`iC s`, adding no region, its dirty ranges `dirtyAll`), with `TABLES` unbuilt (`Block.init_leaf`): the run is at
the cut after it or at a stop. The facts there get every cut's (`Com`), `TABLES` built, the buffer and the bytes
the claims read as at the cut.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)

@[expose] public section

section
variable [Host] {k : Nat} {B : Blk} {A Bc : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sc : Nat}

/-- **`OnceLock::initialize`'s call** from a cut `A` of `SET`'s shape to the cut `Bc` after it. -/
theorem init_set (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hc : SetCut A = true) (hc' : SetCut Bc = true) (hborn : A.born = [])
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com B st.data) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel i)) (hf : frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hi : Bc.i = i) {σ : List (Nat × Sym)} {p : Nat}
    (hok : callOk2 σ [] [] A Bc p Sy dirtyAll [(5, 0, 56)] [] = true) (hp : Bc.rs.length ≤ p)
    (h17 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 17 = g 17) (h22 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 22 = g 22)
    (hun : Block.Unbuilt st1.data.dmem) {buf : ProverAsm.Model.Witness.Tables.Buf 8}
    (hbuf : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf)
    (hal : ∀ st2 : MachineState, ∀ q ∈ Bc.aliases,
      q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) =
        (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ st2 : MachineState, ∀ q ∈ Bc.bounds,
      (q.1.eval (Bc.envAt k (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : ∀ st2 : MachineState, Com B st2.data → Built st2.data.dmem →
      BufAt st2.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc P'
        (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hcom1 : Com B st1.data := com_leaf hpre hS8 hc hA hcom hm hf
  obtain ⟨hdf1, ⟨σr, hrt⟩, hkeep1⟩ := hcom1
  have hbuf1 := buf_leaf hpre hc hA hbuf hm hf
  have hd : A.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hd' : Bc.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc'
    exact hc'.1.2
  have hl5 : (A.envAt k g st.data).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
    have h := hA.m.labels tLabel 5 (by
      simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
      show A.labels.lookup tLabel = some 5
      rw [hc.2]
      rfl)
    show (A.regions g)[5]? = _
    rw [Cut.regions_get, setCut_rs hc (by decide)]
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    have hb5 : (A.envAt k g st.data).base 5 = g 22 := by
      show ((A.regions g)[5]?.map (·.1)).getD 0 = g 22
      rw [Cut.regions_get, setCut_rs hc (by decide)]
      rfl
    rw [← hb5, h]
    rfl
  have hT56 : ∀ q, T56 q ↔ InLim (A.envAt k g st.data) [(5, 0, 56)] q := by
    intro q
    have hnw : (addrOf gPowTablesLabel).toNat + 56 ≤ 2 ^ 64 := hA.wf.noWrap 5 _ _ hl5
    constructor
    · intro hq
      rw [show T56 q = InRange (addrOf gPowTablesLabel) 56 q from rfl, inRange_iff hnw] at hq
      exact ⟨(5, 0, 56), List.mem_singleton_self _, _, _, hl5, by simp; omega, hq.2⟩
    · rintro ⟨r, hr, b, sz, hb, h1, h2⟩
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hl5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      show InRange (addrOf gPowTablesLabel) 56 q
      rw [inRange_iff hnw]
      exact ⟨by simpa using h1, h2⟩
  have hrd : ∀ q, FillReads .set B.y B.a q → ¬ T56 q → st1.data.dmem.get? q = B.m0.dmem.get? q := by
    intro q hq hT
    have hww : writesWithin Sy [(0, 0, 2336)] = true := by
      simp only [frameOk, Bool.and_eq_true] at hf
      exact hf.1.1
    refine (hm.sameOutside_within hA.wf hww q fun h => ?_).trans (reads_same hpre hS8 hc hA hq hT)
    exact not_fillJ_of_frame hpre hS8 (inLim_frame hc hA h) (fillJ_of_reads hq)
  have h0 : A.rs[0]? = some (17, FillJobSet.frameSize + 8) := setCut_rs hc (by decide)
  refine Block.init_leaf hgi hSc hS8 hpre hA h0 hborn hm hpc hrsp hi hok (fun q h => (hT56 q).mp h)
    (fun q h => (hT56 q).mpr h) hp hrt hun hdf1 hrd hal hbd (fun d q h => ?_) fun st2 σ' hrt' hdf2 hw hso => ?_
  · -- the dirty ranges
    refine (dirty_cov (H := fun _ _ => False) (g := g) (d := st.data) (d' := d) (l := dirtyAll ++ [(5, 0, 56)]) hc hc' (h17 d)
      (h22 d) (fun q hq => ?_) q ?_
      fun _ h => h).imp_right False.elim
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hq
      · simp [dirtyAll]
    · rcases h with h | h
      · exact .inl (by rw [List.append_assoc] at h; exact h)
      · exact .inr h
  · -- the facts after the call
    have hfr : ∀ q, Block.InFrameB B.m0 FillJobSet.frameSize q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq => (hso q fun h => by
        obtain ⟨-, hsome, hT, -⟩ := frame_byte hpre hS8 hq
        rcases h with h | h | h
        · exact hT h
        · exact outB_frame hq h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hsome
          cases hsome)
    have hreads : ∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      have hT : ¬ T56 q := hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 q (.inr hq)
      refine (hso q fun h => ?_).trans (reads_move hpre hS8 hc hA hm hf hq)
      rcases h with h | h | h
      · exact hT h
      · exact not_outB_of_fillReads hpre (fillReads_of_reads hq) h
      · have := FillInv.isSome hpre.2.1 (fillReads_of_reads hq)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    have hfs : ∀ o, o < FillJobSet.frameSize →
        Block.InFrameB B.m0 FillJobSet.frameSize (rspOf B.m0 + BitVec.ofNat 64 o) := fun o ho => by
      rw [show o = o + 8 - 8 by omega, ← Fragment.fragBase_add B.m0 (by omega)]
      exact inRange_off _ (by omega)
    refine hP st2 ⟨hdf2, ⟨σ', hrt'⟩, fun o ho i hi => ?_⟩ hw (fun c hc => ?_) hreads
    · have ho' : o.1 + o.2 ≤ FillJobSet.frameSize := by
        simp only [FillJobSet.keep, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact (hfr _ (hfs _ (by omega))).trans (hkeep1 o ho i hi)
    · refine ksAt_agree (hbuf1 c hc) fun j hj => ?_
      rw [Vector.length_toList] at hj
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hfr _ (hfs _ (by simp only [FillJobSet.bufOff, FillJobSet.frameSize,
        ProverAsm.Model.Witness.Tables.runRows] at hj ⊢; omega))

end

end

end ProverAsm.Layout.FillJob.Block.Set
