module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.CRows

/-!
# `mle_eval` with three or more coordinates: `fold_ladder` (x86-64)

From `L24` (247, `AtC247`): `wL24` writes the rows' `Vec` `(R, buf, R)` at `24(%rsp)` and calls
`fold_ladder(out, &vec, point[L..])`, which folds the rows by the remaining coordinates into the
result and frees `buf`. `fold_c` ends at 261 (`AtC261`) with the value at the result
(`mleValue_ge3`), or at a stop.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue length_flatMap_E)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp Born Gf)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FoldLadder (FoldPre FoldPost FoldLadderSpec)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- **At 261, back from `fold_ladder`**: RSP the frame's base plus `8`; the pushes, the entry's
return address and `packed_eq`'s `Vec` `(W, p, ·)` at `72` in the frame; the run's state (`CRun`)
with only `p`'s block newly live, `buf`'s freed; the value at the result. -/
structure AtC261 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (L0 : Nat → BitVec 64 × Nat) (table : List K) (point : List E) (m0 : MachineData) (σc : RtState)
    (Lc : Nat → BitVec 64 × Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 261)
  rsp : reg st.data .rsp = fb m0 + 8#64
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  run : CRun rt S σ X L0 m0 σc Lc st.data
  nl : NewLiveIn σ σc X.T L0 Lc [(p, 192 * wOf (reg m0 .r8).toNat)]
  pLive : (p, 192 * wOf (reg m0 .r8).toNat) ∈ σc.live
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Gf σ X L0 m0 (p + BitVec.ofNat 64 i)
  pLines : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
    ¬ InRange p (192 * wOf (reg m0 .r8).toNat) q
  val : EAt st.data.dmem (reg m0 .rdi) (mleValue table point)

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData} {w0 : Nat}
  {Lc : Nat → BitVec 64 × Nat} {p buf : BitVec 64}

/-- **`fold_ladder` on the rows**: from `L24`, to 261 (`AtC261`) or a stop. -/
theorem fold_c (hp : Placed code k) (hfold : FoldLadderSpec rt Sc) (hS : evalStack Sc ≤ S)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    (hw0 : WordAt m0.dmem cell 8 w0) (hlt : w0 < T) {st : MachineState}
    (H : AtC247 k rt S σ (mleDisp T pool wp cell w0 sc) sc.lines table point m0 σc Lc p buf st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ σc' st', AtC261 k rt S σ (mleDisp T pool wp cell w0 sc) sc.lines table point m0 σc' Lc
      p st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := hpre.parts
  have hd0 := hP.dispAt hw0 hlt
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, htab, hlen, hpt, hpl, hle, hmo, htabs, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre0
  unfold evalStack at hS
  obtain ⟨⟨hS0, hR8, hsmap⟩, -, -, hsown, hgot, hgoff⟩ := id hrt
  set X := mleDisp T pool wp cell w0 sc with hX
  set Rs := (rspOf m0).toNat with hRs
  have hst160 : StackOk m0 160 := ⟨by omega, hR8, fun i hi ↦ by
    have := hsmap (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have hfbN : (fb m0).toNat = Rs - 160 := ProverX64V3Clmul.Calib.stackBelow_toNat hst160.1
  have hfnw := ProverX64V3Clmul.Calib.frame_noWrap hst160
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 :=
    KeccakGkr.scratchRet_iff hS0 hR8
  have hfbo : ∀ o, o < 168 → (fb m0 + BitVec.ofNat 64 o).toNat = Rs - 160 + o := fun o ho ↦ by
    rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
  have hFsr : ∀ {q : BitVec 64}, InRange (fb m0) 168 q → scratchRet m0 S q := fun {q} h ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
    exact hsr.mpr ⟨by omega, by omega⟩
  have hshS : ∀ q, scratchRet m0 S q → ¬ X.Shared sc.lines m0.dmem q := fun q hq ↦ hP.stack q hq
  have gfOff : ∀ {q : BitVec 64}, Gf σ X sc.lines m0 q → ¬ scratchRet m0 S q := fun {q} hg hs ↦ by
    rcases hg with hg | hg | hg
    · exact hshS q hs (.inl (.inr (.inr hg)))
    · exact hrt.2.2.2.1 q hs hg
    · exact KeccakGkr.not_isNone_of_isSome (stack_mapped hrt hs) hg
  set n := (reg m0 .r8).toNat with hndef
  set L := lowOf n with hL
  have hL3 : 3 ≤ L := by simp [hL, lowOf]; omega
  have hL10 : L ≤ 10 := Nat.min_le_right _ _
  have hLn : L ≤ n := Nat.min_le_left _ _
  have hn63 : n ≤ 63 := by omega
  have hRP : rOf n * 2 ^ L = 2 ^ n := by rw [rOf, ← pow_add]; congr 1; omega
  have hR1 : 1 ≤ rOf n := Nat.one_le_two_pow
  have h2n : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hn63
  have hRle : rOf n ≤ 2 ^ n := by rw [← hRP]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hN : 0 < 24 * rOf n := by omega
  have hbnw : NoWrap buf (24 * rOf n) := (H.run.frame.2.2.1.2.2 _ H.bufLive).2.1
  -- The walk from `L24`: the `Vec` header, `fold_ladder`.
  set d := st.data with hd
  have hFm : Mapped d.dmem (fb m0) 168 := fun i hi ↦ H.run.frame.1 _ (hst160.2.2 i (by omega))
  let env : Env := Env.ofMachine d [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 261)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hFm, hfnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env callS d :=
    match_ofMachine (m := d) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 261)).toBitVec) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg d .rsp = fb m0 + BitVec.ofInt 64 8; rw [H.rsp]; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          hfbo 56 (by omega)]
        omega, trivial⟩ trivial
  obtain ⟨hmL, hspL, hsiL, hdxL, hcxL, hkL⟩ := l24_out
  refine walk_then hp wL24 hwf (by simp [AllOf, Stop.RetOk, env]) H.pc hm ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  set m1 := st1.data with hm1def
  have hreg1 : ∀ r v, wL24.S0.reg r = some v → reg m1 r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hk1 : ∀ q ∈ [Reg64.rdi, .rbp, .r12, .r13, .r14, .r15], reg m1 q = reg d q := fun q hq ↦
    reg_of_keepsAll hreg1 hkL hq
  have hrsp1 : rspOf m1 = fb m0 := (hreg1 _ _ hspL).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hrsi1 : reg m1 .rsi = fb m0 + BitVec.ofNat 64 32 := hreg1 _ _ hsiL
  have hs1 : SameOutside d.dmem m1.dmem (InRange (fb m0) 56) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmL] at hw
      obtain ⟨hr, hwn⟩ := l24Writes_in w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      omega)
  have hkd1 : Kept d.dmem m1.dmem := hm1.kept_ro hwf
  have C1 := H.run.walk hrt hshS hkd1 hs1 fun q hq ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrsp1' : rspOf m1 = rspOf m0 - BitVec.ofNat 64 160 := hrsp1
  have hrt1 : RtPre rt (S - 160) σc m1 := C1.rtPre hrt hshS hrsp1' (by omega)
  -- The regions the call reads.
  set rs := mleRegions m0 table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
    (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables)) with hrs
  have hrsP := List.pairwise_append.mp hP.regions.2
  have hrdi : (reg m0 .rdi, 24) ∈ rs := by simp [hrs, mleRegions]
  have hptR : (reg m0 .rcx, 24 * point.length) ∈ rs := by simp [hrs, mleRegions]
  have hfInA : (addrOf FoldLadder.foldConst, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables fillEqVtables) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI761_0", reduceShuffleBytes), by simp [oodTables], rfl⟩)
  have hfR : (addrOf FoldLadder.foldConst, 16) ∈ rs := by
    simp only [hrs, List.mem_append]; exact .inr (by simpa using hfInA)
  have hfT := tableWord htabs (l := ".LCPI761_0") (bs := reduceShuffleBytes) (by simp [oodTables])
  rw [bytesVal_reduceShuffle] at hfT
  have hptM : Mapped m0.dmem (reg m0 .rcx) (24 * point.length) := fun i hi ↦ by
    rw [hpt i (by rw [length_flatMap_E]; exact hi)]; rfl
  have hRA : FillTab.Area S σ X sc.lines m0 (reg m0 .rdi) 24 :=
    hP.area hrdi (fun e ↦ by cases congrArg Prod.snd e)
      (fun e ↦ by cases congrArg Prod.snd e)
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by cases congrArg Prod.snd e) le_rfl hmo
  have hPA : FillTab.Area S σ X sc.lines m0 (reg m0 .rcx) (24 * point.length) :=
    PackedEq.area_of_arg hP (by simp [tlsIndexRegions])
      (by simp only [List.mem_append]; exact .inr FillTab.vtMem_fillEq)
      (by simp only [List.mem_append]; exact .inl FillTab.constMem_tables)
      (r := (reg m0 .rcx, 24 * point.length)) (by simp [mleRegions]) (by show 0 < 24 * point.length; omega)
      le_rfl hptM
  have hFA : FillTab.Area S σ X sc.lines m0 (addrOf FoldLadder.foldConst) 16 :=
    hP.area hfR (fun e ↦ by cases congrArg Prod.snd e)
      (PackedEq.ne_of_apart (FoldLadder.Apart.symm' (hrsP.2.2 _ (by simp [tlsIndexRegions]) _ hfInA))
        (by simp))
      (fun e ↦ by have := congrArg Prod.snd e; simp [vtableCall] at this)
      (fun e ↦ by cases congrArg Prod.snd e) le_rfl hfT.1.1
  have notRdi : ∀ {r : BitVec 64 × Nat}, r ∈ rs → r.2 ≠ 24 → ∀ {q : BitVec 64}, InRange r.1 r.2 q →
      ¬ InRange (reg m0 .rdi) 24 q := fun {_} hr h24 {_} hq hq' ↦
    hP.region_apart hr hrdi (fun e ↦ h24 (congrArg Prod.snd e)) hq hq'
  have hoA : FoldLadder.Area S σ m0 (reg m0 .rdi) 24 := areaOf hrg hrdi hmo
  have hptA : FoldLadder.Area S σ m0 (reg m0 .rcx) (24 * point.length) := areaOf hrg hptR hptM
  have hfA : FoldLadder.Area S σ m0 (addrOf FoldLadder.foldConst) 16 := areaOf hrg hfR hfT.1.1
  have areaF : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → Apart (fb m0) 168 a n' :=
    fun {a n'} h ↦ by
      have hap := h.2.2.1
      unfold Apart at hap ⊢
      rw [EqTabSer.toNat_sub_of hS0] at hap
      rw [hfbN]
      omega
  have below : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' →
      FillTab.Area S σ X sc.lines m0 a n' → FoldLadder.Area (S - 160) σc m1 a n' := fun h hA ↦
    Area.below h hS0 C1.frame hrsp1' (by omega) fun i hi ↦ area_not_gf hA hi
  have apartBuf : ∀ {a : BitVec 64} {n' : Nat}, 0 < n' → NoWrap a n' →
      (∀ i < n', ¬ Gf σ X sc.lines m0 (a + BitVec.ofNat 64 i)) → Apart a n' buf (24 * rOf n) :=
    fun hn' hnw hng ↦ ProverX64V3Clmul.Field.Powers.apart_of_ne hn' hN hnw fun i hi j hj he ↦
      hng i hi (he ▸ H.bufBorn j hj)
  -- The point's coordinates past the first `L`.
  have hLp : L ≤ point.length := by omega
  have hrestA : FoldLadder.Area S σ m0 (reg m0 .rcx + BitVec.ofNat 64 (24 * L)) (24 * (point.drop L).length) := by
    have := Area.sub (o := 24 * L) hptA (by omega)
    rwa [show 24 * point.length - 24 * L = 24 * (point.drop L).length by simp; omega] at this
  have hrestNG : ∀ i < 24 * (point.drop L).length,
      ¬ Gf σ X sc.lines m0 (reg m0 .rcx + BitVec.ofNat 64 (24 * L) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact area_not_gf hPA (by simp at hi; omega)
  have hrestFA : FillTab.Area S σ X sc.lines m0 (reg m0 .rcx + BitVec.ofNat 64 (24 * L))
      (24 * (point.drop L).length) :=
    ⟨hrestA.1, hrestA.2.1, fun i hi hs ↦ (hPA.2.2.1 (24 * L + i) (by simp at hi; omega))
        (by rwa [FillDbl.addr_ofNat_add] at hs),
      hrestA.2.2.2.1, fun i hi ↦ by
        rw [FillDbl.addr_ofNat_add]; exact hPA.2.2.2.2 _ (by simp at hi; omega)⟩
  have hptE : EqEval.EsAt m0.dmem (reg m0 .rcx) point := esAt_of_flatMap hptA.2.1 hpt
  have hagP : ∀ i < 24 * point.length, m1.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) := fun i hi ↦
    C1.agree_area hPA (fun j hj ↦ notRdi hptR (by simp; omega) (FillTab.inRange_add_of_lt hj)) hi
  have hrestE : EqEval.EsAt m1.dmem (reg m0 .rcx + BitVec.ofNat 64 (24 * L)) (point.drop L) := by
    intro i hi
    refine FillDbl.eAt_of_agree (EsAt.drop hptE L i hi) fun t ht ↦ ?_
    simp only [List.length_drop] at hi
    have h := hagP (24 * L + (24 * i + t)) (by omega)
    simp only [FillDbl.addr_ofNat_add, Nat.add_assoc] at h ⊢
    exact h
  -- The header at `fb + 32`.
  have hw32 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 168 → (∀ t < 8, findWrite 0 (o + t) l24Writes = some (v, t)) →
      WordAt m1.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hf ↦
    FillDbl.wordAt_of_find (q := 0) hm1 rfl ho fun t ht ↦ by rw [hmL]; exact hf t ht
  have hRn : rOf n < 2 ^ 64 := by omega
  have hld56 : env.load 0 56 8 = BitVec.ofNat 64 (rOf n) := EqEval.load_of_wordAt' H.w56
  have hld16 : env.load 0 16 8 = reg m0 .rcx := by
    rw [EqEval.load_of_wordAt' H.w16, EqEval.ofNat_toNat_eq]
  have hsr32 : ∀ i < 24, scratchRet m0 S (fb m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]; exact hFsr (FillTab.inRange_add_of_lt (by omega))
  have hdrA : FoldLadder.Area (S - 160) σc m1 (fb m0 + BitVec.ofNat 64 32) 24 := by
    have ht : (fb m0 + BitVec.ofNat 64 32).toNat = Rs - 160 + 32 := hfbo 32 (by omega)
    refine ⟨fun i hi ↦ C1.frame.1 _ (stack_mapped hrt (hsr32 i hi)), ?_, ?_, fun l hl i hi hin ↦ ?_,
      fun i hi ↦ C1.stack_own hrt hshS (hsr32 i hi)⟩
    · unfold NoWrap; rw [ht]; omega
    · unfold Apart
      rw [hrsp1, EqTabSer.toNat_sub_of (by rw [hfbN]; omega), hfbN, ht]
      omega
    · obtain ⟨j, hj, he⟩ := EqTabSer.eq_add_of_inRange hin
      exact hgoff l hl i hi (by rw [he]; exact hsr32 j hj)
  have hstkNG : ∀ i < S - 160 + 8, ¬ Gf σ X sc.lines m0 (rspOf m1 - BitVec.ofNat 64 (S - 160) + BitVec.ofNat 64 i) :=
    fun i hi hg ↦ gfOff hg (by
      rw [hsr, hrsp1', show rspOf m0 - BitVec.ofNat 64 160 - BitVec.ofNat 64 (S - 160) =
        rspOf m0 - BitVec.ofNat 64 S by
          rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 160 + (S - 160) = S by omega],
        EqTabSer.toNat_add (by rw [EqTabSer.toNat_sub_of hS0]; omega), EqTabSer.toNat_sub_of hS0]
      omega)
  have hrdx1 : reg m1 .rdx = reg m0 .rcx + BitVec.ofNat 64 (24 * L) := by
    rw [hreg1 _ _ hdxL]
    show BinOp.apply .add .W64 (env.load 0 16 8)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg d .r13)
        (BinOp.apply .mul .W64 (reg d .r13) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hld16, H.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
      show (L + L * 2) * 8 = 24 * L by ring]
  have hfpre : FoldPre rt (S - 160) Sc σc (rowsFn table point) (point.drop L) buf (rOf n) (rOf n) m1 := {
    rt := hrt1
    df := hm1.df.trans H.df
    hS := by unfold FoldLadder.frameSize; omega
    hSc := by omega
    capW := by
      rw [hrsi1]
      have := hw32 (o := 32) (by omega) fun t ht ↦ (l24Writes_find t ht).2.1
      rwa [show (Sym.load 0 56 8).eval env = _ from hld56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRn] at this
    bufW := by
      rw [hrsi1, show fb m0 + BitVec.ofNat 64 32 + 8#64 = fb m0 + BitVec.ofNat 64 40 by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, FillDbl.addr_ofNat_add]]
      have := hw32 (o := 40) (by omega) fun t ht ↦ (l24Writes_find t ht).2.2.1
      rwa [show (Sym.reg .rax).eval env = buf from H.rax] at this
    lenW := by
      rw [hrsi1, show fb m0 + BitVec.ofNat 64 32 + 16#64 = fb m0 + BitVec.ofNat 64 48 by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, FillDbl.addr_ofNat_add]]
      have := hw32 (o := 48) (by omega) fun t ht ↦ (l24Writes_find t ht).2.2.2
      rwa [show (Sym.reg .rcx).eval env = BitVec.ofNat 64 (rOf n) from H.rcx, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hRn] at this
    capPos := by omega
    lenCap := le_rfl
    live := H.bufLive
    cur := fun x hx ↦ FillDbl.eAt_of_agree (H.rows x hx) fun t ht ↦ hs1 _ fun hin ↦ by
      have hb := H.bufBorn (24 * x + t) (by change _ < 24 * rOf n; change x < rOf n at hx; omega)
      rw [← FillDbl.addr_ofNat_add] at hb
      exact gfOff hb (hFsr (by unfold InRange at hin ⊢; omega))
    rcx := by
      rw [hreg1 _ _ hcxL]
      show BinOp.apply .sub .W64 (reg d .rbx) (reg d .r13) = _
      have hr8 : reg m0 .r8 = BitVec.ofNat 64 n := by rw [hndef, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [H.rbx, H.r13, hr8, List.length_drop, ← hpl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
      have h2 : L % 2 ^ 64 = L := Nat.mod_eq_of_lt (by omega)
      have h3 : (n - L) % 2 ^ 64 = n - L := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, h3,
        show Width.W64.bits = 64 from rfl]
      omega
    pointAt := by rw [hrdx1]; exact hrestE
    const := hfT.1.of_agree fun i hi ↦ C1.agree_area hFA
      (fun j hj ↦ notRdi hfR (by simp) (FillTab.inRange_add_of_lt hj)) hi
    constAl := by
      have := hfT.2.1
      simp only [show tableAlign ".LCPI761_0" = 16 by decide] at this
      exact this
    outA := by rw [hk1 .rdi (by simp), H.rdi]; exact below hoA hRA
    hdrA := by rw [hrsi1]; exact hdrA
    pointA := by rw [hrdx1]; exact below hrestA hrestFA
    constA := below hfA hFA
    outBuf := by
      rw [hk1 .rdi (by simp), H.rdi]
      exact apartBuf (by omega) hoA.2.1 fun i hi ↦ area_not_gf hRA hi
    hdrBuf := by
      rw [hrsi1]
      exact apartBuf (by omega) hdrA.2.1 fun i hi hg ↦ gfOff hg (hsr32 i hi)
    pointBuf := by
      rw [hrdx1]
      have := Apart.sub_left (o := 24 * L) (apartBuf (by omega) hptA.2.1 fun i hi ↦ area_not_gf hPA hi)
        hptA.2.1 (by omega)
      rwa [show 24 * point.length - 24 * L = 24 * (point.drop L).length by simp; omega] at this
    constBuf := apartBuf (by omega) hfA.2.1 fun i hi ↦ area_not_gf hFA hi
    bufStk := apartBuf (by omega) (by
        unfold NoWrap
        rw [hrsp1', show rspOf m0 - BitVec.ofNat 64 160 - BitVec.ofNat 64 (S - 160) =
          rspOf m0 - BitVec.ofNat 64 S by
            rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 160 + (S - 160) = S by omega],
          EqTabSer.toNat_sub_of hS0]
        omega) hstkNG
    outHdr := by
      rw [hk1 .rdi (by simp), H.rdi, hrsi1]
      exact FoldLadder.Apart.symm' (FoldLadder.Apart.mono' (Apart.sub_left (o := 32) (areaF hoA)
        hfnw (by omega)) (by omega) le_rfl) }
  refine call_leafS (l := Field.MultilinearFoldLadder.entryLabel) hpc1
    (hfold (S - 160) σc (rowsFn table point) (point.drop L) buf (rOf n) (rOf n))
    hfpre (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st h ↦ .done _ (hR _ h)
  obtain ⟨hsv2, hdf2, hval2, σ2, Ff, hl2⟩ := hpost
  set m2 := st2.data with hm2def
  rw [hk1 .rdi (by simp), H.rdi] at hval2 Ff
  have hscm : ∀ {q : BitVec 64}, scratch m1 (S - 160) q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrsp1, hfbN]; omega), hrsp1, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hbufG : ∀ {q : BitVec 64}, InRange buf (24 * rOf n) q → Gf σ X sc.lines m0 q := fun {q} hq ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact H.bufBorn j hj
  have hdj : σc.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := C1.frame.2.2.1.2.1
  have C2 : CRun rt S σ X sc.lines m0 σ2 Lc m2 := C1.step Ff
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl (.inl (hscm hq))
      · exact .inl (.inr (.inl hq))
      · exact .inl (wc_of_gf (hbufG hq)))
    (fun q hq ↦ .inl (hbufG hq))
    (fun q hq ↦ by
      have hb : ¬ InRange buf (24 * rOf n) q := fun hb ↦
        C1.gf_not_shared hd0 (hbufG hb) (fun i hi hl ↦ H.bufLines i hi q hl hb) hq
      refine ⟨fun hw ↦ ?_, hb⟩
      rcases hw with hw | hw | hw
      · exact C1.shared_off hrt hshS hq (FillTab.scratchRet_of_scratch (hscm hw))
      · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hw
        exact C1.area_not_shared hRA hj hq
      · exact hb hw)
    (fun b hb hpos hl ↦ by
      rw [hl2]
      refine (List.mem_erase_of_ne fun e ↦ ?_).mpr (C1.live b hb hpos hl)
      have := H.bufBorn 0 hN
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact live_not_gf hrt hd0 hb hpos hl (by rw [e]; exact this))
    (fun i hi hpos ↦ by
      rw [hl2]
      have hli := (C1.disp.tls i hi).2.1 hpos
      refine (List.mem_erase_of_ne fun e ↦ ?_).mpr hli
      have hin : InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 (lineBlock (Lc i)).1 := by
        have := FillTab.inRange_add_of_lt (a := (lineBlock (Lc i)).1) (n := (lineBlock (Lc i)).2)
          (i := 0) (by rw [e]; exact hN)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      refine H.bufLines i hi _ hin ?_
      rw [e]
      have := FillTab.inRange_add_of_lt (a := buf) (n := 24 * rOf n) (i := 0) hN
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  -- The frame above offset `56`, as at `L24`.
  have keep2 : ∀ {q : BitVec 64}, Rs - 104 ≤ q.toNat → q.toNat < Rs + 8 → m2.dmem.get? q = d.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      rw [KeccakGkr.Frame.get_eq Ff (C1.stack_own hrt hshS hq) (fun hw ↦ ?_) (fun hb ↦ gfOff (hbufG hb) hq)
        (C1.frame.1 _ (stack_mapped hrt hq))]
      · exact hs1 _ fun hin ↦ by
          rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hin
          omega
      rcases hw with hw | hw | hw
      · rw [KeccakGkr.scratch_iff (by rw [hrsp1, hfbN]; omega), hrsp1, hfbN] at hw
        omega
      · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hw
        exact hRA.2.2.1 j hj hq
      · exact gfOff (hbufG hw) hq
  have kw : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 168 → WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h56 h168 hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have := hfbo (o + i) (by omega)
    exact keep2 (by omega) (by omega)
  have hbufNot : (buf, 24 * rOf n) ∉ σ2.live := by
    rw [hl2]; exact not_mem_erase hdj hN
  have he : 2 ^ point.length / 2 ^ lowOf point.length = rOf n := by
    rw [← hpl]; exact Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) hRP.symm
  refine cont σ2 st2 {
    pc := hpc2
    rsp := by show rspOf m2 = _; rw [hrsp2, hrsp1]
    df := hdf2
    push := fun j hj ↦ kw (by omega) (by omega) (H.push j hj)
    ret := fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j := EqTabSer.toNat_add (by omega)
      rw [keep2 (by omega) (by omega)]
      exact H.ret j hj
    w72 := kw (by omega) (by omega) H.w72
    w80 := kw (by omega) (by omega) H.w80
    run := C2
    nl := ((H.nl.trans (NewLiveIn.of_sub (e := []) fun b hb ↦ by
        rw [hl2] at hb; exact .inl (List.mem_of_mem_erase hb))).weaken fun b hb hl ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact List.mem_singleton_self _
      · exact absurd hl hbufNot)
    pLive := by rw [hl2]; exact (List.mem_erase_of_ne H.pBuf).mpr H.pLive
    pBorn := H.pBorn
    pLines := H.pLines
    val := by
      rw [mleValue_ge3 _ _ (by omega)]
      have e2 : lowOf point.length = L := by rw [← hpl]
      change EAt m2.dmem (reg m0 .rdi) (ProverAsm.Mle.foldLadder (rowsFn table point)
        (2 ^ point.length / 2 ^ lowOf point.length) (point.drop (lowOf point.length)))
      rw [he, e2]
      exact hval2 }

end

end ProverX64V3Clmul.Mle.MleEval
