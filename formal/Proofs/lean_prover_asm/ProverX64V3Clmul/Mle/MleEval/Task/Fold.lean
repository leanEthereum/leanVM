module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Task.Rows

/-!
# `mle_eval` with three or more coordinates, on any thread: `fold_ladder` (x86-64)

`fold_task`: from `L24` (247, `At247`), `fold_ladder(out, &vec, point[L..])` folds the rows by the
remaining coordinates into the result and frees `buf`, to 261 (`At261`) with the value at the result. As
`fold_c`, without a dispatch's shared memory in the run.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.SerialRun
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre mleEvalTables mleValue)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Born)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FoldLadder (FoldPre FoldPost FoldLadderSpec)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- **At 261, back from `fold_ladder`**: RSP the frame's base plus `8`; the pushes, the entry's return address and
`packed_eq`'s `Vec` `(W, p, ·)` at `72` in the frame; the run's state, `p`'s block the only one newly live; the
value at the result. -/
structure At261 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E)
    (m0 : MachineData) (σc : RtState) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 261)
  rsp : reg st.data .rsp = fb m0 + 8#64
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  run : Run rt S σ m0 σc st.data
  live : σc.live = (p, 192 * wOf (reg m0 .r8).toNat) :: σ.live
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Born σ m0 (p + BitVec.ofNat 64 i)
  val : EAt st.data.dmem (reg m0 .rdi) (mleValue table point)

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {table : List K} {point : List E}
  {m0 : MachineData} {p buf : BitVec 64}

/-- **`fold_ladder` on the rows**: from `L24`, to 261 (`At261`). -/
theorem fold_task (hp : Placed code k) (hfold : FoldLadderSpec rt Sc) (hS : taskStack Sc ≤ S)
    (hpre : MleEvalTaskPre rt S σ table point m0) {st : MachineState}
    (H : At247 k rt S σ table point m0 σc p buf st) (hn3 : 3 ≤ (reg m0 .r8).toNat) {R : MachineState → Prop}
    (cont : ∀ σc' st', At261 k rt S σ table point m0 σc' p st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  unfold taskStack at hS
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, -, -, -, hpt, hpl, hle, -, htabs, -⟩ := hpre0
  have g : Geo S m0 := geo hrt.1 (by omega)
  have hS0 := g.hS
  have hR8 := g.hR
  have hR160 := g.hF
  have hfbN := g.fbN
  have hfnw := g.fnw
  have hfbo := g.fbo
  set Rs := (rspOf m0).toNat with hRs
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 := g.sr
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
  have hbufLive : (buf, 24 * rOf n) ∈ σc.live := by rw [H.live]; exact List.mem_cons_self
  -- The walk from `L24`: the `Vec` header, `fold_ladder`.
  set d := st.data with hd
  let env : Env := Env.ofMachine d [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 261)).toBitVec
  obtain ⟨hwf, hm⟩ : env.WFRo ∧ Match env callS d := env_call g hal (Run.stack_kept H.run hrt) H.rsp _
  obtain ⟨hmL, hspL, hsiL, hdxL, hcxL, hkL⟩ := l24_out
  refine walk_then hp wL24 hwf (by simp [AllOf, Stop.RetOk, env]) H.pc hm ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  set m1 := st1.data with hm1def
  have hreg1 : ∀ r v, wL24.S0.reg r = some v → reg m1 r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hk1 : ∀ q ∈ [Reg64.rdi, .rbp, .r12, .r13, .r14, .r15], reg m1 q = reg d q := fun q hq ↦
    reg_of_keepsAll hreg1 hkL hq
  have hrsp1 : rspOf m1 = fb m0 := (hreg1 _ _ hspL).trans fb_zero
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
  have C1 : Run rt S σ m0 σc m1 := Run.walk H.run hrt hkd1 hs1 fun q hq ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrsp1' : rspOf m1 = rspOf m0 - BitVec.ofNat 64 160 := hrsp1
  have hrt1 : RtPre rt (S - 160) σc m1 := Run.rtPre C1 hrt hrsp1' (by omega)
  -- The regions the call reads.
  have hfT := tableWord htabs (l := ".LCPI761_0") (bs := reduceShuffleBytes) (by simp [mleEvalTables])
  rw [bytesVal_reduceShuffle] at hfT
  have hoA := areaOut hpre
  obtain ⟨hptA, hptO⟩ := areaPoint hpre (by omega)
  obtain ⟨hfA, hfO⟩ : FoldLadder.Area S σ m0 (addrOf FoldLadder.foldConst) 16 ∧
      Apart (addrOf FoldLadder.foldConst) 16 (reg m0 .rdi) 24 :=
    areaConst hpre (l := ".LCPI761_0") (bs := reduceShuffleBytes) (by simp [mleEvalTables]) (by decide)
  have areaF : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → Apart (fb m0) 168 a n' :=
    fun {a n'} h ↦ by
      have hap := h.2.2.1
      unfold Apart at hap ⊢
      rw [EqTabSer.toNat_sub_of hS0] at hap
      rw [hfbN]
      omega
  have below : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' →
      FoldLadder.Area (S - 160) σc m1 a n' := fun h ↦
    Area.below h hS0 C1 hrsp1' (by omega) fun _ _ h ↦ h
  have apartBuf : ∀ {a : BitVec 64} {n' : Nat}, 0 < n' → NoWrap a n' →
      (∀ i < n', ¬ Born σ m0 (a + BitVec.ofNat 64 i)) → Apart a n' buf (24 * rOf n) :=
    fun hn' hnw hng ↦ apart_born hn' hN hnw hng H.bufBorn
  -- The point's coordinates past the first `L`.
  have hLp : L ≤ point.length := by omega
  have hrestA : FoldLadder.Area S σ m0 (reg m0 .rcx + BitVec.ofNat 64 (24 * L)) (24 * (point.drop L).length) := by
    have := Area.sub (o := 24 * L) hptA (by omega)
    rwa [show 24 * point.length - 24 * L = 24 * (point.drop L).length by simp; omega] at this
  have hptE : EqEval.EsAt m0.dmem (reg m0 .rcx) point := esAt_of_flatMap hptA.2.1 hpt
  have hagP : ∀ i < 24 * point.length, m1.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) := Run.agree C1 hrt hoA.2.1 hptA hptO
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
    rw [FillDbl.addr_ofNat_add]; exact g.fsr (FillTab.inRange_add_of_lt (by omega))
  have hdrA : FoldLadder.Area (S - 160) σc m1 (fb m0 + BitVec.ofNat 64 32) 24 :=
    frame_area C1 hrt (by omega) hrsp1 (by omega) (by omega) (by omega)
  have hstkNG : ∀ i < S - 160 + 8, ¬ Born σ m0 (rspOf m1 - BitVec.ofNat 64 (S - 160) + BitVec.ofNat 64 i) :=
    fun i hi ↦ stack_not_born hrt (by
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
    lenPos := by omega
    lenCap := le_rfl
    live := hbufLive
    cur := fun x hx ↦ FillDbl.eAt_of_agree (H.rows x hx) fun t ht ↦ hs1 _ fun hin ↦ by
      have hb := H.bufBorn (24 * x + t) (by change _ < 24 * rOf n; change x < rOf n at hx; omega)
      rw [← FillDbl.addr_ofNat_add] at hb
      exact stack_not_born hrt (g.fsr (by unfold InRange at hin ⊢; omega)) hb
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
    const := (show WordAt m0.dmem (addrOf FoldLadder.foldConst) 16 mleConstWord from hfT.1).of_agree
      (Run.agree C1 hrt hoA.2.1 hfA hfO)
    constAl := by
      have := hfT.2.1
      simp only [show tableAlign ".LCPI761_0" = 16 by decide] at this
      exact this
    outA := by rw [hk1 .rdi (by simp), H.rdi]; exact below hoA
    hdrA := by rw [hrsi1]; exact hdrA
    pointA := by rw [hrdx1]; exact below hrestA
    constA := below hfA
    outBuf := by
      rw [hk1 .rdi (by simp), H.rdi]
      exact apartBuf (by omega) hoA.2.1 fun i hi ↦ area_not_born hoA hi
    hdrBuf := by
      rw [hrsi1]
      exact apartBuf (by omega) hdrA.2.1 fun i hi ↦ stack_not_born hrt (hsr32 i hi)
    pointBuf := by
      rw [hrdx1]
      have := Apart.sub_left (o := 24 * L) (apartBuf (by omega) hptA.2.1 fun i hi ↦ area_not_born hptA hi)
        hptA.2.1 (by omega)
      rwa [show 24 * point.length - 24 * L = 24 * (point.drop L).length by simp; omega] at this
    constBuf := apartBuf (by omega) hfA.2.1 fun i hi ↦ area_not_born hfA hi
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
  refine call_leaf (l := Field.MultilinearFoldLadder.entryLabel) hpc1
    (hfold (S - 160) σc (rowsFn table point) (point.drop L) buf (rOf n) (rOf n))
    hfpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨-, hdf2, -, hval2, σ2, Ff, hl2⟩ := hpost
  set m2 := st2.data with hm2def
  rw [hk1 .rdi (by simp), H.rdi] at hval2 Ff
  have hscm : ∀ {q : BitVec 64}, scratch m1 (S - 160) q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrsp1, hfbN]; omega), hrsp1, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hbufB : ∀ {q : BitVec 64}, InRange buf (24 * rOf n) q → Born σ m0 q := fun {q} hq ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact H.bufBorn j hj
  have C2 : Run rt S σ m0 σ2 m2 := Run.step C1 Ff
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl (hscm hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (hbufB hq))) fun q hq ↦ hbufB hq
  -- The frame above offset `56`, as at `L24`.
  have keep2 : ∀ {q : BitVec 64}, Rs - 104 ≤ q.toNat → q.toNat < Rs + 8 → m2.dmem.get? q = d.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      have hnb := stack_not_born hrt hq
      rw [KeccakGkr.Frame.get_eq Ff (Run.stack_own C1 hrt hq) (fun hw ↦ ?_) (fun hb ↦ hnb (hbufB hb))
        (Run.stack_kept C1 hrt _ hq)]
      · exact hs1 _ fun hin ↦ by
          rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hin
          omega
      rcases hw with hw | hw | hw
      · rw [KeccakGkr.scratch_iff (by rw [hrsp1, hfbN]; omega), hrsp1, hfbN] at hw
        omega
      · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hw
        exact area_off hoA hrt.1 j hj hq
      · exact hnb (hbufB hw)
  have kw : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 168 → WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h56 h168 hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have := hfbo (o + i) (by omega)
    exact keep2 (by omega) (by omega)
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
    live := by rw [hl2, H.live, List.erase_cons_head]
    pBorn := H.pBorn
    val := by
      rw [mleValue_ge3 _ _ (by omega)]
      have e2 : lowOf point.length = L := by rw [← hpl]
      change EAt m2.dmem (reg m0 .rdi) (ProverAsm.Mle.foldLadder (rowsFn table point)
        (2 ^ point.length / 2 ^ lowOf point.length) (point.drop (lowOf point.length)))
      rw [he, e2]
      exact hval2 }

end

end ProverX64V3Clmul.Mle.MleEval.Task
