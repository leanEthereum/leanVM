module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Task.Kit

/-!
# `mle_eval` with three or more coordinates, on any thread: the call of `packed_eq` (x86-64)

`call_task`: from `L11` (25, `wC`), `packed_eq` on the point's first `L = min(|point|, 10)`
coordinates, below its parallel length, so without a dispatch (`PackedEq.PackSerSpec`), to the return at
35 (`At35`) with `packed_eq`'s block `p` live, or to an allocation failure.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.SerialRun
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre mleEvalTables)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Born)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.Mle.PackedEq (PackSerPre PackSerSpec)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- **At 35, back from `packed_eq`**: RSP the frame's base plus `8`; `|point|` in RBX, the table in R12, `L` in
R13, its length in R15; the pushes and the entry's return address in place; the result at `24`, the point at
`16` and `packed_eq`'s `Vec` `(W, p, W)` at `72` in the frame; the run's state, `p`'s block the only one newly
live; the weights at `p`. -/
structure At35 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (point : List E) (m0 : MachineData)
    (σc : RtState) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : reg st.data .rsp = fb m0 + 8#64
  rbx : reg st.data .rbx = reg m0 .r8
  r12 : reg st.data .r12 = reg m0 .rsi
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lowOf (reg m0 .r8).toNat)
  r15 : reg st.data .r15 = reg m0 .rdx
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w16 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rcx).toNat
  w24 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 24) 8 (reg m0 .rdi).toNat
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  w88 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 88) 8 (wOf (reg m0 .r8).toNat)
  run : Run rt S σ m0 σc st.data
  live : σc.live = (p, 192 * wOf (reg m0 .r8).toNat) :: σ.live
  wts : weightsAt st.data.dmem p (wOf (reg m0 .r8).toNat) =
    ProverAsm.Mle.packedEq 0 (point.take (lowOf (reg m0 .r8).toNat))
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Born σ m0 (p + BitVec.ofNat 64 i)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {table : List K} {point : List E}
  {m0 : MachineData}

/-- **`fill_eq_doubling`'s constants**, from `mle_eval`'s tables. -/
theorem task_consts (h : MleEvalTaskPre rt S σ table point m0) :
    (WordAt m0.dmem (addrOf oneConst) 16 1 ∧ FoldLadder.Area S σ m0 (addrOf oneConst) 16 ∧
      Apart (addrOf oneConst) 16 (reg m0 .rdi) 24) ∧
    (WordAt m0.dmem (addrOf spill32) 32 spill32Word ∧ (addrOf spill32).toNat % 32 = 0 ∧
      FoldLadder.Area S σ m0 (addrOf spill32) 32 ∧ Apart (addrOf spill32) 32 (reg m0 .rdi) 24) ∧
    WordAt m0.dmem (addrOf spill16) 16 spillWord ∧ (addrOf spill16).toNat % 16 = 0 ∧
      FoldLadder.Area S σ m0 (addrOf spill16) 16 ∧ Apart (addrOf spill16) 16 (reg m0 .rdi) 24 := by
  have ht : TablesAt m0 S mleEvalTables := h.2.2.2.2.2.2.2.2.2.2.1
  have hm1 : (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51",
    LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) ∈ mleEvalTables := by simp [mleEvalTables]
  have hm32 : (".LCPI758_0", layersShuffleBytes) ∈ mleEvalTables := by simp [mleEvalTables]
  have hm16 : (".LCPI758_1", reduceShuffleBytes) ∈ mleEvalTables := by simp [mleEvalTables]
  have hT1 := ht _ hm1
  have hw32 := tableWord ht hm32
  have hw16 := tableWord ht hm16
  rw [bytesVal_layers] at hw32
  rw [bytesVal_spill16] at hw16
  have hl32 : layersShuffleBytes.length = 32 := by decide
  have hl16 : reduceShuffleBytes.length = 16 := by decide
  have hl1 : (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 (0 : UInt8)).length = 24 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  rw [hl32] at hw32
  rw [hl16] at hw16
  have h1 := areaConst h hm1 (by rw [hl1]; decide)
  have h32 := areaConst h hm32 (by rw [hl32]; decide)
  have h16 := areaConst h hm16 (by rw [hl16]; decide)
  rw [hl1] at h1
  rw [hl32] at h32
  rw [hl16] at h16
  refine ⟨⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, Area.take h1.1 (by decide),
      FoldLadder.Apart.mono' h1.2 (by decide) le_rfl⟩,
    ⟨hw32.1, by have := hw32.2.1; rwa [show tableAlign ".LCPI758_0" = 32 by decide] at this, h32⟩,
    hw16.1, by have := hw16.2.1; rwa [show tableAlign ".LCPI758_1" = 16 by decide] at this, h16⟩
  rw [show addrOf oneConst = (Kraken.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec from rfl,
    hT1.1.1 i (by rw [hl1]; omega), PackedEq.one_bytes i hi]

end

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {table : List K} {point : List E}
  {m0 : MachineData}

/-- **The call of `packed_eq`**: from `L11`, the machine reaches 35 (`At35`) or an allocation failure. -/
theorem call_task (hp : Placed code k) (hPE : PackSerSpec rt Sc) (hS : taskStack Sc ≤ S)
    (hpre : MleEvalTaskPre rt S σ table point m0)
    {st : MachineState} (H : AtHead k m0 25 st) (hn3 : 3 ≤ (reg m0 .r8).toNat)
    {R : MachineState → Prop} (hR : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ σc p st', At35 k rt S σ point m0 σc p st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  unfold taskStack at hS
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, -, -, hpt, hpl, -, -, -, -⟩ := hpre0
  have g : Geo S m0 := geo hrt.1 (by omega)
  have hRS := g.hS
  have hR8 := g.hR
  have hR160 := g.hF
  have hfbN := g.fbN
  set n := (reg m0 .r8).toNat with hndef
  have hoA := areaOut hpre
  obtain ⟨hptA, hptO⟩ := areaPoint hpre (by omega)
  -- The walk from `L11`.
  set d := st.data with hd'
  let env : Env := Env.ofMachine d [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 35)).toBitVec
  obtain ⟨hwf, hm⟩ : env.WFRo ∧ Match env callS d := env_call g hal (fun q hq ↦ H.kept q (stack_mapped hrt hq)) H.rsp _
  obtain ⟨hmC, hspC, hdiC, hsiC, hdxC, h13C, hkC⟩ := c_out
  refine walk_then hp wC hwf (by simp [AllOf, Stop.RetOk, env]) H.pc hm ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  set mc := st1.data with hmcdef
  have hreg1 : ∀ r v, wC.S0.reg r = some v → reg mc r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hreg1 _ _ hspC).trans fb_zero
  have hcin : ∀ w ∈ wC.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by rw [hmC]; decide
  have hs1 : SameOutside d.dmem mc.dmem (InRange (fb m0) 32) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      obtain ⟨hr, hwn⟩ := hcin w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      omega)
  have hkc : Kept m0.dmem mc.dmem := fun q h ↦ hm1.kept_ro hwf q (H.kept q h)
  have hin32 : ∀ {q : BitVec 64}, InRange (fb m0) 32 q →
      (rspOf m0).toNat - 160 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 128 := fun {q} h ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
    omega
  have hsame : SameOutside m0.dmem mc.dmem (InRange (fb m0) 160) := fun q hq ↦
    (hs1 q fun h ↦ hq (by
      have := hin32 h
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      omega)).trans (H.same q hq)
  have C1 : Run rt S σ m0 σ mc := run_of_frame
    (frame_writes (d := 160) (n := 160) hrt hkc hsame le_rfl (by omega)) fun q hq ↦ .inl hq
  have hrspc' : rspOf mc = rspOf m0 - BitVec.ofNat 64 160 := hrspc
  have hrtc : RtPre rt (S - 160) σ mc := Run.rtPre C1 hrt hrspc' (by omega)
  -- The point's first `L` coordinates.
  set lv := lowOf n with hlv
  have hlvle : lv ≤ point.length := by rw [← hpl]; exact Nat.min_le_left _ _
  have hlv3 : 3 ≤ lv := by simp only [hlv, lowOf]; omega
  have hlv10 : lv ≤ 10 := Nat.min_le_right _ _
  have hlen : (point.take lv).length = lv := by rw [List.length_take]; exact Nat.min_eq_left hlvle
  have hlvS : lvS.eval env = BitVec.ofNat 64 lv := by
    simp only [lvS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    show (if BitVec.ult (reg d .rbx) (BitVec.ofNat 64 10) = true then reg d .rbx else BitVec.ofNat 64 10) = _
    rw [H.rbx]
    have hr8 : reg m0 .r8 = BitVec.ofNat 64 n := by rw [hndef, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hr8]
    have hn64 : n < 2 ^ 64 := by have := (reg m0 .r8).isLt; omega
    by_cases h10 : n < 10
    · rw [ite_eq_left (by simp [BitVec.ult]; omega)]
      congr 1; simp [hlv, lowOf]; omega
    · rw [ite_eq_right (by simp [BitVec.ult]; omega)]
      congr 1; simp [hlv, lowOf]; omega
  have ag : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → Apart a n' (reg m0 .rdi) 24 →
      ∀ i < n', mc.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun hA hap ↦ Run.agree C1 hrt hoA.2.1 hA hap
  have below : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' →
      FoldLadder.Area (S - 160) σ mc a n' := fun hA ↦
    Area.below hA hRS C1 hrspc' (by omega) fun _ _ h ↦ h
  have hpt' : BytesAt mc.dmem (reg m0 .rcx) (point.flatMap E.toBytes) := fun i hi ↦ by
    rw [ag hptA hptO i (by
      rwa [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_E] at hi)]
    exact hpt i hi
  obtain ⟨⟨hone, honeA, honeO⟩, ⟨hs32, hs32Al, hs32A, hs32O⟩, hs16, hs16Al, hs16A, hs16O⟩ :=
    task_consts hpre
  have hrsi1 : reg mc .rsi = reg m0 .rcx := (hreg1 _ _ hsiC).trans (H.regs .rcx (by simp))
  have hout : reg mc .rdi = fb m0 + BitVec.ofNat 64 72 := by rw [hreg1 _ _ hdiC]; rfl
  -- The `Vec` is on the stack, so apart from the areas.
  have apV : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' →
      Apart a n' (reg mc .rdi) 24 := fun {a n'} hA ↦ by
    have hap := hA.2.2.1
    have ho := g.fbo 72 (by omega)
    rw [hout]
    unfold Apart at hap ⊢
    rw [EqTabSer.toNat_sub_of hRS] at hap
    omega
  have hPP : PackSerPre rt (S - 160) Sc σ (point.take lv) mc := {
    rt := hrtc
    df := hm1.df.trans (H.df.trans hdf0)
    hS := by omega
    hSc := by omega
    len3 := by rw [hlen]; exact hlv3
    len16 := by rw [hlen]; omega
    rdx := by rw [hreg1 _ _ hdxC, hlvS, hlen]
    rAt := by rw [hrsi1]; exact EsAt.take (esAt_of_flatMap hptA.2.1 hpt') lv
    rA := by rw [hrsi1]; exact below (Area.take hptA (by omega))
    out := by rw [hout]; exact frame_area C1 hrt (by omega) hrspc (by omega) (by omega) (by omega)
    one := hone.of_agree (ag honeA honeO)
    oneA := below honeA
    s32 := hs32.of_agree (ag hs32A hs32O)
    s32Al := hs32Al
    s32A := below hs32A
    s16 := hs16.of_agree (ag hs16A hs16O)
    s16Al := hs16Al
    s16A := below hs16A
    apR := by rw [hrsi1]; exact apV (Area.take hptA (by omega))
    apOne := apV honeA
    ap32 := apV hs32A
    ap16 := apV hs16A }
  have hfind : ∀ t < 8, findWrite 0 (16 + t) wC.S0.mem = some (.reg .rcx, t) ∧
      findWrite 0 (24 + t) wC.S0.mem = some (.reg .rdi, t) := by rw [hmC]; decide
  refine call_leafS (l := Field.MultilinearPackedEq.entryLabel) hpc1 (hPE (S - 160) σ (point.take lv)) hPP
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st h ↦ .done _ (hR _ h)
  obtain ⟨hsv2, hdf2, σp, p, Fp, h0, h8, h16, hwts, -, -, hlive, hborn⟩ := hpost
  set m2 := st2.data with hm2def
  have hW : 2 ^ (point.take lv).length / 8 = wOf n := by rw [hlen]
  rw [hW] at h0 h16 hwts hlive hborn
  rw [show reg st1.data .rdi = _ from hout] at h0 h8 h16 Fp
  have hscr : ∀ {q : BitVec 64}, scratch mc (S - 160) q →
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 160 := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    omega
  have hvec : ∀ {q : BitVec 64}, InRange (fb m0 + BitVec.ofNat 64 72) 24 q →
      (rspOf m0).toNat - 88 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 := fun {q} hq ↦ by
    rw [Runtime.inRange_iff (by rw [g.fbo 72 (by omega)]; omega), g.fbo 72 (by omega)] at hq
    omega
  have C2 : Run rt S σ m0 σp m2 := Run.step C1 Fp (fun q hq ↦ .inl (g.s.mpr (by
      rcases hq with hq | hq
      · have := hscr hq; omega
      · have := hvec hq; omega))) fun _ h ↦ h.elim
  -- The frame past its offset `8`, but `packed_eq`'s `Vec`, is as at the call.
  have keepF : ∀ q : BitVec 64, (rspOf m0).toNat - 152 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      ¬ ((rspOf m0).toNat - 88 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64) →
      m2.dmem.get? q = mc.dmem.get? q := fun q h1 h2 h3 ↦ by
    have hq : scratchRet m0 S q := g.sr.mpr ⟨by omega, h2⟩
    refine KeccakGkr.Frame.get_eq Fp (Run.stack_own C1 hrt hq) (fun hw ↦ ?_) id
      (hkc _ (stack_mapped hrt hq))
    rcases hw with hw | hw
    · have := hscr hw; omega
    · exact h3 (hvec hw)
  have keepW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 168 → (o + 8 ≤ 72 ∨ 96 ≤ o) →
      WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} h8' h168 hout' hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have := g.fbo (o + i) (by omega)
      exact keepF _ (by omega) (by omega) (by omega)
  have wspill : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 168 → (∀ t < 8, findWrite 0 (o + t) wC.S0.mem = some (v, t)) →
      WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hf ↦
    FillDbl.wordAt_of_find (q := 0) hm1 rfl ho hf
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg mc q :=
    fun q hq ↦ hsv2.regs q (hcs q hq)
  have hkc' : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg mc q = reg d q := fun q hq ↦
    reg_of_keepsAll hreg1 hkC hq
  refine cont σp p st2 {
    pc := hpc2
    rsp := by show rspOf m2 = _; rw [hrsp2, hrspc]
    rbx := (hreg2 .rbx (by simp)).trans ((hkc' .rbx (by simp)).trans H.rbx)
    r12 := (hreg2 .r12 (by simp)).trans ((hkc' .r12 (by simp)).trans H.r12)
    r13 := (hreg2 .r13 (by simp)).trans ((hreg1 _ _ h13C).trans hlvS)
    r15 := (hreg2 .r15 (by simp)).trans ((hkc' .r15 (by simp)).trans H.r15)
    df := hdf2
    push := fun j hj ↦ keepW (by omega) (by omega) (by omega) ((H.push j hj).of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      refine hs1 _ fun hin ↦ ?_
      have := hin32 hin
      have := g.fbo (112 + 8 * j + i) (by omega)
      omega)
    ret := fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j :=
        EqTabSer.toNat_add (by omega)
      rw [keepF _ (by omega) (by omega) (by omega), hs1 _ fun hin ↦ by have := hin32 hin; omega]
      exact H.same _ fun hin ↦ by
        rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hin
        omega
    w16 := by
      have := keepW (by omega) (by omega) (by omega) (wspill (o := 16) (by omega) fun t ht ↦ (hfind t ht).1)
      rwa [show (Sym.reg .rcx).eval env = reg m0 .rcx from H.regs .rcx (by simp)] at this
    w24 := by
      have := keepW (by omega) (by omega) (by omega) (wspill (o := 24) (by omega) fun t ht ↦ (hfind t ht).2)
      rwa [show (Sym.reg .rdi).eval env = reg m0 .rdi from H.regs .rdi (by simp)] at this
    w72 := h0
    w80 := by
      rw [show fb m0 + BitVec.ofNat 64 80 = fb m0 + BitVec.ofNat 64 72 + 8#64 by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, FillDbl.addr_ofNat_add]]
      exact h8
    w88 := by
      rw [show fb m0 + BitVec.ofNat 64 88 = fb m0 + BitVec.ofNat 64 72 + 16#64 by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, FillDbl.addr_ofNat_add]]
      exact h16
    run := C2
    live := hlive
    wts := hwts
    pBorn := fun i hi ↦ Run.born C1 (hborn i hi) }

end

end ProverX64V3Clmul.Mle.MleEval.Task
