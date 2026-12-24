module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.CRun
public import ProverX64V3Clmul.Mle.MleEval.Kit
public import ProverX64V3Clmul.Mle.PackedEq.Call

/-!
# `mle_eval` with three or more coordinates: the call of `packed_eq` (x86-64)

From `L11` (25, `wC`): `L = min(|point|, 10)`, the result and the point spilled at `16(%rsp)` and
`8(%rsp)`, `packed_eq(&low, point[..L])` with `low` the `Vec` at `64(%rsp)` (the frame's offset
`72`). The call runs from the frame's base, `160` below the entry's RSP, with the `S - 160` bytes
below it (`PackedEq.CallAt`, `PackedEq.pre_of_call`), and may dispatch (`fill_eq_table`).
`packed_call` takes the machine to the return at 35 (`AtC35`), with the run's state from the entry
(`CRun`) and `packed_eq`'s block `p` of `W = 2^L / 8` weight blocks, or to a stop.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue length_flatMap_E)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp Born Gf)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec PackedEqPost CallAt)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- `L = min(|point|, MLE_LOW_VARS)`: the low `eq` table's coordinates. -/
abbrev lowOf (n : Nat) : Nat := min n 10

/-- `packed_eq`'s weight blocks: `2^L / 8`. -/
abbrev wOf (n : Nat) : Nat := 2 ^ lowOf n / 8

/-- `mle_eval`'s stack with three or more coordinates: its frame's `160` and, below it, the
deepest callee's, `fill_eq_table` under `packed_eq` on at most `10` coordinates. -/
def evalStack (Sc : Nat) : Nat := 1600 + Sc

/-- **At 35, back from `packed_eq`**: RSP the frame's base plus `8`; `|point|` in RBX, the table in
R12, `L` in R13, its length in R15; the pushes and the entry's return address in place; the
result at `24`, the point at `16` and `packed_eq`'s `Vec` `(W, p, W)` at `72` in the frame; the
run's state from the entry (`CRun`) with the lines `Lc`, no block newly live but `p`'s; the
weights at `p` `packed_eq`'s; `p` live, `64`-aligned, made of bytes the runtime owned, unmapped
ones or old lines, apart from the new lines. -/
structure AtC35 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (L0 : Nat → BitVec 64 × Nat) (point : List E) (m0 : MachineData) (σc : RtState)
    (Lc : Nat → BitVec 64 × Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : reg st.data .rsp = fb m0 + 8#64
  rbx : reg st.data .rbx = reg m0 .r8
  r12 : reg st.data .r12 = reg m0 .rsi
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lowOf (reg m0 .r8).toNat)
  r15 : reg st.data .r15 = reg m0 .rdx
  df : st.data.df = false
  len : (reg m0 .rdx).toNat = 2 ^ (reg m0 .r8).toNat
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w16 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rcx).toNat
  w24 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 24) 8 (reg m0 .rdi).toNat
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  w88 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 88) 8 (wOf (reg m0 .r8).toNat)
  run : CRun rt S σ X L0 m0 σc Lc st.data
  nl : NewLiveIn σ σc X.T L0 Lc [(p, 192 * wOf (reg m0 .r8).toNat)]
  wts : weightsAt st.data.dmem p (wOf (reg m0 .r8).toNat) =
    ProverAsm.Mle.packedEq 0 (point.take (lowOf (reg m0 .r8).toNat))
  p0 : p ≠ 0
  pAl : p.toNat % 64 = 0
  pLive : (p, 192 * wOf (reg m0 .r8).toNat) ∈ σc.live
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Gf σ X L0 m0 (p + BitVec.ofNat 64 i)
  pLines : ∀ i < X.T, ∀ q, InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 q →
    ¬ InRange p (192 * wOf (reg m0 .r8).toNat) q

end

public section

theorem wOf_pos {n : Nat} (h : 3 ≤ n) : 0 < wOf n := by
  unfold wOf lowOf
  have : 2 ^ 3 ≤ 2 ^ min n 10 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem lowOf_len {point : List E} : (point.take (lowOf point.length)).length = lowOf point.length := by
  simp [lowOf]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData} {w0 : Nat}

/-- **The call of `packed_eq`**: from `L11`, under `packed_eq`'s contract for the dispatch of the
worker `w0` at `cell`, the machine reaches 35 (`AtC35`) or a stop. -/
theorem packed_call (hp : Placed code k) (hPE : PackedEqSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hS : evalStack Sc ≤ S) (hSc : 160 ≤ Sc)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    (hw0 : WordAt m0.dmem cell 8 w0) (hlt : w0 < T)
    {st : MachineState} (H : AtHead k m0 25 st) (hn3 : 3 ≤ (reg m0 .r8).toNat)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ σc Lc p st', AtC35 k rt S σ (mleDisp T pool wp cell w0 sc) sc.lines point m0 σc Lc p st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := hpre.parts
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, -, -, hpt, hpl, hle, -, htab, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre0
  unfold evalStack at hS
  have hst : StackOk m0 S := hrt.1
  obtain ⟨⟨hS0, hR8, hsmap⟩, -, -, hsown, -, -⟩ := id hrt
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
  have hsmap' : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome := fun q hq ↦ by
    have := hsmap _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hFr : ∀ {q : BitVec 64} {o n : Nat}, o + n ≤ 168 → 0 < n → InRange (fb m0 + BitVec.ofNat 64 o) n q →
      Rs - 160 + o ≤ q.toNat ∧ q.toNat < Rs - 160 + o + n := fun {q o n} hon hn h ↦ by
    have ht : (fb m0 + BitVec.ofNat 64 o).toNat = Rs - 160 + o := by
      rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
    rw [Runtime.inRange_iff (by rw [ht]; omega), ht] at h
    exact h
  have hfbo : ∀ o, o < 168 → (fb m0 + BitVec.ofNat 64 o).toNat = Rs - 160 + o := fun o ho ↦ by
    rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
  -- The dispatch's shared bytes are off the stack, so the frame holds none of them.
  have hshS : ∀ q, scratchRet m0 S q → ¬ X.Shared sc.lines m0.dmem q := fun q hq ↦ hP.stack q hq
  have hd := hP.dispAt hw0 hlt
  -- The walk from `L11`.
  set d := st.data with hd'
  let env : Env := Env.ofMachine d [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 35)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨fun i hi ↦ H.kept _ (hst160.2.2 i (by omega)), hfnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm : Match env callS d :=
    match_ofMachine (m := d) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 35)).toBitVec) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg d .rsp = fb m0 + BitVec.ofInt 64 8; rw [H.rsp]; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          hfbo 56 (by omega)]
        omega, trivial⟩ trivial
  obtain ⟨hmC, hspC, hdiC, hsiC, hdxC, h13C, hkC⟩ := c_out
  refine walk_then hp wC hwf (by simp [AllOf, Stop.RetOk, env]) H.pc hm ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  set mc := st1.data with hmcdef
  have hreg1 : ∀ r v, wC.S0.reg r = some v → reg mc r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hreg1 _ _ hspC).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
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
  have hsame : SameOutside m0.dmem mc.dmem (InRange (rspOf m0 - BitVec.ofNat 64 160) 160) := fun q hq ↦
    (hs1 q fun h ↦ hq (by
      have := hFr (o := 0) (n := 32) (by omega) (by omega)
        (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      show InRange (fb m0) 160 q
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      omega)).trans (H.same q hq)
  have hc : CallAt m0 mc S (S - 160) 160 := ⟨by omega, by omega, hrspc, hkc, hsame⟩
  have hrspN : (rspOf mc).toNat = Rs - 160 := by rw [hrspc, hfbN]
  -- The point's first `L` coordinates.
  set n := (reg m0 .r8).toNat with hndef
  have hn : point.length = n := hpl.symm
  set lv := lowOf n with hlv
  have hlvle : lv ≤ point.length := by rw [hn]; exact Nat.min_le_left _ _
  have hlen : (point.take lv).length = lv := by rw [List.length_take]; exact Nat.min_eq_left hlvle
  have hptR := hrg.1 (reg m0 .rcx, 24 * point.length) (by simp [mleRegions])
  have hpt' : BytesAt mc.dmem (reg m0 .rcx) (point.flatMap E.toBytes) := fun i hi ↦ by
    rw [hc.agree hst (Fragment.not_scratchRet_of_offStack hst hptR.1 (FillTab.inRange_add_of_lt
      (by rwa [length_flatMap_E] at hi)))]
    exact hpt i hi
  have hesAt := EsAt.take (esAt_of_flatMap hptR.1.1 hpt') lv
  have hmap : Mapped m0.dmem (reg m0 .rcx) (24 * (point.take lv).length) := fun i hi ↦ by
    have hi' : i < (point.flatMap E.toBytes).length := by rw [length_flatMap_E]; rw [hlen] at hi; omega
    rw [hpt i hi']
    rfl
  have hrA : FillTab.Area S σ X sc.lines m0 (reg m0 .rcx) (24 * (point.take lv).length) :=
    PackedEq.area_of_arg hP (by simp [tlsIndexRegions])
      (by simp only [List.mem_append]; exact .inr FillTab.vtMem_fillEq)
      (by simp only [List.mem_append]; exact .inl FillTab.constMem_tables)
      (r := (reg m0 .rcx, 24 * point.length)) (by simp [mleRegions])
      (by show 0 < 24 * point.length; omega)
      (by show 24 * (point.take lv).length ≤ 24 * point.length; omega) hmap
  obtain ⟨hone, honeA, hs32, hs32Al, hs32A, hs16, hs16Al, hs16A⟩ :=
    PackedEq.consts_of_parts (w0 := w0) hP htab (by simp) (by simp [tlsIndexRegions])
  have hrcx1 : reg mc .rsi = reg m0 .rcx :=
    (hreg1 _ _ hsiC).trans (H.regs .rcx (by simp))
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
  have hlv10 : lv ≤ 10 := Nat.min_le_right _ _
  have hlen' := hlen
  have hpreP := PackedEq.pre_of_call (r := point.take lv) (o := 72) (Sc := Sc) hc
    hrt hd hshS
    (hm1.df.trans (H.df.trans hdf0)) (by rw [hrspN]; omega)
    (by
      rw [hlen]
      unfold EqTab.frameSize FillTab.stackFor FillTab.levelBytes
      have : lv / 10 ≤ 1 := by omega
      have : 240 * (lv / 10 + 1) ≤ 480 := by omega
      omega)
    hSc (by rw [hlen]; omega) (by rw [hreg1 _ _ hdxC, hlvS, hlen])
    (by rw [hrcx1]; exact hesAt) (by rw [hrcx1]; exact hrA)
    (by rw [hreg1 _ _ hdiC]; rfl) (by decide) (by decide)
    hone honeA hs32 hs32Al hs32A hs16 hs16Al hs16A
  have hout : reg mc .rdi = fb m0 + BitVec.ofNat 64 72 := by rw [hreg1 _ _ hdiC]; rfl
  have harrc : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → mc.dmem.get? q = m0.dmem.get? q :=
    fun hT q hq ↦ hc.agree hst fun hs ↦ hshS q hs (Disp.shared_of_array hT hq)
  have hWc : ∀ q, X.W sc.lines mc.dmem q ↔ X.W sc.lines m0.dmem q := Disp.W_congr harrc
  have F0c : Frame rt σ σ (scratch m0 S) (fun _ ↦ False) m0 mc :=
    frame_writes (d := 160) (n := 160) hrt hkc hsame le_rfl (by omega)
  have hfind : ∀ t < 8, findWrite 0 (16 + t) wC.S0.mem = some (.reg .rcx, t) ∧
      findWrite 0 (24 + t) wC.S0.mem = some (.reg .rdi, t) := by rw [hmC]; decide
  refine call_leafS (l := Field.MultilinearPackedEq.entryLabel) hpc1
    (hPE (S - 160) σ sc.lines (X.W sc.lines mc.dmem) (point.take lv)) hpreP
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st h ↦ .done _ (hR _ h)
  obtain ⟨hsv2, hdf2, σp, p, Fp, h0, h8, h16, hwts, hpos, hlive, Lp, hD, hnlA, hnlP, harr, hnl⟩ := hpost
  set m2 := st2.data with hm2def
  have hW : 2 ^ (point.take lv).length / 8 = wOf n := by rw [hlen]
  simp only [hW] at h0 h8 h16 hwts hpos hnlP hnl
  rw [show reg st1.data .rdi = _ from hout] at h0 h8 h16
  -- The frame past its offset `8`, but `packed_eq`'s `Vec`, is as at the call.
  have keepF : ∀ q, Rs - 152 ≤ q.toNat → q.toNat < Rs + 8 → ¬ (Rs - 88 ≤ q.toNat ∧ q.toNat < Rs - 64) →
      m2.dmem.get? q = mc.dmem.get? q := fun q h1 h2 h3 ↦ by
    have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
    refine KeccakGkr.Frame.get_eq Fp (hsown q hq) (fun hw ↦ ?_) (fun ⟨i, hi, hl⟩ ↦
      hshS q hq (.inl (.inr (.inr ⟨i, hi, hl⟩)))) (hkc _ (hsmap' q hq))
    rcases hw with hw | hw | hw
    · rw [KeccakGkr.scratch_iff (by rw [hrspN]; omega), hrspN] at hw
      omega
    · rw [hout, Runtime.inRange_iff (by rw [hfbo 72 (by omega)]; omega), hfbo 72 (by omega)] at hw
      omega
    · exact hshS q hq (.inl ((hWc q).mp hw))
  have keepW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 168 → (o + 8 ≤ 72 ∨ 96 ≤ o) →
      WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} h8' h168 hout' hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have := hfbo (o + i) (by omega)
      exact keepF _ (by omega) (by omega) (by omega)
  have keepD : ∀ {o v : Nat}, 32 ≤ o → o + 8 ≤ 168 → (o + 8 ≤ 72 ∨ 96 ≤ o) →
      WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} h32 h168 hout' hw ↦ keepW (by omega) h168 hout' (hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      refine hs1 _ fun hin ↦ ?_
      have := hFr (o := 0) (n := 32) (by omega) (by omega)
        (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      have := hfbo (o + i) (by omega)
      omega)
  have wspill : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 168 → (∀ t < 8, findWrite 0 (o + t) wC.S0.mem = some (v, t)) →
      WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hf ↦
    FillDbl.wordAt_of_find (q := 0) hm1 rfl ho hf
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg mc q :=
    fun q hq ↦ hsv2.1 q (hcs q hq)
  have hkc' : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg mc q = reg d q := fun q hq ↦
    reg_of_keepsAll hreg1 hkC hq
  have harr02 : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → m2.dmem.get? q = m0.dmem.get? q :=
    fun hT q hq ↦ (harr hT q hq).trans (harrc hT q hq)
  have hrtc : RtPre rt (S - 160) σ mc := hc.rtPre hrt
  have hscr : ∀ {q : BitVec 64}, scratch mc (S - 160) q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspN]; omega), hrspN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  refine cont σp Lp p st2 {
    pc := hpc2
    rsp := by show rspOf m2 = _; rw [hrsp2, hrspc]
    rbx := (hreg2 .rbx (by simp)).trans ((hkc' .rbx (by simp)).trans H.rbx)
    r12 := (hreg2 .r12 (by simp)).trans ((hkc' .r12 (by simp)).trans H.r12)
    r13 := (hreg2 .r13 (by simp)).trans ((hreg1 _ _ h13C).trans hlvS)
    r15 := (hreg2 .r15 (by simp)).trans ((hkc' .r15 (by simp)).trans H.r15)
    df := hdf2
    len := H.len
    push := fun j hj ↦ keepD (by omega) (by omega) (by omega) (H.push j hj)
    ret := fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j :=
        EqTabSer.toNat_add (by omega)
      rw [keepF _ (by omega) (by omega) (by omega), hs1 _ fun hin ↦ by
        have := hFr (o := 0) (n := 32) (by omega) (by omega)
          (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
        omega]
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
    run := {
      frame := (F0c.trans Fp).mono (fun q hq ↦ by
          rcases hq with hq | hq | hq | hq
          · exact .inl hq
          · exact .inl (hscr hq)
          · refine .inl ?_
            rw [hout, Runtime.inRange_iff (by rw [hfbo 72 (by omega)]; omega), hfbo 72 (by omega)] at hq
            rw [KeccakGkr.scratch_iff hS0]
            omega
          · exact .inr (.inr (.inl ((hWc q).mp hq))))
        fun q hq ↦ hq.elim (fun h ↦ h.elim) .inl
      live := hlive
      newLines := fun i hi q hq ↦ rtMem_of_newLine hD harr02 hi hq (by
        rcases hnlA i hi q hq with h | h | h
        · exact .inl h
        · exact .inr (.inl (KeccakGkr.isNone_of_kept hkc h))
        · exact .inr (.inr ((hWc q).mp h)))
      disp := hD
      arr := harr02 }
    nl := hnl
    wts := hwts 0
    p0 := (hpos (wOf_pos hn3)).1
    pAl := (hpos (wOf_pos hn3)).2.1
    pLive := (hpos (wOf_pos hn3)).2.2.1
    pBorn := fun i hi ↦ by
      rcases (hpos (wOf_pos hn3)).2.2.2 i hi with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (KeccakGkr.isNone_of_kept hkc h))
      · exact .inl h
    pLines := hnlP }

end

end ProverX64V3Clmul.Mle.MleEval
