module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.PathA
public import ProverX64V3Clmul.Mle.MleEval.Low
public import ProverX64V3Clmul.Mle.FoldLadder.Proof

/-!
# `mle_eval` with one or two coordinates (x86-64)

`|point| ∈ {1, 2}`: the table has `2n` words, `n = |table| / 2`. From `L33` (165, `wB`) the first
coordinate `p0` is spilled and `malloc(24 n)` called; a null result panics (`wP315`); else from 192
`fold_low_k` (`low_run`) writes `interp_k(table[2i], table[2i + 1], p0)` at `buf + 24 i`, and from
268 (`wL41`) `fold_ladder` folds the buffer by the other coordinates and frees it; `wEpi` returns.
The value is `mle_eval`'s model (`mleValue_eq`): `fold_ladder` of `fold_low_k`. The run writes the
stack, the result and the buffer, which `malloc` handed out and `fold_ladder` gave back
(`Frame.drop_born`), so it meets `post_plain`.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue)
open ProverX64V3Clmul.Mle.FoldLadder (pushedAt FoldPre FoldPost FoldLadderSpec)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.KeccakGkr (Frame)

public section

/-- `fold_low_k` of the padded table is the loop's entries. -/
theorem foldLowK_padA (table : List K) (p0 : E) (n : Nat) {i : Nat} (hi : 2 * i + 1 < 2 ^ n) :
    ProverAsm.Mle.foldLowK (padA table n) p0 i =
      ProverAsm.Mle.interpK (table.getD (2 * i) 0) (table.getD (2 * i + 1) 0) p0 := by
  rw [ProverAsm.Mle.foldLowK, padA_getD _ _ _ (by omega), padA_getD _ _ _ hi]

/-- With coordinates, the value is `fold_ladder` of `fold_low_k`. -/
theorem mleValue_cons (table : List K) (p0 : E) (rest : List E) (h : rest.length < 2) :
    mleValue table (p0 :: rest) = ProverAsm.Mle.foldLadder
      (ProverAsm.Mle.foldLowK (padA table (rest.length + 1)) p0) (2 ^ rest.length) rest := by
  rw [mleValue_eq, ProverAsm.Mle.mleEval.eq_def, ite_eq_left (by simp; omega)]
  show ProverAsm.Mle.foldLadder _ ((padA table (rest.length + 1)).size / 2) rest = _
  simp [padA, pow_succ]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData}

/-- **One or two coordinates**: from `L33`, `fold_low_k` into a fresh buffer, `fold_ladder`,
`ret`. -/
theorem pathB (hp : Placed code k)
    (hmal : MallocSpec rt Sc) (hfold : FoldLadderSpec rt Sc) (hS : Sc + 240 ≤ S)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    {st : MachineState} (H : AtHead k m0 165 st) (hn1 : 1 ≤ (reg m0 .r8).toNat) (hn2 : (reg m0 .r8).toNat ≤ 2) :
    Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m0) st := by
  have hpre' := hpre
  obtain ⟨hdf0, hal16, hrt, -, htab, hlen, hpb, hpl, -, hmo, htabs, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre'
  have hP := hpre.parts
  obtain ⟨⟨hS0, hR8, hsmap⟩, hinv, hlv, hsown, hgot, hgoff⟩ := hrt
  set R := (rspOf m0).toNat with hRdef
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ R - S ≤ q.toNat ∧ q.toNat < R + 8 :=
    KeccakGkr.scratchRet_iff hS0 hR8
  have hscr : ∀ {q : BitVec 64}, scratch m0 S q ↔ R - S ≤ q.toNat ∧ q.toNat < R :=
    KeccakGkr.scratch_iff hS0
  have hst160 : StackOk m0 160 := ⟨by omega, hR8, fun i hi ↦ by
    have := hsmap (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have hfbN : (fb m0).toNat = R - 160 := ProverX64V3Clmul.Calib.stackBelow_toNat hst160.1
  have hsmap' : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome := fun q hq ↦ by
    have := hsmap _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hfbN' : (stackBelow m0 160).toNat = R - 160 := hfbN
  have hFin : ∀ {q : BitVec 64} {o n : Nat}, o + n ≤ 168 → 0 < n → InRange (fb m0 + BitVec.ofNat 64 o) n q →
      R - 160 + o ≤ q.toNat ∧ q.toNat < R - 160 + o + n := fun {q o n} hon hn h ↦ by
    have ht : (fb m0 + BitVec.ofNat 64 o).toNat = R - 160 + o := by
      rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
    rw [Runtime.inRange_iff (by rw [ht]; omega), ht] at h
    exact h
  have hFsr : ∀ {q : BitVec 64}, InRange (fb m0) 168 q → scratchRet m0 S q := fun {q} h ↦ by
    have := hFin (o := 0) (n := 168) (by omega) (by omega) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    exact hsr.mpr ⟨by omega, by omega⟩
  -- The table's `2n` words, the point.
  set n := 2 ^ ((reg m0 .r8).toNat - 1) with hndef
  have hpl' : point.length = (reg m0 .r8).toNat := hpl.symm
  have htl : table.length = 2 * n := by
    rw [← hlen, H.len, hndef, ← pow_succ']; congr 1; omega
  have hn12 : 1 ≤ n ∧ n ≤ 2 := by
    rcases (by omega : (reg m0 .r8).toNat = 1 ∨ (reg m0 .r8).toNat = 2) with h | h <;> simp [hndef, h]
  obtain ⟨p0, rest, rfl⟩ : ∃ p0 rest, point = p0 :: rest :=
    ⟨point.head (by intro h; rw [h] at hpl'; simp at hpl'; omega), point.tail, (List.cons_head_tail _).symm⟩
  have hrl : rest.length + 1 = (reg m0 .r8).toNat := by simpa using hpl'
  -- The regions: the result, the table, the point, off the stack and apart.
  set rs := mleRegions m0 table.length (p0 :: rest).length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] with hrs
  have hrdi : (reg m0 .rdi, 24) ∈ rs := by simp [hrs, mleRegions]
  have htbR : (reg m0 .rsi, 8 * table.length) ∈ rs := by simp [hrs, mleRegions]
  have hptR : (reg m0 .rcx, 24 * (p0 :: rest).length) ∈ rs := by simp [hrs, mleRegions]
  -- The two constants are tables, one object in the linked prover.
  have hcR : (addrOf reduceConst, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(".LCPI751_0", reduceShuffleBytes), by simp [oodTables], rfl⟩))
  have hfR : (addrOf FoldLadder.foldConst, 16) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(".LCPI761_0", reduceShuffleBytes), by simp [oodTables], rfl⟩))
  have hRg : Regions σ m0 S rs := hrg.1
  have area : ∀ {r : BitVec 64 × Nat}, r ∈ rs → Mapped m0.dmem r.1 r.2 → FoldLadder.Area S σ m0 r.1 r.2 :=
    fun hr hm ↦ areaOf hRg hr hm
  have hptM : Mapped m0.dmem (reg m0 .rcx) (24 * (p0 :: rest).length) := fun i hi ↦ by
    rw [hpb i (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_E]; exact hi)]; rfl
  have hptA := area hptR hptM
  have htbA := area htbR fun i hi ↦ by
    rw [htab.2 i (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_K]; exact hi)]; rfl
  have hcT := tableWord htabs (l := ".LCPI751_0") (bs := reduceShuffleBytes) (by simp [oodTables])
  have hfT := tableWord htabs (l := ".LCPI761_0") (bs := reduceShuffleBytes) (by simp [oodTables])
  rw [bytesVal_reduceShuffle] at hcT hfT
  have hcA := areaOfRo hrg hcR hcT.1.1
  have hfA := areaOfRo hrg hfR hfT.1.1
  have hoA := area hrdi hmo
  -- An area is apart from the frame.
  have areaF : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → Apart (fb m0) 168 a n' :=
    fun {a n'} h ↦ by
      have hap := h.2.2.1
      unfold Apart at hap ⊢
      rw [EqTabSer.toNat_sub_of hS0] at hap
      rw [hfbN]
      omega
  -- `malloc`'s GOT slot.
  have hmIn : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hGw, hGnw, -⟩ := hgot.1 "malloc" hmIn
  -- The walk from `L33`: the spills, `malloc(24 n)`.
  set d := st.data with hd
  have hdS : SameOutside m0.dmem d.dmem (InRange (fb m0) 160) := H.same
  have hagA : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → ∀ i < n',
      d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := fun {a n'} h i hi ↦
    hdS _ fun hin ↦ by
      have := areaF h
      have hnw := h.2.1
      unfold Apart at this
      unfold NoWrap at hnw
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), EqTabSer.toNat_add (by omega), hfbN] at hin
      omega
  have hpt24 : FoldLadder.Area S σ m0 (reg m0 .rcx) 24 :=
    Area.take hptA (by simp)
  have hGoff : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "malloc" + BitVec.ofNat 64 i) := hgoff "malloc" hmIn
  let env0 : Env := { Env.ofMachine d [(fb m0, 168), (reg m0 .rcx, 24), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 178)).toBitVec with roRegions := [1, 2] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ H.kept _ (hst160.2.2 i (by omega)),
        ProverX64V3Clmul.Calib.frame_noWrap hst160⟩,
      ⟨fun i hi ↦ by show (d.dmem.get? _).isSome; rw [hagA hpt24 i hi]; exact hpt24.1 i hi, hpt24.2.1⟩,
      ⟨fun i hi ↦ H.kept _ (hGw.1 i hi), hGnw⟩, trivial⟩ fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    rcases (by omega : q' = 1 ∨ q' = 2) with rfl | rfl <;>
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact areaF hpt24
    · exact EqTabSer.apart_of_out (by omega) (by omega) (ProverX64V3Clmul.Calib.frame_noWrap hst160)
        fun j hj hin ↦ hGoff j hj (hFsr hin)
  have hal56 : (fb m0 + BitVec.ofNat 64 56).toNat % 16 = 0 := by
    rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]; omega
  have hm0 : Match env0 bS d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(fb m0, 168), (reg m0 .rcx, 24), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 178)).toBitVec) (ro := [1, 2])
      (sregions := [168, 24, 8]) (known := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]) (labels := [])
      (bounds := [alignFactAt 0 56 16]) (aliases := [(.label "malloc@GOTPCREL", 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    · refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "malloc") fun i hi ↦ ?_
      rw [show env0.mem0 = d.dmem from rfl, show env0.base 2 = gotAddr "malloc" from rfl, Nat.zero_add]
      rw [(hGw.of_agree (d' := d.dmem) fun j hj ↦ hdS _ fun hin ↦ hGoff j hj (hFsr (by
        unfold InRange at hin ⊢; omega))).byte hi]
      rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
    · show reg d .rsp = fb m0 + BitVec.ofInt 64 8
      rw [H.rsp]; rfl
    · show reg d .rcx = reg m0 .rcx + BitVec.ofInt 64 0
      rw [H.regs .rcx (by simp), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  -- `n = |table| / 2`.
  have hrdx : reg m0 .rdx = BitVec.ofNat 64 (2 * n) := by
    rw [← htl, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhalf : halfS.eval env0 = BitVec.ofNat 64 n := by
    show BinOp.apply .shr .W64 (reg d .r15) (BitVec.ofNat 64 1) = _
    rw [H.r15, hrdx]
    rcases (by omega : n = 1 ∨ n = 2) with h | h <;> rw [h] <;> decide
  have h24 : (x24 halfS).eval env0 = BitVec.ofNat 64 (24 * n) := by
    simp only [x24, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hhalf]
    rcases (by omega : n = 1 ∨ n = 2) with h | h <;> rw [h] <;> decide
  obtain ⟨hmemB, hspB, hdiB, hbpB, h14B, h13B, hkB⟩ := b_out
  refine walk_then hp wB hwf0 (by simp [AllOf, Stop.RetOk, env0]) H.pc hm0
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- `n = 0`: never.
    obtain ⟨-, hc, -⟩ := h
    have hc' : (SBool.cmp .eq .W64 halfS (.lit 0)).eval env0 = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, hhalf, beq_iff_eq] at hc'
    have := congrArg BitVec.toNat hc'
    simp only [Sym.eval, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨hm1, -, hpc1⟩ := h
  set mc := st1.data with hmcdef
  have hregc : ∀ r v, wB.S1.reg r = some v → reg mc r = v.eval env0 := fun r v hv ↦ hm1.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hregc _ _ hspB).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  -- The walk's writes: the frame below its offset `72`.
  have hsc : SameOutside m0.dmem mc.dmem (InRange (fb m0) 160) := fun q hq ↦
    (hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmemB] at hw
      obtain ⟨hr, hwn⟩ := bWrites_in w hw
      rw [hr] at hb
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      have := ProverX64V3Clmul.Calib.frame_noWrap hst160
      unfold NoWrap at this
      omega)).trans (hdS q hq)
  have hkc : Kept m0.dmem mc.dmem := fun q h ↦ hm1.kept_ro hwf0 q (H.kept q h)
  have F0c : Frame rt σ σ (scratch m0 S) (fun _ ↦ False) m0 mc :=
    frame_writes (d := 160) (n := 160) ⟨⟨hS0, hR8, hsmap⟩, hinv, hlv, hsown, hgot, hgoff⟩ hkc hsc le_rfl
      (by omega)
  have hrdic : (reg mc .rdi).toNat = 24 * n := by
    rw [hregc _ _ hdiB, h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hprec : RtPre rt Sc σ mc ∧ 0 < (reg mc .rdi).toNat ∧ mc.df = false :=
    ⟨EqTab.RtPre.of_frame_below (d := 160) ⟨⟨hS0, hR8, hsmap⟩, hinv, hlv, hsown, hgot, hgoff⟩ F0c hrspc
      (by omega) fun _ h ↦ h.elim, by rw [hrdic]; omega, hm1.df.trans (H.df.trans hdf0)⟩
  refine call_leaf hpc1 (hmal σ) hprec fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  obtain ⟨⟨σ1, hal⟩, hdf2⟩ := hpost2
  set m2 := st2.data with hm2def
  rw [hrdic] at hal
  have Fmal : Frame rt σ σ1 (scratch mc Sc) (fun _ ↦ False) mc m2 := Frame.of_post hal.1
  have hsvc := hal.1.1
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg mc q :=
    fun q hq ↦ hsvc.1 q (hcs q hq)
  have hrsp2' : rspOf m2 = fb m0 + 8#64 := by rw [hrsp2, hrspc]
  have hsc2 : ∀ {q : BitVec 64}, scratch mc Sc q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    exact hscr.mpr ⟨by omega, by omega⟩
  have F02 : Frame rt σ σ1 (scratch m0 S) (fun _ ↦ False) m0 m2 :=
    (F0c.trans Fmal).mono (fun q hq ↦ hq.elim id hsc2) fun _ h ↦ h.elim id id
  have hk02 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → (m2.dmem.get? q).isSome := fun q hm ho ↦
    KeccakGkr.Frame.kept_at F02 hm ho id
  have hFb : ∀ i < 168, scratchRet m0 S (fb m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have ht : (fb m0 + BitVec.ofNat 64 i).toNat = R - 160 + i := by
      rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
    exact hsr.mpr ⟨by omega, by omega⟩
  -- A byte off the stack, none of the runtime's: as at the entry.
  have agree02 : ∀ {q : BitVec 64}, ¬ scratch m0 S q → ¬ σ.own q → (m0.dmem.get? q).isSome →
      m2.dmem.get? q = m0.dmem.get? q := fun hs ho hm ↦ KeccakGkr.Frame.get_eq F02 ho hs id hm
  have agreeA : ∀ {a : BitVec 64} {n' : Nat}, FoldLadder.Area S σ m0 a n' → ∀ i < n',
      m2.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := fun {a n'} h i hi ↦
    agree02 (fun hs ↦ by
        have hap := h.2.2.1
        have hnw := h.2.1
        unfold Apart at hap
        unfold NoWrap at hnw
        rw [EqTabSer.toNat_sub_of hS0] at hap
        rw [hscr, EqTabSer.toNat_add (by omega)] at hs
        omega) (h.2.2.2.2 i hi) (h.1 i hi)
  -- The frame's words past its offset `8`, kept by `malloc`.
  have fword : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 160 → WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h8 h160 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have ht : (fb m0 + BitVec.ofNat 64 (o + i)).toNat = R - 160 + (o + i) := by
        rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
      have hq : scratchRet m0 S (fb m0 + BitVec.ofNat 64 (o + i)) := hsr.mpr ⟨by omega, by omega⟩
      refine KeccakGkr.Frame.get_eq Fmal (hsown _ hq) (fun hs ↦ ?_) id (hkc _ (hsmap' _ hq))
      rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs
      omega
  -- The spills: the point at `16`, the result at `24`, the first coordinate's words at `56`, `64`.
  have hptE : EqEval.EsAt m0.dmem (reg m0 .rcx) (p0 :: rest) := esAt_of_flatMap hptA.2.1 hpb
  have hp0 : EAt m0.dmem (reg m0 .rcx) p0 := by
    have := hptE 0 (by simp)
    simpa using this
  have hp0' : EAt env0.mem0 (env0.base 1 + BitVec.ofNat 64 0) p0 := by
    show EAt d.dmem (reg m0 .rcx + BitVec.ofNat 64 0) p0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact FillDbl.eAt_of_agree hp0 fun i hi ↦ hagA hpt24 i hi
  obtain ⟨hl0, hl8, hl16⟩ := FoldLadder.eAt_loads hp0'
  set a := ProverAsm.Mle.F192.ofE p0 with hadef
  have wspill : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 168 → (∀ t < 8, findWrite 0 (o + t) bWrites = some (v, t)) →
      WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env0).toNat := fun ho hf ↦
    FillDbl.wordAt_of_find (q := 0) hm1 rfl ho fun t ht ↦ by rw [hmemB]; exact hf t ht
  have w16 : WordAt m2.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rcx).toNat := by
    have := fword (by omega) (by omega) (wspill (o := 16) (by omega) fun t ht ↦ (bWrites_find t ht).1)
    rwa [show (Sym.ptr 1 0).eval env0 = reg m0 .rcx from
      (BitVec.add_zero _).trans rfl] at this
  have w24 : WordAt m2.dmem (fb m0 + BitVec.ofNat 64 24) 8 (reg m0 .rdi).toNat := by
    have := fword (by omega) (by omega) (wspill (o := 24) (by omega) fun t ht ↦ (bWrites_find t ht).2.1)
    rwa [show (Sym.reg .rdi).eval env0 = reg m0 .rdi from H.regs .rdi (by simp)] at this
  have w56 : WordAt m2.dmem (fb m0 + BitVec.ofNat 64 56) 8 a.c0.toNat := by
    have := fword (by omega) (by omega) (wspill (o := 56) (by omega) fun t ht ↦ (bWrites_find t ht).2.2.1)
    rwa [show (Sym.load 1 0 8).eval env0 = a.c0 from hl0] at this
  have w64 : WordAt m2.dmem (fb m0 + BitVec.ofNat 64 64) 8 a.c1.toNat := by
    have := fword (by omega) (by omega) (wspill (o := 64) (by omega) fun t ht ↦ (bWrites_find t ht).2.2.2)
    rwa [show (Sym.load 1 8 8).eval env0 = a.c1 from hl8] at this
  have hr13 : reg m2 .r13 = a.c2 := (hreg2 .r13 (by simp)).trans ((hregc _ _ h13B).trans hl16)
  have hr14 : reg m2 .r14 = BitVec.ofNat 64 n := (hreg2 .r14 (by simp)).trans ((hregc _ _ h14B).trans hhalf)
  have hkc' : ∀ q ∈ [Reg64.rbx, .r12, .r15], reg mc q = reg d q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkB hq
  have hr12 : reg m2 .r12 = reg m0 .rsi := (hreg2 .r12 (by simp)).trans ((hkc' .r12 (by simp)).trans H.r12)
  have hr15 : reg m2 .r15 = BitVec.ofNat 64 (2 * n) :=
    (hreg2 .r15 (by simp)).trans ((hkc' .r15 (by simp)).trans (H.r15.trans hrdx))
  have hrbx : reg m2 .rbx = reg m0 .r8 := (hreg2 .rbx (by simp)).trans ((hkc' .rbx (by simp)).trans H.rbx)
  -- The walk from 178: the null check, the loop's set-up.
  have hcM : Mapped m2.dmem (addrOf reduceConst) 16 := fun i hi ↦ hk02 _ (hcT.1.1 i hi) (hcA.2.2.2.2 i hi)
  have hFm2 : Mapped m2.dmem (fb m0) 168 := fun i hi ↦
    hk02 _ (hsmap' _ (hFb i hi)) (hsown _ (hFb i hi))
  let env2 : Env := { Env.ofMachine m2 [(fb m0, 168), (addrOf reduceConst, 16)] (fun _ ↦ 0) 0 with
    roRegions := [1] }
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFm2, ProverX64V3Clmul.Calib.frame_noWrap hst160⟩, ⟨hcM, hcA.2.1⟩, trivial⟩
      fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env2, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env2, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env2, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact areaF hcA
  have hm2 : Match env2 b2S m2 := by
    have h0 := match_ofMachine_ro (m := m2) (regions := [(fb m0, 168), (addrOf reduceConst, 16)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [168, 16]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(reduceConst, 1)]) (bounds := [alignFactAt 0 56 16, alignFact 1 16]) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    · exact h0
    · show rspOf m2 = fb m0 + BitVec.ofInt 64 8
      rw [hrsp2']; rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((addrOf reduceConst + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hcT.2.1
      simp only [show tableAlign ".LCPI751_0" = 16 by decide] at this
      exact Nat.lt_one_iff.mpr this
  obtain ⟨hmB2, hax2, hcx2, hdx2, hsi2, hdi2, hbp2, hsp2, hk2, hv62, hv12, hv02, hsp20⟩ := b2_loop
  have hk02' : ∀ {m' : MachineData}, Match env2 wB2.S1 m' ∨ Match env2 wB2.S0 m' →
      Mapped m'.dmem (fb m0) 168 :=
    fun h ↦ fun i hi ↦ (h.elim (fun h ↦ h.kept_ro hwf2) fun h ↦ h.kept_ro hwf2) _ (hFm2 i hi)
  refine walk_then hp wB2 hwf2 (by simp [AllOf, Stop.RetOk]) hpc2 hm2
    ⟨fun st3 h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- A null result: `handle_error`.
    obtain ⟨hm3, -, hpc3⟩ := h
    exact stop_at_frame hp hst160 wP315 (by simp [stopEntries]) hpc3
      ((hm3.regs _ _ hsp20).trans rfl) (hk02' (.inr hm3)) fun st h ↦ .inr h
  obtain ⟨hm3, hc3, hpc3⟩ := h
  set buf := reg m2 .rax with hbufdef
  have hbuf0 : buf ≠ 0 := by
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = false := hc3.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc
    exact hc
  obtain ⟨-, hh, -, hlive1⟩ := hal.2.1.resolve_left fun h ↦ hbuf0 h.1
  set m1 := st3.data with hm1def
  have hd12 : m1.dmem = m2.dmem := hm3.dmem_eq_ro hwf2 hmB2
  have hreg3 : ∀ r v, wB2.S1.reg r = some v → reg m1 r = v.eval env2 := fun r v hv ↦ hm3.regs r v hv
  have hk3 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg m1 q = reg m2 q := fun q hq ↦
    reg_of_keepsAll hreg3 hk2 hq
  have hload0 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt m2.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      env2.load 0 o 8 = BitVec.ofNat 64 v := fun _ h ↦ EqEval.load_of_wordAt' h
  -- Where `malloc`'s block lies: apart from the bytes mapped at its call and not the runtime's.
  have hN : 0 < 24 * n := by omega
  have hbufAp : ∀ {a : BitVec 64} {n' : Nat}, 0 < n' → FoldLadder.Area S σ m0 a n' → Apart a n' buf (24 * n) :=
    fun hn' h ↦ FoldLadder.Apart.symm' (apart_handed hh hN hn' (fun j hj ↦ hkc _ (h.1 j hj)) h.2.2.2.2)
  have hFbuf : Apart (fb m0) 168 buf (24 * n) := FoldLadder.Apart.symm' (apart_handed hh hN (by omega)
    (fun j hj ↦ hkc _ (hst160.2.2 j (by omega))) fun j hj ↦ hsown _ (hFsr (FillTab.inRange_add_of_lt hj)))
  have htab' : ∀ j < 2 * n, WordAt m1.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * j)) 8
      (table.getD j 0).lane.toNat := fun j hj ↦ by
    rw [hd12]
    refine (ksAt_word htab (by omega)).of_agree fun i hi ↦ ?_
    rw [FillDbl.addr_ofNat_add]
    exact agreeA htbA _ (by omega)
  have hcW2 : WordAt m2.dmem (addrOf reduceConst) 16 mleConstWord :=
    hcT.1.of_agree fun i hi ↦ agreeA hcA i hi
  have hxc := ProverX64V3Clmul.Pool.GPowers.wordAt16 hcW2
  have hx1 : m1.zmms.get (AvxReg.xmm .mm1) = ProverAsm.FieldE.gSpill := by
    rw [FoldLadder.xmm_of_vreg hm3 hv12]
    show ProverAsm.FieldE.pair (env2.load 1 0 8) (env2.load 1 8 8) = _
    rw [EqEval.load_eq_wordOf', EqEval.load_eq_wordOf']
    show ProverAsm.FieldE.pair (BitVec.ofNat 64 (wordOf m2.dmem (addrOf reduceConst + BitVec.ofNat 64 0) 8))
      (BitVec.ofNat 64 (wordOf m2.dmem (addrOf reduceConst + BitVec.ofNat 64 8) 8)) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hxc.1,
      show BitVec.ofNat 64 8 = 8#64 from rfl, hxc.2, FoldLadder.pair_constWord]
  refine low_run (tab := fun j ↦ table.getD j 0) (p := p0) (F := fb m0) (ptv := (reg m0 .rcx).toNat)
    hp (by omega) (by omega) (fun i hi ↦ by rw [hd12]; exact hh.1 i hi) hh.2.1
    ((hk3 .r12 (by simp)).trans hr12) htab'
    (by have := htbA.2.1; simp only at this; rw [htl] at this; unfold NoWrap at *; omega)
    (by have := hbufAp (by simp only; omega) htbA; simp only at this; rw [htl] at this; unfold Apart at *; omega)
    ((hreg3 _ _ hsp2).trans rfl) (fun i hi ↦ by rw [hd12]; exact hFm2 i hi)
    (ProverX64V3Clmul.Calib.frame_noWrap hst160) hFbuf (by rw [hd12]; exact w16)
    ((hreg3 _ _ hcx2).trans ?_) ((hreg3 _ _ hsi2).trans ?_) ?_ n 0 st3 (by omega)
    ⟨hpc3, ⟨fun r _ ↦ rfl, ?_, ?_, hx1, hm3.df.trans (hdf2), fun _ h ↦ h, fun _ _ ↦ rfl⟩,
      hreg3 _ _ hax2, (hreg3 _ _ hdx2).trans ?_, by omega, fun x hx ↦ absurd hx (by omega)⟩
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (reg m2 .r15 + BitVec.ofNat 64 1) &&& BitVec.ofNat 64 18446744073709551614 = _
    rw [hr15]
    rcases (by omega : n = 1 ∨ n = 2) with h | h <;> rw [h] <;> decide
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg m2 .r14 + reg m2 .r14 = _
    rw [hr14, ← BitVec.ofNat_add]; congr 1; omega
  rotate_left
  · rw [FoldLadder.xmm_of_vreg hm3 hv62]
    show ProverAsm.FieldE.pair (env2.load 0 56 8) (env2.load 0 64 8) = _
    rw [hload0 (by omega) w56, hload0 (by omega) w64, EqEval.ofNat_toNat_eq, EqEval.ofNat_toNat_eq]
  · rw [xmm_of_vreg1 hm3 hv02]
    show ProverAsm.FieldE.pair (reg m2 .r13) 0 = _
    rw [hr13]
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 16 + reg m2 .rax = _
    rw [BitVec.add_comm]
  -- From 268: `fold_ladder` on the buffer.
  intro st4 hpc4 hregs4 hrcx4 hdf4 hk4 hs4 hvals4
  set d4 := st4.data with hd4def
  have hr4 : ∀ r ∈ [Reg64.rbx, .rsi, .rsp, .rdi, .rbp, .r12, .r14, .r15], reg d4 r = reg m1 r := hregs4
  have hrsp4 : reg d4 .rsp = fb m0 + 8#64 := (hr4 .rsp (by simp)).trans ((hreg3 _ _ hsp2).trans rfl)
  have hrdi4 : reg d4 .rdi = reg m0 .rdi := by
    rw [hr4 .rdi (by simp), hreg3 _ _ hdi2]
    show env2.load 0 24 8 = _
    rw [hload0 (by omega) w24, EqEval.ofNat_toNat_eq]
  have hrbp4 : reg d4 .rbp = buf := (hr4 .rbp (by simp)).trans (hreg3 _ _ hbp2)
  have hr144 : reg d4 .r14 = BitVec.ofNat 64 n := (hr4 .r14 (by simp)).trans ((hk3 .r14 (by simp)).trans hr14)
  have hrbx4 : reg d4 .rbx = reg m0 .r8 := (hr4 .rbx (by simp)).trans ((hk3 .rbx (by simp)).trans hrbx)
  have hk04 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → (d4.dmem.get? q).isSome := fun q h ho ↦
    hk4 q (by rw [hd12]; exact hk02 q h ho)
  -- The walk from 268: the `Vec` header, `fold_ladder`.
  let env4 : Env := Env.ofMachine d4 [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 278)).toBitVec
  have hwf4 : env4.WFRo := Env.wf_of_ro ⟨⟨fun i hi ↦ hk04 _ (hsmap' _ (hFb i hi)) (hsown _ (hFb i hi)),
      ProverX64V3Clmul.Calib.frame_noWrap hst160⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env4, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm4 : Match env4 callS d4 :=
    match_ofMachine (m := d4) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 278)).toBitVec) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg d4 .rsp = fb m0 + BitVec.ofInt 64 8; rw [hrsp4]; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega, trivial⟩ trivial
  obtain ⟨hmL, hspL, hsiL, hdxL, hcxL, hkL⟩ := l41_out
  refine walk_then hp wL41 hwf4 (by simp [AllOf, Stop.RetOk, env4]) hpc4 hm4 ⟨fun st5 h ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := h
  set m4 := st5.data with hm4def
  have hreg5 : ∀ r v, wL41.S0.reg r = some v → reg m4 r = v.eval env4 := fun r v hv ↦ hm5.regs r v hv
  have hk5 : ∀ q ∈ [Reg64.rdi, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg d4 q := fun q hq ↦
    reg_of_keepsAll hreg5 hkL hq
  have hrsp5 : rspOf m4 = fb m0 := (hreg5 _ _ hspL).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hrsi5 : reg m4 .rsi = fb m0 + BitVec.ofNat 64 32 := hreg5 _ _ hsiL
  have hs45 : SameOutside d4.dmem m4.dmem (InRange (fb m0) 56) := fun q hq ↦
    hm5.get?_mem0_ro hwf4 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmL] at hw
      obtain ⟨hr, hwn⟩ := l41Writes_in w hw
      rw [hr] at hb
      simp only [env4, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      omega)
  have hk45 : Kept d4.dmem m4.dmem := hm5.kept_ro hwf4
  have hk05 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → (m4.dmem.get? q).isSome := fun q h ho ↦
    hk45 q (hk04 q h ho)
  -- The run from the entry: the frame and the buffer written, `malloc`'s block handed out.
  have hs24 : SameOutside m2.dmem m4.dmem (fun q ↦ scratch m0 S q ∨ InRange buf (24 * n) q) := fun q hq ↦ by
    rw [hs45 q fun h ↦ hq (.inl (by
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
      exact hscr.mpr ⟨by omega, by omega⟩)), hs4 q fun h ↦ hq (.inr h), hd12]
  have hhk24 : HoleKept m2 m4 := HoleKept.of_sameOutside hs24 fun q hq ↦
    hq.elim (fun h ↦ hk02 q (hsmap' q (FillTab.scratchRet_of_scratch h)) (hsown q (FillTab.scratchRet_of_scratch h))) fun h ↦ hh.1.isSome_of_inRange h
  have F24 : Frame rt σ1 σ1 (fun q ↦ scratch m0 S q ∨ InRange buf (24 * n) q) (fun _ ↦ False) m2 m4 := by
    refine EqTab.frame_of_rtAt (EqTab.rtAt_of_frame F02) (fun q h ↦ hk45 q (hk4 q (by rw [hd12]; exact h)))
      hs24 (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hq with hq | hq
      · exact FillTab.Frame.not_own F02 (hsmap' q (FillTab.scratchRet_of_scratch hq))
          (hsown q (FillTab.scratchRet_of_scratch hq)) id
      · obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
        exact (hh.2.2 j hj).2.1
    · rcases hq with hq | hq
      · exact hgoff l hl i hi (FillTab.scratchRet_of_scratch hq)
      · have hg : GotApart buf (24 * n) :=
          (EqTab.rtAt_of_frame F02).2.2.2.1 (buf, 24 * n) (by rw [hlive1]; exact List.mem_cons_self)
        exact hg l hl i hi hq
  have F04 : Frame rt σ σ1 (fun q ↦ scratch m0 S q ∨ InRange buf (24 * n) q) (fun _ ↦ False) m0 m4 :=
    (F02.trans F24).mono (fun q hq ↦ hq.elim .inl id) fun _ h ↦ h.elim id id
  have agree04 : ∀ {q : BitVec 64}, ¬ scratch m0 S q → ¬ InRange buf (24 * n) q → ¬ σ.own q →
      (m0.dmem.get? q).isSome → m4.dmem.get? q = m0.dmem.get? q := fun hs hb ho hm ↦
    KeccakGkr.Frame.get_eq F04 ho (fun h ↦ h.elim hs hb) id hm
  have agreeA4 : ∀ {a : BitVec 64} {n' : Nat}, 0 < n' → FoldLadder.Area S σ m0 a n' → ∀ i < n',
      m4.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun {a n'} hn' h i hi ↦ by
      refine agree04 (fun hs ↦ ?_) (fun hb ↦ ?_) (h.2.2.2.2 i hi) (h.1 i hi)
      · have hap := h.2.2.1
        have hnw := h.2.1
        unfold Apart at hap
        unfold NoWrap at hnw
        rw [EqTabSer.toNat_sub_of hS0] at hap
        rw [hscr, EqTabSer.toNat_add (by omega)] at hs
        omega
      · have hap := hbufAp hn' h
        have hnw := h.2.1
        unfold Apart at hap
        unfold NoWrap at hnw
        rw [Runtime.inRange_iff hh.2.1, EqTabSer.toNat_add (by omega)] at hb
        omega
  have hrtpre4 : RtPre rt (S - 160) σ1 m4 :=
    EqTab.RtPre.of_frame_below (d := 160) ⟨⟨hS0, hR8, hsmap⟩, hinv, hlv, hsown, hgot, hgoff⟩ F04
      (by rw [hrsp5]; rfl) (by omega) fun _ h ↦ h.elim
  -- The header at `fb + 32`.
  have hw32 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 168 → (∀ t < 8, findWrite 0 (o + t) l41Writes = some (v, t)) →
      WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env4).toNat := fun ho hf ↦
    FillDbl.wordAt_of_find (q := 0) hm5 rfl ho fun t ht ↦ by rw [hmL]; exact hf t ht
  have hn64 : n < 2 ^ 64 := by omega
  have hdrA : FoldLadder.Area (S - 160) σ1 m4 (fb m0 + BitVec.ofNat 64 32) 24 := by
    have ht : ∀ i < 24, (fb m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 i).toNat = R - 160 + 32 + i :=
      fun i hi ↦ by rw [FillDbl.addr_ofNat_add, EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]; omega
    have hsr32 : ∀ i < 24, scratchRet m0 S (fb m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) :=
      fun i hi ↦ hsr.mpr (by rw [ht i hi]; omega)
    refine ⟨fun i hi ↦ hk05 _ (hsmap' _ (hsr32 i hi)) (hsown _ (hsr32 i hi)), ?_, ?_, fun l hl i hi hin ↦ ?_,
      fun i hi ↦ FillTab.Frame.not_own F04 (hsmap' _ (hsr32 i hi)) (hsown _ (hsr32 i hi)) id⟩
    · unfold NoWrap; rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]; omega
    · unfold Apart
      rw [hrsp5, EqTabSer.toNat_sub_of (by rw [hfbN]; omega), hfbN,
        EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
      omega
    · obtain ⟨j, hj, he⟩ := EqTabSer.eq_add_of_inRange hin
      exact hgoff l hl i hi (by rw [he]; exact hsr32 j hj)
  -- The point's rest at `rcx + 24`.
  have hptRest : FoldLadder.Area S σ m0 (reg m0 .rcx + BitVec.ofNat 64 24) (24 * rest.length) := by
    have := Area.sub (o := 24) hptA (by simp)
    rwa [show 24 * (p0 :: rest).length - 24 = 24 * rest.length by simp only [List.length_cons]; omega] at this
  have hrestE : EqEval.EsAt m4.dmem (reg m0 .rcx + BitVec.ofNat 64 24) rest := by
    have := EsAt.drop hptE 1
    simp only [List.drop_one, List.tail_cons, Nat.mul_one] at this
    intro i hi
    refine FillDbl.eAt_of_agree (this i hi) fun t ht ↦ ?_
    have h := agreeA4 (n' := 24 * (p0 :: rest).length) (by simp) hptA (24 + (24 * i + t)) (by simp; omega)
    simp only [FillDbl.addr_ofNat_add, Nat.add_assoc] at h ⊢
    exact h
  -- `fold_low_k`'s buffer.
  set c := ProverAsm.Mle.foldLowK (padA table (rest.length + 1)) p0 with hcdef
  have hn2 : 2 * n = 2 ^ (rest.length + 1) := by rw [hndef, ← pow_succ']; congr 1; omega
  have hcur : ∀ i < n, EAt m4.dmem (buf + BitVec.ofNat 64 (24 * i)) (c i) := fun i hi ↦ by
    rw [hcdef, foldLowK_padA _ _ _ (by omega)]
    refine FillDbl.eAt_of_agree (hvals4 i hi) fun t ht ↦ hs45 _ fun hin ↦ ?_
    have := hFbuf
    unfold Apart at this
    have hb := hh.2.1
    unfold NoWrap at hb
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN, FillDbl.addr_ofNat_add,
      EqTabSer.toNat_add (by omega)] at hin
    omega
  have hrsp5' : rspOf m4 = rspOf m0 - BitVec.ofNat 64 160 := hrsp5
  have hrdx5 : reg m4 .rdx = reg m0 .rcx + BitVec.ofNat 64 24 := by
    rw [hreg5 _ _ hdxL]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 24 + reg d4 .rcx = _
    rw [hrcx4, EqEval.ofNat_toNat_eq, BitVec.add_comm]
  have hfW4 : WordAt m4.dmem (addrOf FoldLadder.foldConst) 16 mleConstWord :=
    (show WordAt m0.dmem (addrOf FoldLadder.foldConst) 16 mleConstWord from hfT.1).of_agree
      fun i hi ↦ agreeA4 (by simp) hfA i hi
  have hstk5 : rspOf m4 - BitVec.ofNat 64 (S - 160) = rspOf m0 - BitVec.ofNat 64 S := by
    rw [hrsp5]
    show rspOf m0 - BitVec.ofNat 64 160 - BitVec.ofNat 64 (S - 160) = _
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 160 + (S - 160) = S by omega]
  have hstkBuf : Apart (rspOf m0 - BitVec.ofNat 64 S) (S + 8) buf (24 * n) := by
    refine FoldLadder.Apart.symm' (apart_handed hh hN (by omega) (fun j hj ↦ hkc _ (hsmap' _ ?_))
      fun j hj ↦ hsown _ ?_) <;>
    · unfold scratchRet InRange
      rw [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 j - (rspOf m0 - BitVec.ofNat 64 S) =
        BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
      omega
  have hfpre : FoldPre rt (S - 160) Sc σ1 c rest buf n n m4 := {
    rt := hrtpre4
    df := hm5.df.trans hdf4
    hS := by unfold FoldLadder.frameSize; omega
    hSc := by omega
    capW := by
      rw [hrsi5]
      have := hw32 (o := 32) (by omega) fun t ht ↦ (l41Writes_find t ht).2.1
      rwa [show (Sym.reg .r14).eval env4 = BitVec.ofNat 64 n from hr144, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64] at this
    bufW := by
      rw [hrsi5, show fb m0 + BitVec.ofNat 64 32 + 8#64 = fb m0 + BitVec.ofNat 64 40 by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, FillDbl.addr_ofNat_add]]
      have := hw32 (o := 40) (by omega) fun t ht ↦ (l41Writes_find t ht).2.2.1
      rwa [show (Sym.reg .rbp).eval env4 = buf from hrbp4] at this
    lenW := by
      rw [hrsi5, show fb m0 + BitVec.ofNat 64 32 + 16#64 = fb m0 + BitVec.ofNat 64 48 by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, FillDbl.addr_ofNat_add]]
      have := hw32 (o := 48) (by omega) fun t ht ↦ (l41Writes_find t ht).2.2.2
      rwa [show (Sym.reg .r14).eval env4 = BitVec.ofNat 64 n from hr144, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64] at this
    lenPos := by omega
    lenCap := le_rfl
    live := by rw [hlive1]; exact List.mem_cons_self
    cur := hcur
    rcx := by
      rw [hreg5 _ _ hcxL]
      show reg d4 .rbx - BitVec.ofNat 64 1 = _
      rw [hrbx4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    pointAt := by
      rw [hreg5 _ _ hdxL]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show EqEval.EsAt m4.dmem (BitVec.ofNat 64 24 + reg d4 .rcx) rest
      rw [hrcx4, EqEval.ofNat_toNat_eq, BitVec.add_comm]
      exact hrestE
    const := hfW4
    constAl := by
      have := hfT.2.1
      simp only [show tableAlign ".LCPI761_0" = 16 by decide] at this
      exact this
    outA := by rw [hk5 .rdi (by simp), hrdi4]; exact Area.below hoA hS0 F04 hrsp5' (by omega) fun _ _ h ↦ h
    hdrA := by rw [hrsi5]; exact hdrA
    pointA := by
      rw [hrdx5]; exact Area.below hptRest hS0 F04 hrsp5' (by omega) fun _ _ h ↦ h
    constA := Area.below hfA hS0 F04 hrsp5' (by omega) fun _ _ h ↦ h
    outBuf := by rw [hk5 .rdi (by simp), hrdi4]; exact hbufAp (by simp) hoA
    hdrBuf := by
      rw [hrsi5]
      exact FoldLadder.Apart.mono' (Apart.sub_left (o := 32) hFbuf (ProverX64V3Clmul.Calib.frame_noWrap hst160)
        (by omega)) (by omega) le_rfl
    pointBuf := by
      rw [hrdx5]
      have := Apart.sub_left (o := 24) (hbufAp (by simp) hptA) hptA.2.1 (by simp)
      rwa [show 24 * (p0 :: rest).length - 24 = 24 * rest.length by simp only [List.length_cons]; omega] at this
    constBuf := hbufAp (by simp) hfA
    bufStk := by
      rw [hstk5]
      exact FoldLadder.Apart.mono' hstkBuf (by omega) le_rfl
    outHdr := by
      rw [hk5 .rdi (by simp), hrdi4, hrsi5]
      exact FoldLadder.Apart.symm' (FoldLadder.Apart.mono' (Apart.sub_left (o := 32) (areaF hoA)
        (ProverX64V3Clmul.Calib.frame_noWrap hst160) (by omega)) (by omega) le_rfl) }
  refine call_leaf (l := Field.MultilinearFoldLadder.entryLabel) hpc5 (hfold (S - 160) σ1 c rest buf n n)
    hfpre fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  obtain ⟨hsv6, hdf6, hhk6, hval6, σ2, Ffold, hlive2⟩ := hpost6
  rw [hk5 .rdi (by simp), hrdi4] at hval6 Ffold
  set m5 := st6.data with hm5def
  have hrsp6' : reg m5 .rsp = fb m0 + 8#64 := by
    show rspOf m5 = _; rw [hrsp6, hrsp5]
  -- The frame past its offset `72`, as after the entry.
  have hhigh : ∀ j, 72 ≤ j → j < 168 → m5.dmem.get? (fb m0 + BitVec.ofNat 64 j) = d.dmem.get? (fb m0 + BitVec.ofNat 64 j) := by
    intro j h1 h2
    have ht : (fb m0 + BitVec.ofNat 64 j).toNat = R - 160 + j := by
      rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
    have hq : scratchRet m0 S (fb m0 + BitVec.ofNat 64 j) := hsr.mpr ⟨by omega, by omega⟩
    have hnb : ¬ InRange buf (24 * n) (fb m0 + BitVec.ofNat 64 j) := fun hb ↦ by
      have := hFbuf
      have hbn := hh.2.1
      unfold Apart at this
      unfold NoWrap at hbn
      rw [Runtime.inRange_iff hbn, ht] at hb
      omega
    have hno : ¬ InRange (reg m0 .rdi) 24 (fb m0 + BitVec.ofNat 64 j) := fun hb ↦ by
      have := areaF hoA
      have hon := hoA.2.1
      unfold Apart at this
      unfold NoWrap at hon
      rw [Runtime.inRange_iff hon, ht] at hb
      omega
    rw [KeccakGkr.Frame.get_eq Ffold (FillTab.Frame.not_own F04 (hsmap' _ hq) (hsown _ hq) id)
      (fun hw ↦ by
        rcases hw with hw | hw | hw
        · rw [KeccakGkr.scratch_iff (by rw [hrsp5, hfbN]; omega), hrsp5, hfbN, ht] at hw; omega
        · exact hno hw
        · exact hnb hw) hnb (hk05 _ (hsmap' _ hq) (hsown _ hq)),
      hs45 _ fun hin ↦ by rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN, ht] at hin; omega,
      hs4 _ hnb, hd12,
      KeccakGkr.Frame.get_eq Fmal (hsown _ hq) (fun hs ↦ by
        rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN, ht] at hs; omega) id
        (hkc _ (hsmap' _ hq))]
    exact hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, hb1, hb2⟩ ↦ by
      rw [hmemB] at hw
      obtain ⟨hr, hwn⟩ := bWrites_in w hw
      rw [hr] at hb
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ht, hfbN] at *
      omega
  have hFm5 : Mapped m5.dmem (fb m0) 168 := fun i hi ↦
    KeccakGkr.Frame.kept_at Ffold (hk05 _ (hsmap' _ (hFb i hi)) (hsown _ (hFb i hi)))
      (FillTab.Frame.not_own F04 (hsmap' _ (hFb i hi)) (hsown _ (hFb i hi)) id) fun hb ↦ by
        have ht : (fb m0 + BitVec.ofNat 64 i).toNat = R - 160 + i := by
          rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
        have := hFbuf
        have hbn := hh.2.1
        unfold Apart at this
        unfold NoWrap at hbn
        rw [Runtime.inRange_iff hbn, ht] at hb
        omega
  -- The epilogue.
  let env6 : Env := Env.ofMachine m5 [(fb m0, 168)] (fun _ ↦ 0) 0
  have hwf6 : env6.WFRo := Env.wf_of_ro ⟨⟨hFm5,
      ProverX64V3Clmul.Calib.frame_noWrap hst160⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env6, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm6 : Match env6 callS m5 :=
    match_ofMachine (m := m5) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m5 .rsp = fb m0 + BitVec.ofInt 64 8; rw [hrsp6']; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega, trivial⟩ trivial
  obtain ⟨hmE, hspE, hpopE⟩ := epi_out wEpi.S0 (by simp)
  refine walk_then hp wEpi hwf6 (by simp [AllOf, Stop.RetOk]) (by rw [hpc6]) hm6 ⟨fun st7 h ↦ ?_, trivial⟩
  obtain ⟨hm7, -, hpc7⟩ := h
  set mf := st7.data with hmfdef
  have hdf7 : mf.dmem = m5.dmem := hm7.dmem_eq_ro hwf6 hmE
  have hreg7 : ∀ r v, wEpi.S0.reg r = some v → reg mf r = v.eval env6 := fun r v hv ↦ hm7.regs r v hv
  have hpush : ∀ j < 6, reg mf (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
    rw [hreg7 _ _ (hpopE j hj)]
    show env6.load 0 (112 + 8 * j) 8 = _
    have hw : WordAt m5.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat :=
      (H.push j hj).of_agree fun i hi ↦ by
        rw [FillDbl.addr_ofNat_add]
        exact hhigh _ (by omega) (by omega)
    rw [EqEval.load_of_wordAt' (env := env6) (r := 0) hw, EqEval.ofNat_toNat_eq]
  have hsv : ∀ q, calleeSaved q = true → mf.regs.get64 q = m0.regs.get64 q := fun q hq ↦ by
    cases q <;> simp [calleeSaved] at hq
    · exact hpush 0 (by omega)
    · exact hpush 5 (by omega)
    · exact hpush 1 (by omega)
    · exact hpush 2 (by omega)
    · exact hpush 3 (by omega)
    · exact hpush 4 (by omega)
  have hret : ∀ j < 8, m5.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [← ProverX64V3Clmul.Calib.frame_add 160 j, hhigh _ (by omega) (by omega)]
    exact hdS _ fun hin ↦ by
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN,
        EqTabSer.toNat_add (by rw [hfbN']; omega), hfbN'] at hin
      omega
  -- The effect: the stack and the result; the buffer was the runtime's or unmapped.
  have hborn : ∀ q, InRange buf (24 * n) q → FillTab.Born σ m0 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    rcases (hh.2.2 j hj).1 with h | h | h
    · exact .inl h
    · exact .inr (KeccakGkr.isNone_of_kept hkc h)
    · exact h.elim
  have hsc4 : ∀ {q : BitVec 64}, scratch m4 (S - 160) q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrsp5, hfbN]; omega), hrsp5, hfbN] at hq
    exact hscr.mpr ⟨by omega, by omega⟩
  have hf : Frame rt σ σ2 (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) (fun _ ↦ False) m0 mf :=
    FillTab.Frame.drop_born (((F04.trans Ffold).congr hdf7).mono
      (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) ∨ FillTab.Born σ m0 q)
      (G' := fun q ↦ False ∨ FillTab.Born σ m0 q)
      (fun q hq ↦ by
        rcases hq with (hq | hq) | (hq | hq | hq)
        · exact .inl (.inl hq)
        · exact .inr (hborn q hq)
        · exact .inl (.inl (hsc4 hq))
        · exact .inl (.inr hq)
        · exact .inr (hborn q hq))
      fun q hq ↦ hq.elim (fun h ↦ h.elim) fun hq ↦ .inr (hborn q hq))
  have hlive : σ2.live = σ.live := by rw [hlive2, hlive1, List.erase_cons_head]
  have hnr : n = 2 ^ rest.length := by rw [hndef]; congr 1; omega
  have hval : BytesAt mf.dmem (reg m0 .rdi) (mleValue table (p0 :: rest)).toBytes := by
    rw [mleValue_cons _ _ _ (by omega), ← hnr, hdf7]
    exact bytes_of_eAt hoA.2.1 hval6
  have hhk05 : HoleKept m0 m5 :=
    (((hole_writes (d := 160) (n := 160) ⟨hS0, hR8, hsmap⟩ hsc le_rfl (by omega)).trans hal.2.2).trans
      hhk24).trans hhk6
  have hhk : HoleKept m0 mf := fun q hq hn ↦ by rw [hdf7]; exact hhk05 q hq hn
  refine .done _ (.inl ⟨?_, ?_, post_plain hpre hf hlive hsv (hm7.df.trans hdf6) hhk hval⟩)
  · rw [hpc7]
    exact ProverX64V3Clmul.Calib.load_ret (rest := []) hst160 hret
  · show reg mf .rsp = _
    rw [hreg7 _ _ hspE]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) (m := m5) (rest := []) 160 8

end

end ProverX64V3Clmul.Mle.MleEval
