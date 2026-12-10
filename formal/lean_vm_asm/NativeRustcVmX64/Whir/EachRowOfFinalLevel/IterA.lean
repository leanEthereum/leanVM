module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Clear
public import NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmX64.Code.Vm.Memset.Names
public import NativeRustcVmX64.Code.Vm.RowsLeaf.Names

/-!
# `each_row` with `final_level`'s closure: a query's leaf (x86-64)

At `NativeRustcVmX64.Vm.EachRowOfFinalLevel.label_3` (`Inv j`): `b5` loads query `j` into R14
and zeroes the leaf at 1856 (`memset` through the loader); `b6` calls `Rows::leaf` on the query
into it; `b7` checks its `Some` (`None`: the outcome `false`): at `b8` (`AtB8`, `iter_a`), the
leaf's words at 1856, their count in RDX.
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- **At `b8`**, in iteration `j`: query `j`'s leaf `ws` at 1856. -/
structure AtB8 (rows : RowsW) (m0 : MachineData) (j : Nat) (ws : Array UInt64)
    (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  leaf : rows.leaf ((qsOf m0)[j]'hj) = some ws
  words : WordsAt m.dmem (fb m0 + BitVec.ofNat 64 1856) ws.toList
  rdx : (reg m .rdx).toNat = ws.size
  r15 : reg m .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * j)
  r13 : reg m .r13 = BitVec.ofNat 64 (tableOf m0).size
  rbx : reg m .rbx = fb m0 + BitVec.ofNat 64 1856
  r14 : reg m .r14 = ((qsOf m0)[j]'hj).toBitVec

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- Apart from a part of the second span. -/
theorem apart_sub {x y z : BitVec 64} {n l c : Nat} (h : Apart x n y l)
    (h1 : y.toNat ≤ z.toNat) (h2 : z.toNat + c ≤ y.toNat + l) : Apart x n z c := by
  unfold Apart at h ⊢
  omega

variable [Host] {k : Nat}

/-- **A query's leaf**: from the invariant before query `j`, the exit or `b8`. -/
theorem iter_a (hp : Placed code k)
    (hmemset : Spec (label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hleaf : Spec (label NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows)
      (RowsLeafPost rows))
    (hpre : EachRowFinalPre a q rows m0) {m : MachineData} (h : Inv rows m0 j m)
    (cont : ∀ ws m', AtB8 rows m0 j ws m' →
      Eventually (step1 Host.exe) (Done rows m0) ⟨m', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hl := lay hpre
  have hsp := hl.sp
  have htop := hl.ok.2.1
  have hstk : eachRowFinalStack = 3568 := rfl
  have hqb := qs_bound hpre
  have hsin := pre_sin hpre
  have hsz := qs_size (m0 := m0)
  have hjq := h.hj
  have hg := hpre.2.2.2
  let x := reg m0 .rsi + BitVec.ofNat 64 (8 * j)
  have hqa : x.toNat = (reg m0 .rsi).toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
  -- `b5`: query `j`, `memset`
  have hxg : Apart (gotAddr "memset") 8 x 8 :=
    apart_sub ((hg.1 "memset" (by simp)).2.2.2 (reg m0 .rsi, 8 * (reg m0 .rdx).toNat) (by simp))
      (by show (reg m0 .rsi).toNat ≤ x.toNat; rw [hqa]; omega)
      (by show x.toNat + 8 ≤ (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat; rw [hqa, ← hsz]; omega)
  have hx0 : Apart (stackBelow m0 2416) (2416 + 8) x 8 := by
    have := hl.apart0 hsin.2
    unfold Apart at this ⊢
    rw [hqa]
    rw [hsz] at hjq
    omega
  obtain ⟨hwf5, hm5⟩ := h.fr.got_in hl hg (got_nw hpre) (by intro q h; cases h) (by simp)
    (fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact h.fr.kept _ (hsin.1.1 _ (by rw [← hsz]; omega)))
    (show x.toNat + 8 ≤ 2 ^ 64 by omega) hx0 hxg h.r15
    (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  rw [show Host.addrOf (k + b5Offset) = Host.addrOf (k + b5Offset) from rfl]
  refine exec_then hk5 run_b5 hwf5 (fun _ _ ↦ rfl) hm5 fun st1 hm1 hpc1 ↦ ?_
  have hs1 : SameOutside m.dmem st1.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 1856 1856) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm1 hwf5 (by decide)
  have hfr1 : FR m0 0 st1.data :=
    h.fr.step hl le_rfl (by decide) ((rv hm1 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm1.kept hwf5) hs1 (by decide)
  have hq : (EachRow.envE m0 m 2416 0 [(gotAddr "memset", 8), (x, 8)] (fun _ ↦ 0)
      (Host.addrOf (k + b5Offset + b5.length)).toBitVec).load 2 0 8 =
        ((qsOf m0)[j]'hjq).toBitVec := by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    show (NativeRustcVm.wordOf m.dmem (x + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, query_word hpre h.fr hjq]
  have e1r14 : reg st1.data .r14 = ((qsOf m0)[j]'hjq).toBitVec :=
    (rv hm1 (v := .load 2 0 8) rfl).trans hq
  have e1rdi : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 1856 :=
    (rv hm1 (v := .reg .rbx) rfl).trans h.rbx
  have e1rdx : (reg st1.data .rdx).toNat = 512 := by rw [rv hm1 (v := .lit 512) rfl]; rfl
  have e1rsi : (reg st1.data .rsi).toNat = 0 := by rw [rv hm1 (v := .lit 0) rfl]; rfl
  have e1 : ∀ r, (after b5 queryS).reg r = some (.reg r) → reg st1.data r = reg m r :=
    fun r hr ↦ rv hm1 (by rw [← after_eq run_b5]; exact hr)
  have hout := hfr1.whirIn_frame hl (o := 1856) (c := 512) (N' := 0) (by decide) (by decide)
    (by decide)
  have a1856 := hl.addr (o := 1856) (by decide)
  have a0 := hl.addr (o := 0) (by decide)
  have hP1 : MemsetPre st1.data := by
    unfold MemsetPre
    simp only
    rw [e1rdi, e1rdx]
    refine ⟨hfr1.stackOk hl (by decide), hout.1.1, hout.1.2, ?_⟩
    unfold Apart
    rw [hfr1.rsp, a1856, a0]
    omega
  refine call_then hpc1 hmemset hP1 fun st2 hpc2 hrsp2 hq2 ↦ ?_
  simp only [MemsetPost] at hq2
  obtain ⟨-, -, hsame2, hsv2⟩ := hq2
  rw [e1rdi, e1rdx] at hsame2
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (EachRow.Hit m0 2416 eachRowFinalStack 1856 2368) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr1.rsp0 (N' := 0) (by decide) le_rfl
      (by decide) fun q hq ↦ hsame2 q fun h ↦ hq (.inl ⟨_, List.mem_singleton_self _, h⟩)
  have hfr2 : FR m0 8 st2.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr1 hrsp2 hsv2 hs2 (by decide)
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hfr2 hs2 hsv2
  subst hpc2
  rw [show k + b5Offset + b5.length = k + b6Offset from by rw [Nat.add_assoc, b5_next]]
  have k2 : ∀ r, calleeSaved r = true → (after b5 queryS).reg r = some (.reg r) →
      reg d2 r = reg m r := fun r hc hr ↦ by
    rw [sv hsv2 r hc]; exact e1 r hr
  have hlow2 : Low m0 d2.dmem :=
    (h.low.keep hl le_rfl (by decide) (by decide) (.inr le_rfl) hs1).keep hl (by decide)
      (by decide) (by decide) (.inr le_rfl) hs2
  -- `b6`: `Rows::leaf`
  obtain ⟨hwf6, hm6⟩ := frame_env hpre hfr2 (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk6 run_b6 hwf6 (fun _ _ ↦ rfl) hm6 fun st3 hm3 hpc3 ↦ ?_
  have hs3 : SameOutside d2.dmem st3.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 1856 1856) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm3 hwf6 (by decide)
  have hfr3 : FR m0 0 st3.data :=
    hfr2.step hl le_rfl (by decide) ((rv hm3 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm3.kept hwf6) hs3 (by decide)
  have e3rdi : reg st3.data .rdi = reg m0 .rcx :=
    (rv hm3 (v := .load 0 40 8) rfl).trans (NativeRustcVmX64.Arrays.load_word hlow2.w40)
  have e3rsi : reg st3.data .rsi = ((qsOf m0)[j]'hjq).toBitVec := by
    rw [rv hm3 (v := .reg .r14) rfl]
    show reg d2 .r14 = _
    rw [sv hsv2 .r14 rfl]; exact e1r14
  have e3rdx : reg st3.data .rdx = fb m0 + BitVec.ofNat 64 1856 := by
    rw [rv hm3 (v := .reg .rbx) rfl]
    show reg d2 .rbx = _
    rw [k2 .rbx rfl rfl]; exact h.rbx
  have e3 : ∀ r, (after b6 frameS).reg r = some (.reg r) → reg st3.data r = reg d2 r :=
    fun r hr ↦ rv hm3 (by rw [← after_eq run_b6]; exact hr)
  have hrin := pre_rin hpre
  have hain := pre_ain hpre
  have hqin := pre_qin hpre
  have hout3 := hfr3.whirIn_frame hl (o := 1856) (c := 512) (N' := rowsLeafStack) (by decide)
    (by decide) (by decide)
  have hP3 : RowsLeafPre a q rows st3.data := by
    unfold RowsLeafPre
    simp only
    rw [e3rdi, e3rdx]
    exact ⟨hfr3.stackOk hl (by decide), rowsAt_of_fr hpre hfr3, hrin.1.2, hqin.1.2,
      NativeRustcVmX64.Transcript.apart_callee hrin.2 hfr3.rsp0 hsp (by decide),
      NativeRustcVmX64.Transcript.apart_callee hain.2 hfr3.rsp0 hsp (by decide), hain.1.2,
      NativeRustcVmX64.Transcript.apart_callee hqin.2 hfr3.rsp0 hsp (by decide),
      hout3.1.1, hout3.1.2, hout3.2, frame_apart hpre hrin (o := 1856) (c := 512) (by decide),
      frame_apart hpre hain (o := 1856) (c := 512) (by decide),
      frame_apart hpre hqin (o := 1856) (c := 512) (by decide)⟩
  refine call_then hpc3 hleaf hP3 fun st4 hpc4 hrsp4 hq4 ↦ ?_
  simp only [RowsLeafPost] at hq4
  obtain ⟨hrax4, hws4, hsame4, hsv4⟩ := hq4
  rw [e3rsi, UInt64.ofBitVec_toBitVec] at hrax4 hws4
  rw [e3rdx] at hws4 hsame4
  have hs4 : SameOutside st3.data.dmem st4.data.dmem
      (EachRow.Hit m0 2416 eachRowFinalStack 1856 2368) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr3.rsp0 (N' := rowsLeafStack) (by decide)
      le_rfl (by decide) fun q hq ↦ hsame4 q fun h ↦
        hq (h.elim (fun h' ↦ .inl ⟨_, List.mem_singleton_self _, h'⟩) .inr)
  have hfr4 : FR m0 8 st4.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr3 hrsp4 hsv4 hs4 (by decide)
  obtain ⟨d4, pc4⟩ := st4
  simp only at hpc4 hfr4 hs4 hsv4 hrax4 hws4
  subst hpc4
  rw [show k + b6Offset + b6.length = k + b7Offset from by rw [Nat.add_assoc, b6_next]]
  have k4 : ∀ r, calleeSaved r = true → (after b5 queryS).reg r = some (.reg r) →
      reg d4 r = reg m r := fun r hc hr ↦ by
    rw [sv hsv4 r hc, e3 r (by revert hc; cases r <;> decide)]
    exact k2 r hc hr
  have hlow4 : Low m0 d4.dmem :=
    (hlow2.keep hl le_rfl (by decide) (by decide) (.inr le_rfl) hs3).keep hl (by decide)
      (by decide) (by decide) (.inr le_rfl) hs4
  -- `b7`
  obtain ⟨hwf7, hm7⟩ := frame_env hpre hfr4 0
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk7 run_b7 hwf7 (fun _ h ↦ by cases h) hm7 fun st5 hm5 hpc5 ↦ ?_
  have hfr5 : FR m0 8 st5.data := hfr4.ofBlock hwf7 hm5 rfl (by decide)
  have hd5 : st5.data.dmem = d4.dmem := hm5.dmem_eq hwf7 rfl
  have hrax : (EachRow.envE m0 d4 2416 24 [] (fun _ ↦ 0) 0).regs .rax =
      (okWord (rows.leaf ((qsOf m0)[j]'hjq)).isSome).toBitVec := hrax4
  simp only [PcOk] at hpc5
  cases hlf : rows.leaf ((qsOf m0)[j]'hjq) with
  | none =>
    rw [hlf] at hrax
    split at hpc5
    · rw [show Labels.label label_11 = Host.addrOf (k + b19Offset) from hp.label label_11_at]
        at hpc5
      obtain ⟨d, pc⟩ := st5
      simp only at hpc5 hfr5
      subst hpc5
      exact exit_fail hp hpre hfr5 hjq (by simp [okOf, EachRow.leafOk, hlf])
    · rename_i hc
      exact absurd hc (by simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hrax]; decide)
  | some ws =>
    rw [hlf] at hrax hws4
    split at hpc5
    · rename_i hc
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hrax, Option.isSome_some, okWord,
        ↓reduceIte] at hc
      exact absurd hc (by decide)
    obtain ⟨hrdx4, hw4⟩ := hws4 ws rfl
    have e5 : ∀ r, (after b7 frameS).reg r = some (.reg r) → reg st5.data r = reg d4 r :=
      fun r hr ↦ rv hm5 (by rw [← after_eq run_b7]; exact hr)
    obtain ⟨d5, pc5⟩ := st5
    simp only at hpc5 hfr5 hd5 e5
    subst hpc5
    rw [show k + b7Offset + b7.length = k + b8Offset from by rw [Nat.add_assoc, b7_next]]
    refine cont ws d5 ⟨hfr5, hd5 ▸ hlow4, hjq, h.ok, hlf, hd5 ▸ hw4, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e5 .rdx rfl]; exact hrdx4
    · rw [e5 .r15 rfl, sv hsv4 .r15 rfl, e3 .r15 rfl, sv hsv2 .r15 rfl,
        rv hm1 (v := .ptr 2 0) rfl]
      show x + BitVec.ofInt 64 0 = _
      simp [x]
    · rw [e5 .r13 rfl, k4 .r13 rfl rfl]; exact h.r13
    · rw [e5 .rbx rfl, k4 .rbx rfl rfl]; exact h.rbx
    · rw [e5 .r14 rfl, sv hsv4 .r14 rfl, e3 .r14 rfl, sv hsv2 .r14 rfl]; exact e1r14

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
