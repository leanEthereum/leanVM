module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Mid
public import NativeRustcVmX64.Code.Vm.LanesOf.Names

/-!
# `each_row` with `next_level`'s closure: a leaf's lanes (x86-64)

At `b14` (`AtB14`): `b14` calls `lanes_of` on query `j`'s leaf at 1936 into the lanes at 152: at
`b15` (`AtB15`, `iter_b`), their count in RAX.
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off maxLeafWords)

@[expose] public section

/-- Query `j`'s lanes. -/
abbrev lanesJ (rows : RowsW) (m0 : MachineData) (j : Nat) (hj : j < (qsOf m0).size) :
    Array EW :=
  lanesOf (reg m0 .rdi).toNat (leafJ rows m0 j hj)

/-- **At `b15`**, in iteration `j`, the leaf's lanes at 152, their count in RAX. -/
structure AtB15 (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  hjq : j < (qsOf m0).size
  ok : ∀ i (hi : i < (qsOf m0).size), i ≤ j → (rows.leaf (qsOf m0)[i]).isSome
  mm : MidN rows m0 j m.dmem
  lanes : EWsAt m.dmem (fb m0 + BitVec.ofNat 64 152) (lanesJ rows m0 j hjq).toList
  lsize : (lanesJ rows m0 j hjq).size ≤ 64
  rax : (reg m .rax).toNat = (lanesJ rows m0 j hjq).size
  rbp : reg m .rbp = ((qsOf m0)[j]'hjq).toBitVec
  rbx : reg m .rbx = BitVec.ofNat 64 j
  r14 : reg m .r14 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1))
  r13 : reg m .r13 = fb m0 + BitVec.ofNat 64 152
  r12 : reg m .r12 = fb m0 + BitVec.ofNat 64 1440
  r15 : reg m .r15 = BitVec.ofNat 64 (tableOf m0).size

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

variable [Host] {k : Nat}

/-- **A leaf's lanes**: from `b14` to `b15`. -/
theorem iter_b (hp : Placed code k)
    (hlanes : Spec (label NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (c : Ctx a q rows m0) {m : MachineData} (h : AtB14 rows m0 j m)
    (cont : ∀ m', AtB15 rows m0 j m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b15Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b14Offset)⟩ := by
  have hl := lay c
  have hjq := h.hjq
  have hws : (leafJ rows m0 j hjq).size ≤ 64 := h.lsize
  -- `b14`: `lanes_of`
  obtain ⟨hwf, hm⟩ := frame_env c h.fr
    (Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b14Offset + b14.length)).toBitVec
  have hk14 : b14.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b14Offset) :=
    b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk14 run_b14 hwf (fun _ _ ↦ rfl) hm fun st1 hm1 hpc1 ↦ ?_
  have hs1 : SameOutside m.dmem st1.data.dmem (EachRow.Hit m0 2496 eachRowNextStack 1432 1432) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm1 hwf (by decide)
  have hfr1 : FR m0 0 st1.data :=
    h.fr.step hl le_rfl (by decide) ((rv hm1 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm1.kept hwf) hs1 (by decide)
  have hmm1 := h.mm.keep c le_rfl (by decide) (.inl le_rfl) (by decide) hs1
  have e1rdi : reg st1.data .rdi = reg m0 .rdi :=
    (rv hm1 (v := .load 0 80 8) rfl).trans (NativeRustcVmX64.Arrays.load_word h.mm.low.w80)
  have e1rsi : reg st1.data .rsi = fb m0 + BitVec.ofNat 64 1936 :=
    (rv hm1 (v := .reg .r13) rfl).trans h.r13
  have e1rdx : (reg st1.data .rdx).toNat = (leafJ rows m0 j hjq).size :=
    (congrArg BitVec.toNat (rv hm1 (v := .reg .rdx) rfl)).trans h.rdx
  have e1rcx : reg st1.data .rcx = fb m0 + BitVec.ofNat 64 152 :=
    (rv hm1 (v := .ptr 0 152) rfl).trans (EachRow.eval_ptr0 152)
  have e1r13 : reg st1.data .r13 = fb m0 + BitVec.ofNat 64 152 :=
    (rv hm1 (v := .ptr 0 152) rfl).trans (EachRow.eval_ptr0 152)
  have hleaf1 : WordsAt st1.data.dmem (fb m0 + BitVec.ofNat 64 1936)
      (leafJ rows m0 j hjq).toList := by
    refine EachRow.keep_frame hl le_rfl (by decide) hs1 (by decide) (.inr ⟨by decide, ?_⟩) h.leaf
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
    omega
  have a152 := hl.addr (o := 152) (by decide)
  have a1936 := hl.addr (o := 1936) (by decide)
  have hP : LanesOfPre st1.data := by
    unfold LanesOfPre
    rw [e1rsi, e1rdx, e1rcx]
    refine ⟨hfr1.stackOk hl (by decide), hws,
      hfr1.whirIn_frame hl (by decide) (by omega) (by decide),
      hfr1.whirIn_frame hl (by decide) (by decide) (by decide), ?_⟩
    unfold Apart
    rw [a152, a1936]
    have : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc1 hlanes hP fun st2 hpc2 hrsp2 hq2 ↦ ?_
  simp only [LanesOfPost] at hq2
  obtain ⟨hax, hew, hch, hsv⟩ := hq2
  have hwsl : wordSlice st1.data (fb m0 + BitVec.ofNat 64 1936) (reg st1.data .rdx).toNat =
      leafJ rows m0 j hjq := by
    unfold wordSlice
    rw [e1rdx]
    have := NativeRustcVm.wordsOf_of_wordsAt hleaf1
    rw [Array.length_toList] at this
    rw [this, Array.toArray_toList]
  rw [e1rsi, hwsl, e1rdi] at hax hew
  rw [e1rcx] at hew hch
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 152 1176) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr1.rsp0 (N' := lanesOfStack) (by decide)
      le_rfl (by decide) hch
  have hfr2 : FR m0 8 st2.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr1 hrsp2 hsv hs2 (by decide)
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hfr2 hs2 hsv hax hew
  subst hpc2
  have k2 : ∀ r, calleeSaved r = true → r ≠ .r13 → reg d2 r = reg m r := fun r hc hr ↦ by
    rw [sv hsv r hc]
    exact rv hm1 (v := .reg r) (by revert hc hr; cases r <;> decide)
  refine cont d2 ⟨hfr2, hjq, h.ok, hmm1.keep c (by decide) (by decide) (.inl (by decide))
    (by decide) hs2, hew, ?_, hax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (EachRow.lanesOf_size_le _ _).trans h.lsize
  · rw [k2 .rbp rfl (by decide)]; exact h.rbp
  · rw [k2 .rbx rfl (by decide)]; exact h.rbx
  · rw [k2 .r14 rfl (by decide)]; exact h.r14
  · rw [sv hsv .r13 rfl]; exact e1r13
  · rw [k2 .r12 rfl (by decide)]; exact h.r12
  · rw [k2 .r15 rfl (by decide)]; exact h.r15

end

end NativeRustcVmX64.Whir.EachRowOfNextLevel
