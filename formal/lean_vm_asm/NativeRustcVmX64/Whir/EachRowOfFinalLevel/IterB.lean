module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterA
public import NativeRustcVmX64.Code.Vm.LanesOf.Names

/-!
# `each_row` with `final_level`'s closure: a leaf's lanes (x86-64)

At `b8` (`AtB8`): `b8` steps R15 to the next query; `b9` clears the lanes at 72 (`clear_loop`);
`b10` calls `lanes_of` on the leaf into them: at `b11` (`AtB11`, `iter_b`), the lanes' count in
RAX, their address in R12.
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- A leaf's lanes. -/
abbrev lanesJ (m0 : MachineData) (ws : Array UInt64) : Array EW :=
  lanesOf (reg m0 .rdi).toNat ws

/-- **At `b11`**, in iteration `j`, the leaf's lanes at 72. -/
structure AtB11 (rows : RowsW) (m0 : MachineData) (j : Nat) (ws : Array UInt64)
    (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  leaf : rows.leaf ((qsOf m0)[j]'hj) = some ws
  lanes : EWsAt m.dmem (fb m0 + BitVec.ofNat 64 72) (lanesJ m0 ws).toList
  lsize : (lanesJ m0 ws).size ≤ 64
  rax : (reg m .rax).toNat = (lanesJ m0 ws).size
  r12 : reg m .r12 = fb m0 + BitVec.ofNat 64 72
  r15 : reg m .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1))
  r13 : reg m .r13 = BitVec.ofNat 64 (tableOf m0).size
  rbx : reg m .rbx = fb m0 + BitVec.ofNat 64 1856
  r14 : reg m .r14 = ((qsOf m0)[j]'hj).toBitVec

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- A leaf has at most `MAX_LEAF_WORDS` words. -/
theorem leaf_le [Labels] (hpre : EachRowFinalPre a q rows m0) {x : UInt64} {ws : Array UInt64}
    (h : rows.leaf x = some ws) : ws.size ≤ 64 := by
  rw [EachRow.leaf_size h]
  exact (pre_rows hpre).width_le

variable [Host] {k : Nat}

/-- **A leaf's lanes**: from `b8` to `b11`. -/
theorem iter_b (hp : Placed code k)
    (hlanes : Spec (label NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hpre : EachRowFinalPre a q rows m0) {ws : Array UInt64} {m : MachineData}
    (h : AtB8 rows m0 j ws m)
    (cont : ∀ m', AtB11 rows m0 j ws m' →
      Eventually (step1 Host.exe) (Done rows m0) ⟨m', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have hl := lay hpre
  have hsp := hl.sp
  have htop := hl.ok.2.1
  have hws := leaf_le hpre h.leaf
  -- `b8`
  obtain ⟨hwf, hm⟩ := frame_env hpre h.fr 0
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk8 run_b8 hwf (fun _ h ↦ by cases h) hm fun st8 hm8 hpc8 ↦ ?_
  have hfr8 : FR m0 8 st8.data := h.fr.ofBlock hwf hm8 rfl (by decide)
  have hd8 : st8.data.dmem = m.dmem := hm8.dmem_eq hwf rfl
  have e8 : ∀ r, (after b8 frameS).reg r = some (.reg r) → reg st8.data r = reg m r :=
    fun r hr ↦ rv hm8 (by rw [← after_eq run_b8]; exact hr)
  have hr15 : reg st8.data .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [rv hm8 (v := .bin .add .W64 (.lit 8) (.reg .r15)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 8 + reg m .r15 = _
    rw [h.r15, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hrax8 : reg st8.data .rax = BitVec.ofNat 64 (56 + 64 * 0) := rv hm8 (v := .lit 56) rfl
  obtain ⟨d8, pc8⟩ := st8
  simp only [PcOk] at hpc8
  simp only at hfr8 hd8 e8 hr15 hrax8 hm8
  subst hpc8
  rw [show k + b8Offset + b8.length = k + b9Offset from by rw [Nat.add_assoc, b8_next]]
  -- `b9`
  refine clear_loop hp hpre (ms := d8) ?_ 15 0 d8 rfl (by decide) hfr8 hrax8 (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
  intro m9 hfr9 hs9 hk9
  have hlow9 : Low m0 m9.dmem :=
    (hd8 ▸ h.low).keep hl (by decide) (by decide) (by decide) (.inl (by decide)) hs9
  have hw9 : WordsAt m9.dmem (fb m0 + BitVec.ofNat 64 1856) ws.toList :=
    EachRow.keep_frame hl (by decide) (by decide) hs9 (by decide)
      (.inr ⟨by decide, by rw [NativeRustcVm.length_wordsBytes, Array.length_toList]; omega⟩)
      (hd8 ▸ h.words)
  -- `b10`: `lanes_of`
  obtain ⟨hwf10, hm10⟩ := frame_env hpre hfr9 (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  have hk10 : b10.IsInfixAt Host.prog (k + b10Offset) :=
    b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk10 run_b10 hwf10 (fun _ _ ↦ rfl) hm10 fun st1 hm1 hpc1 ↦ ?_
  have hs1 : SameOutside m9.dmem st1.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 72 72) :=
    EachRow.hit_of_block hl le_rfl (by decide) hm1 hwf10 (by decide)
  have hfr1 : FR m0 0 st1.data :=
    hfr9.step hl le_rfl (by decide) ((rv hm1 (v := .ptr 0 0) rfl).trans (EachRow.eval_ptr0 0))
      (hm1.kept hwf10) hs1 (by decide)
  have e1 : ∀ r, (after b10 frameS).reg r = some (.reg r) → reg st1.data r = reg m9 r :=
    fun r hr ↦ rv hm1 (by rw [← after_eq run_b10]; exact hr)
  have e1rdi : reg st1.data .rdi = reg m0 .rdi :=
    (rv hm1 (v := .load 0 24 8) rfl).trans (NativeRustcVmX64.Arrays.load_word hlow9.w24)
  have e1rsi : reg st1.data .rsi = fb m0 + BitVec.ofNat 64 1856 := by
    rw [rv hm1 (v := .reg .rbx) rfl]
    show reg m9 .rbx = _
    rw [hk9 .rbx (by simp [keepL]), e8 .rbx rfl, h.rbx]
  have e1rdx : (reg st1.data .rdx).toNat = ws.size := by
    rw [e1 .rdx rfl, hk9 .rdx (by simp [keepL]), e8 .rdx rfl, h.rdx]
  have e1rcx : reg st1.data .rcx = fb m0 + BitVec.ofNat 64 72 :=
    (rv hm1 (v := .ptr 0 72) rfl).trans (EachRow.eval_ptr0 72)
  have e1r12 : reg st1.data .r12 = fb m0 + BitVec.ofNat 64 72 :=
    (rv hm1 (v := .ptr 0 72) rfl).trans (EachRow.eval_ptr0 72)
  have hw1 : WordsAt st1.data.dmem (fb m0 + BitVec.ofNat 64 1856) ws.toList :=
    EachRow.keep_frame hl le_rfl (by decide) hs1 (by decide)
      (.inr ⟨by decide, by rw [NativeRustcVm.length_wordsBytes, Array.length_toList]; omega⟩) hw9
  have a72 := hl.addr (o := 72) (by decide)
  have a1856 := hl.addr (o := 1856) (by decide)
  have hP1 : LanesOfPre st1.data := by
    unfold LanesOfPre
    rw [e1rsi, e1rdx, e1rcx]
    refine ⟨hfr1.stackOk hl (by decide), hws,
      hfr1.whirIn_frame hl (by decide) (by omega) (by decide),
      hfr1.whirIn_frame hl (by decide) (by decide) (by decide), ?_⟩
    unfold Apart
    rw [a72, a1856]
    have : lanesBytes = 1024 := rfl
    omega
  refine call_then hpc1 hlanes hP1 fun st2 hpc2 hrsp2 hq2 ↦ ?_
  simp only [LanesOfPost] at hq2
  obtain ⟨hax, hew, hch, hsv2⟩ := hq2
  have hwsl : wordSlice st1.data (reg st1.data .rsi) (reg st1.data .rdx).toNat = ws := by
    unfold wordSlice
    rw [e1rsi, e1rdx]
    have := NativeRustcVm.wordsOf_of_wordsAt hw1
    rw [Array.length_toList] at this
    rw [this, Array.toArray_toList]
  rw [hwsl, e1rdi] at hax hew
  rw [e1rcx] at hew hch
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (EachRow.Hit m0 2416 eachRowFinalStack 72 1096) :=
    EachRow.hit_of_call hl (by decide) (by decide) hfr1.rsp0 (N' := lanesOfStack) (by decide)
      le_rfl (by decide) hch
  have hfr2 : FR m0 8 st2.data :=
    EachRow.Fr.call hl (by decide) (by decide) hfr1 hrsp2 hsv2 hs2 (by decide)
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hfr2 hs2 hsv2 hax hew
  subst hpc2
  rw [show k + b10Offset + b10.length = k + b11Offset from by rw [Nat.add_assoc, b10_next]]
  have k2 : ∀ r, calleeSaved r = true → (after b10 frameS).reg r = some (.reg r) →
      reg d2 r = reg m9 r := fun r hc hr ↦ by
    rw [sv hsv2 r hc, e1 r hr]
  have hls : (lanesJ m0 ws).size ≤ 64 :=
    Nat.le_trans (EachRow.lanesOf_size_le (reg m0 .rdi).toNat ws) hws
  refine cont d2 ⟨hfr2,
    (hlow9.keep hl le_rfl (by decide) (by decide) (.inl (by decide)) hs1).keep hl (by decide)
      (by decide) (by decide) (.inl (by decide)) hs2,
    h.hj, h.ok, h.leaf, hew, hls, hax, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sv hsv2 .r12 rfl]; exact e1r12
  · rw [k2 .r15 rfl rfl, hk9 .r15 (by simp [keepL])]; exact hr15
  · rw [k2 .r13 rfl rfl, hk9 .r13 (by simp [keepL]), e8 .r13 rfl]; exact h.r13
  · rw [k2 .rbx rfl rfl, hk9 .rbx (by simp [keepL]), e8 .rbx rfl]; exact h.rbx
  · rw [k2 .r14 rfl rfl, hk9 .r14 (by simp [keepL]), e8 .r14 rfl]; exact h.r14

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
