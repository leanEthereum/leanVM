module

public import NativeRustcVmX64.Layout.PlacementsOf.Turn3

/-!
# `placements_of` on x86-64: the stacked columns' sizes summed (`b29` to `b33`)

After the third loop, `b29` takes the stack's log-size `max(16, total_log)` into RAX, `8 n` into
R14 and starts the sum at `0` (`to4`, `I4 m0 0`). At `.L19` (`I4 m0 j`) the sizes `2^κ` of the
first `j` stacked columns are summed in RDX (`psum`); a turn (`turn4`: `b30`, `b31`, `b32`) adds
the `j`th, read from `block_sizes` at the byte offset RSI, and `loop4` all `106`, to `.L22`.
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)
open NativeRustcVm.Layout.PlacementsOf

@[expose] public section

/-- The sizes `2^κ` of the first `j` stacked columns. -/
def psum (κ : Nat → Nat) (j : Nat) : Nat := ((blockList.take j).map fun c ↦ 2 ^ κ c).sum

section
variable [Labels]

/-- **The fourth loop** at `.L19`: the sizes of the first `j` stacked columns summed. -/
structure I4 (m0 : MachineData) (j : Nat) (d : MachineData) : Prop where
  b : B m0 8 d
  le : j ≤ 106
  rsi : (reg d .rsi).toNat = 8 * j
  r14 : (reg d .r14).toNat = 8 * 106
  rdx : (reg d .rdx).toNat = psum (κ m0) j
  rax : (reg d .rax).toNat = max 16 (log2Ceil (sumF (κ m0) 0))
  out : WordAt d.dmem (off (fb m0) 16) (UInt64.ofBitVec (oo m0))
  sizes : SizesAt m0 d.dmem
  pl : ∀ c < 208, PlacementWAt d.dmem (off (pp m0) (24 * c)) (plF (κ m0) c)

end

end

public section

theorem psum_succ (κ : Nat → Nat) {j : Nat} (hj : j < 106) :
    psum κ (j + 1) = psum κ j + 2 ^ κ (blockList[j]'(by rw [blockList_length]; exact hj)) := by
  unfold psum
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [blockList_length]; exact hj)]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem psum_full (κ : Nat → Nat) : psum κ 106 = sumF κ 0 := by
  rw [← placed_eq]
  unfold psum
  rw [show 106 = blockList.length from blockList_length.symm, List.take_length]

theorem psum_le (κ : Nat → Nat) (j : Nat) : psum κ j ≤ sumF κ 0 := by
  rw [← psum_full]
  unfold psum
  have h := congrArg (fun l ↦ (l.map fun c ↦ 2 ^ κ c).sum) (List.take_append_drop j blockList)
  simp only [List.map_append, List.sum_append] at h
  rw [show blockList.take 106 = blockList from by
    rw [show 106 = blockList.length from blockList_length.symm, List.take_length]]
  omega

theorem shiftCount_eq {y : BitVec 64} {s : Nat} (hy : y.toNat = s) (hs : s < 64) :
    shiftCount .W64 y = s := by
  simp only [shiftCount, shiftMask]
  rw [toNat_low, Nat.mod_eq_of_lt (by simp [Width.bits]; omega), hy]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

theorem shr_eval (x y : BitVec 64) {s : Nat} (hy : y.toNat = s) (hs : s < 64) :
    (BinOp.apply .shr .W64 x y).toNat = x.toNat >>> s := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_eq hy hs]
  exact BitVec.toNat_ushiftRight x s

/-- `~(-1 << s)`, the mask of `s` ones. -/
theorem mask_eval (y : BitVec 64) {s : Nat} (hy : y.toNat = s) (hs : s < 64) :
    (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) y)).toNat =
      2 ^ s - 1 := by
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount_eq hy hs]
  have e : ∀ s < 64, (~~~(BitVec.ofNat 64 18446744073709551615 <<< s)).toNat = 2 ^ s - 1 := by
    decide +kernel
  exact e s hs

/-- `x - 6`, as `lea -6(%rax)`. -/
theorem sub6_eval (x : BitVec 64) (h : 6 ≤ x.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551610)).toNat = x.toNat - 6 := by
  have e : BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551610) = x - 6#64 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

/-- The stack's log-size, at most `44`: the stacked columns fit `2^44` words. -/
theorem log2Ceil_le_44 (κ : Nat → Nat) (hk : ∀ c < 208, κ c ≤ 36) :
    log2Ceil (sumF κ 0) ≤ 44 := by
  have := sumF_le κ 0 hk
  unfold log2Ceil
  exact bitLength_le (by omega)

section
variable [Labels] {m0 : MachineData}

theorem Facts.L_le (hF : Facts m0) : log2Ceil (sumF (κ m0) 0) ≤ 44 :=
  log2Ceil_le_44 _ fun _ hc ↦ hF.κ_le hc

end

variable [Host] {k : Nat} {m0 : MachineData}

/-- A block of the frame from a start state other than `bodyS`, registers only. -/
theorem stepS (hF : Facts m0) {ds : List Directive} {kk : Nat} {Sy0 Sy1 : SState} {x : Exit}
    {st : MachineState} {Q : MachineState → Prop} (hk : ds.IsInfixAt Host.prog kk)
    (hx : exec ds Sy0 = some (Sy1, x))
    (hret : ∀ l, x = .call l → (0 : BitVec 64) = (Host.addrOf (kk + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf kk) (hb : B m0 8 st.data)
    (hm : Match (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0) Sy0 st.data)
    (hok : MidOk 4288 8 slots Sy1 = true) (hmem : Sy1.mem = [])
    (cont : ∀ st', Match (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0) Sy1 st'.data →
      PcOk (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0) x (Host.addrOf (kk + ds.length)) st' →
      B m0 8 st'.data → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hwf := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hb hF.stack (by decide)
  exact exec_at hk hx hwf hret hpc hm fun st' hm' hpc' ↦
    cont st' hm' hpc' (hb.of_block0 hF.stack (by decide) hm' hok slots_le) (hm'.dmem_eq hwf hmem)

/-- **`b29`**: the stack's log-size, `8 n`, the sum's start. -/
theorem to4 (hp : Placed code k) (hF : Facts m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b29Offset)) (hI : I3 m0 208 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset) ∧
      I4 m0 0 s.data) st := by
  set L := log2Ceil (sumF (κ m0) 0) with hL
  have hL44 : L ≤ 44 := hF.L_le
  obtain ⟨hok, hmem, hax, h14, hdx, hsi, hK⟩ := ok_b29
  refine step0 hF (b29_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b29 nofun hpc hI.b hok hmem
    fun st1 hm1 hpc1 hb1 hd1 ↦ .done _ ⟨hpc1.trans rfl, ?_⟩
  have hld : ((Sym.load 0 24 8).eval (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0)).toNat = L := by
    show ((frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0).load 0 24 8).toNat = _
    rw [load_ofMachine (o := 24) rfl hI.tot, UInt64.toNat_toBitVec, toNat_toUInt64 (by omega)]
  have hK' := fun r (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15]) ↦ kreg hm1 hK hr
  refine ⟨hb1, by omega, ?_, ?_, ?_, ?_, hd1 ▸ hI.out, hd1 ▸ hI.sizes, fun c hc ↦ hd1 ▸ hI.pl c hc⟩
  · show (st1.data.regs.get64 .rsi).toNat = _; rw [hm1.regs .rsi _ hsi]; rfl
  · show (st1.data.regs.get64 .r14).toNat = _
    rw [hm1.regs .r14 _ h14]
    exact shl_eval _ _ hI.r14 (b := 3) rfl (by omega) (by omega)
  · show (st1.data.regs.get64 .rdx).toNat = _; rw [hm1.regs .rdx _ hdx]; rfl
  · show (st1.data.regs.get64 .rax).toNat = _
    rw [hm1.regs .rax _ hax]
    show (if (SBool.not (SBool.cmp .ult .W64 (.load 0 24 8) (.lit 17))).eval _ = true then
      (Sym.load 0 24 8).eval _ else BitVec.ofNat 64 16).toNat = _
    rw [SBool.eval, ult_eval, hld]
    by_cases h : L < 17
    · rw [decide_eq_true (show L < ((Sym.lit 17).eval (frameEnv m0 st.data 4288 []
        (fun _ ↦ 0) 0)).toNat from h)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [lit_toNat (by decide)]; omega
    · rw [decide_eq_false (show ¬ L < ((Sym.lit 17).eval (frameEnv m0 st.data 4288 []
        (fun _ ↦ 0) 0)).toNat from h)]
      simp only [Bool.not_false, ↓reduceIte]
      rw [hld]; omega

/-- **A turn of the fourth loop**: the `j`th stacked column's size added, or out at `.L22`. -/
theorem turn4 (hp : Placed code k) (hF : Facts m0) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset)) (hI : I4 m0 j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (j < 106 ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset) ∧
      I4 m0 (j + 1) s.data) ∨ (j = 106 ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b34Offset) ∧
        I4 m0 106 s.data)) st := by
  -- `b30`: the end?
  obtain ⟨hok0, hmem0, hK0⟩ := ok_b30
  refine step0 hF (b30_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b30 nofun hpc hI.b hok0
    hmem0 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hK1 := fun r (hr : r ∈ Reg64.rax :: .rdx :: .rsi :: cs) ↦ kreg hm1 hK0 hr
  have hI1 : I4 m0 j st1.data :=
    ⟨hb1, hI.le, by rw [hK1 .rsi (by simp)]; exact hI.rsi,
      by rw [hK1 .r14 (by simp [cs])]; exact hI.r14, by rw [hK1 .rdx (by simp)]; exact hI.rdx,
      by rw [hK1 .rax (by simp)]; exact hI.rax, hd1 ▸ hI.out, hd1 ▸ hI.sizes,
      fun c hc ↦ hd1 ▸ hI.pl c hc⟩
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := 8 * 106 = 8 * j) hpc1 (by
    rw [eq_eval]
    have e1 : ((Sym.reg .r14).eval (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0)).toNat = 8 * 106 :=
      hI.r14
    have e2 : ((Sym.reg .rsi).eval (frameEnv m0 st.data 4288 [] (fun _ ↦ 0) 0)).toNat = 8 * j :=
      hI.rsi
    rw [e1, e2])
  by_cases hj : j = 106
  · subst hj
    exact .done _ (.inr ⟨rfl, (hy rfl).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_22_at), hI1⟩)
  have hj' : j < 106 := by have := hI.le; omega
  have hbl : j < blockList.length := by rw [blockList_length]; exact hj'
  set c := blockList[j] with hc
  have hc194 : c < 208 := lt_of_mem_blockList (List.getElem_mem _)
  have hκ := hF.κ_le hc194
  -- `b31`: `block_sizes[j]`
  have hm2 : Match (frameEnv m0 st1.data 4288 [] (fun _ ↦ 0) 0) sizS st1.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb1.fr.rsp_eval, trivial⟩ trivial
      ⟨by show (reg st1.data .rsi).toNat < 848; rw [hI1.rsi]; omega, trivial⟩ trivial
  obtain ⟨hok2, hmem2, hcx2, hK2⟩ := ok_b31
  refine stepS hF (b31_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b31 nofun
    (hno (by omega)) hb1 hm2 hok2 hmem2 fun st2 hm3 hpc2 hb2 hd2 ↦ ?_
  have hld : (Sym.loadx 0 32 (.reg .rsi) 8).eval (frameEnv m0 st1.data 4288 [] (fun _ ↦ 0) 0) =
      (κ m0 c).toUInt64.toBitVec := by
    show (frameEnv m0 st1.data 4288 [] (fun _ ↦ 0) 0).load 0 (32 + (reg st1.data .rsi).toNat)
      8 = _
    rw [hI1.rsi]
    exact load_ofMachine rfl (hI1.sizes j hj')
  have hκ64 : (κ m0 c).toUInt64.toBitVec.toNat = κ m0 c := toNat_toUInt64 (by omega)
  have hcx : (reg st2.data .rcx).toNat = κ m0 c := by
    show (st2.data.regs.get64 .rcx).toNat = _
    rw [hm3.regs .rcx _ hcx2, hld, hκ64]
  have hK2' := fun r (hr : r ∈ Reg64.rax :: .rdx :: .rsi :: cs) ↦ kreg hm3 hK2 hr
  simp only [PcOk] at hpc2
  obtain ⟨-, hno2⟩ := pc_of (P := ¬ κ m0 c < 64) hpc2 (by
    rw [SBool.eval, ult_eval, hld, hκ64, decide_not]; rfl)
  -- `b32`: the size added
  obtain ⟨hok3, hmem3, hdx3, hsi3, hK3⟩ := ok_b32
  refine step0 hF (b32_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b32 nofun
    ((hno2 (by omega)).trans rfl) hb2 hok3 hmem3 fun st3 hm4 hpc3 hb3 hd3 ↦ ?_
  have hsum := psum_le (κ m0) (j + 1)
  have hsumF := hF.sumF_le' 0
  have hstep : psum (κ m0) (j + 1) = psum (κ m0) j + 2 ^ κ m0 c := psum_succ (κ m0) hj'
  have hpow : ((Sym.bin .shl .W64 (.lit 1) (.reg .rcx)).eval
      (frameEnv m0 st2.data 4288 [] (fun _ ↦ 0) 0)).toNat = 2 ^ κ m0 c := by
    have := shl_eval (BitVec.ofNat 64 1) (reg st2.data .rcx) (a := 1) rfl hcx (by omega)
      (by have := Nat.pow_le_pow_right (n := 2) (by decide) hκ; omega)
    rw [Nat.one_mul] at this
    exact this
  have hdx2 : ((Sym.reg .rdx).eval (frameEnv m0 st2.data 4288 [] (fun _ ↦ 0) 0)).toNat =
      psum (κ m0) j := by
    show (reg st2.data .rdx).toNat = _; rw [hK2' .rdx (by simp), hI1.rdx]
  simp only [PcOk] at hpc3
  obtain ⟨hy3, -⟩ := pc_of (P := ¬ 2 ^ 64 ≤ 2 ^ κ m0 c + psum (κ m0) j) hpc3
    (by rw [SBool.eval, addC_eval, hpow, hdx2, decide_not])
  have hK3' := fun r (hr : r ∈ Reg64.rax :: cs) ↦ kreg hm4 hK3 hr
  refine .done _ (.inl ⟨hj', (hy3 (by omega)).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_19_at),
    hb3, by omega, ?_, ?_, ?_, ?_, hd3 ▸ hd2 ▸ hI1.out, hd3 ▸ hd2 ▸ hI1.sizes,
    fun c hc ↦ hd3 ▸ hd2 ▸ hI1.pl c hc⟩)
  · show (st3.data.regs.get64 .rsi).toNat = _
    rw [hm4.regs .rsi _ hsi3]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st2.data .rsi)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hK2' .rsi (by simp), hI1.rsi,
      BitVec.toNat_ofNat]
    omega
  · rw [hK3' .r14 (by simp [cs]), hK2' .r14 (by simp [cs])]; exact hI1.r14
  · show (st3.data.regs.get64 .rdx).toNat = _
    rw [hm4.regs .rdx _ hdx3]
    show (BinOp.apply .add .W64 _ _).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    rw [hpow, hdx2, hstep]
    omega
  · rw [hK3' .rax (by simp), hK2' .rax (by simp)]; exact hI1.rax

/-- **The fourth loop**, from `.L19` to `.L22` with every stacked column's size summed. -/
theorem loop4 (hp : Placed code k) (hF : Facts m0) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset)) (hI : I4 m0 j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b34Offset) ∧
      I4 m0 106 s.data) st :=
  Sym.loop (fun n s ↦ ∃ j, j ≤ 106 ∧ 107 - j = n ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset) ∧
      I4 m0 j s.data)
    (fun n s ⟨j, hj, hn, hpc, hI⟩ ↦ Eventually.mono (turn4 hp hF hpc hI) fun s' h ↦ by
      rcases h with ⟨hlt, hpc', hI'⟩ | ⟨-, hpc', hI'⟩
      · exact Or.inr ⟨107 - (j + 1), by omega, j + 1, by omega, rfl, hpc', hI'⟩
      · exact Or.inl ⟨hpc', hI'⟩)
    ⟨j, hI.le, rfl, hpc, hI⟩

end

end NativeRustcVmX64.Layout.PlacementsOf
