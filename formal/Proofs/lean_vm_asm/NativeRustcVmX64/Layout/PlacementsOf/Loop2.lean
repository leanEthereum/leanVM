module

public import NativeRustcVmX64.Layout.PlacementsOf.Mid

/-!
# `placements_of` on x86-64: the second loop (`b18` to `b20`)

At the head (`I2 m0 i`) the offsets of the first `i` stacked columns are copied into `offsets`; a
turn (`turn2`, `b18`, `b19`) copies the `i`th, `loop2` all `98`; `b20` starts the third loop at
column `0` (`to3`, `I3 m0 0 0`).
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)
open NativeRustcVm.Layout.PlacementsOf

@[expose] public section

section
variable [Labels]

/-- The third loop's state apart from its counters: the placements of the columns below `n`
written. -/
structure Kept3 (m0 : MachineData) (n : Nat) (d : MachineData) : Prop where
  b : B m0 8 d
  rbx : reg d .rbx = oo m0
  rbp : reg d .rbp = rodataAddr .keccakVirtual
  r12 : reg d .r12 = kk m0
  r13 : (reg d .r13).toNat = log2Ceil (sumF (κ m0) 0)
  r14 : (reg d .r14).toNat = lit% stackedCount
  sizes : SizesAt m0 d.dmem
  offs : ∀ c ∈ blockList, WordAt d.dmem (off (fb m0) (2368 + 8 * c))
    (sumF (κ m0) (keyF (κ m0) c)).toUInt64
  pl : ∀ c < n, PlacementWAt d.dmem (off (pp m0) (24 * c)) (plF (κ m0) c)

/-- **The third loop**, in the turn at the even column `c`, the columns below `n` written. -/
structure I3 (m0 : MachineData) (c n : Nat) (d : MachineData) : Prop extends Kept3 m0 n d where
  even : c % 2 = 0
  rax : (reg d .rax).toNat = c + 1
  r15 : reg d .r15 = off (pp m0) (24 * c + 40)

end

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- **A turn of the second loop**: the offset of stacked column `i` copied into `offsets`. -/
theorem turn2 (hp : Placed code k) (hF : Facts m0) {i : Nat} (hi : i < lit% stackedCount) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b18Offset)) (hI : I2 m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (i + 1 < lit% stackedCount ∧ s.pc =
      Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b18Offset) ∧
      I2 m0 (i + 1) s.data) ∨ (i + 1 = lit% stackedCount ∧ s.pc =
        Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b20Offset) ∧ I2 m0 lit% stackedCount s.data)) st := by
  have hrsp := hF.rsp
  have hbl : i < blockList.length := by rw [blockList_length]; exact hi
  set c := blockList[i] with hc
  have hclt : c < lit% columnCountW := lt_of_mem_blockList (List.getElem_mem _)
  have hfb := hF.fb_toNat
  -- `b18`: `c = block_cols[i]`
  have p0 := hF.part (o := 800 + 8 * i) (l := 8) hI.b (by omega)
  have hwf0 := Env.wf_of (env := Env.ofMachine st.data [(off (fb m0) (800 + 8 * i), 8)]
    (fun _ ↦ 0) 0) ⟨⟨p0.1, p0.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match (Env.ofMachine st.data [(off (fb m0) (800 + 8 * i), 8)] (fun _ ↦ 0) 0)
      rdS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    beta_reduce
    rw [idx_eval]
    show reg st.data .rsp + BitVec.ofNat 64 (8 * (reg st.data .rax).toNat) =
      off (fb m0) (800 + 8 * i) + BitVec.ofInt 64 (-792)
    rw [show reg st.data .rsp = _ from hI.b.fr.sp, hI.rax, add_negative_offset _ (-792) 792 rfl,
      off_sub _ (by omega) (by omega), off_add, show 800 + 8 * i - 792 = 8 + 8 * i by omega]
  obtain ⟨hok18, hmem18, hcx18, hK18⟩ := ok_b18
  refine stepR (b18_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b18 nofun hpc hI.b hwf0 hm0
    hok18 hmem18 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hld : ((Sym.load 0 0 8).eval (Env.ofMachine st.data [(off (fb m0) (800 + 8 * i), 8)]
      (fun _ ↦ 0) 0)) = c.toUInt64.toBitVec :=
    load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hI.cols i hi)
  have hc64 : c.toUInt64.toBitVec.toNat = c := toNat_toUInt64 (by omega)
  simp only [PcOk] at hpc1
  obtain ⟨-, hno1⟩ := pc_of (P := ¬ c < lit% columnCountW) hpc1 (by
    rw [SBool.eval, ult_eval, hld, hc64, decide_not]; rfl)
  have hK1 := fun r (hr : r ∈ Reg64.rax :: cs) ↦ kreg hm1 hK18 hr
  have hcx1 : (reg st1.data .rcx).toNat = c := by
    show (st1.data.regs.get64 .rcx).toNat = _; rw [hm1.regs .rcx _ hcx18, hld, hc64]
  -- `b19`: `offsets[c] = block_offsets[i]`
  have pa := hF.part (o := 1584 + 8 * i) (l := 8) hb1 (by omega)
  have pb := hF.part (o := 2368 + 8 * c) (l := 8) hb1 (by omega)
  let env := Env.ofMachine st1.data [(off (fb m0) (1584 + 8 * i), 8),
    (off (fb m0) (2368 + 8 * c), 8)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨pa.1, pa.2⟩, ⟨pb.1, pb.2⟩, trivial⟩
    (List.pairwise_pair.mpr (hF.part_apart (by omega) (by omega) (by omega)))
  have hm : Match env st19 st1.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · beta_reduce
      rw [idx_eval]
      show reg st1.data .rsp + BitVec.ofNat 64 (8 * (reg st1.data .rax).toNat) =
        off (fb m0) (1584 + 8 * i) + BitVec.ofInt 64 (-1576)
      rw [show reg st1.data .rsp = _ from hb1.fr.sp, hK1 .rax (by simp), hI.rax,
        add_negative_offset _ (-1576) 1576 rfl, off_sub _ (by omega) (by omega), off_add,
        show 1584 + 8 * i - 1576 = 8 + 8 * i by omega]
    · beta_reduce
      rw [idx_eval]
      show reg st1.data .rsp + BitVec.ofNat 64 (8 * (reg st1.data .rcx).toNat) =
        off (fb m0) (2368 + 8 * c) + BitVec.ofInt 64 (-2360)
      rw [show reg st1.data .rsp = _ from hb1.fr.sp, hcx1, add_negative_offset _ (-2360) 2360 rfl,
        off_sub _ (by omega) (by omega), off_add, show 2368 + 8 * c - 2360 = 8 + 8 * c by omega]
  refine exec_at (b19_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b19 hwf nofun
    ((hno1 (by omega)).trans rfl) hm fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hok17, hw17, hv17, hax17, hK17⟩ := ok_b19
  have hok' := hok17
  simp only [AOk, Bool.and_eq_true] at hok'
  have hwr : ∀ q, Written env (after b19 st19) q →
      ∃ x, x < 8 ∧ q = off (off (fb m0) (2368 + 8 * c)) x := fun q h ↦ by
    obtain ⟨w, hw, b, sz, hb', hin⟩ := written_in hwf hm2 hok'.2 h
    rw [hw17 w hw] at hb'
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [inRange_iff' pb.2] at hin
    refine ⟨q.toNat - (off (fb m0) (2368 + 8 * c)).toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := q.isLt; omega)]
    omega
  have hb2 : B m0 8 st2.data := hb1.of_written hF.stack (by decide) hwf hm2 hok17 (L := 4464)
    (by decide) slots_ge slots_le fun q h ↦ by
      obtain ⟨x, hx, rfl⟩ := hwr q h
      rw [off_off]
      exact Or.inr (hF.part_low (o := 2368 + 8 * c + x) (l := 1) (by omega)
        (by have := inRange_off_self (b := off (fb m0) (2368 + 8 * c + x)) (N := 1) (j := 0)
              (by omega) (by omega)
            rwa [off_zero] at this))
  have keep : ∀ {o : Nat} {v : UInt64}, (o + 8 ≤ 2368 + 8 * c ∨ 2368 + 8 * c + 8 ≤ o) → o < 4464 →
      WordAt st1.data.dmem (off (fb m0) o) v → WordAt st2.data.dmem (off (fb m0) o) v := by
    intro o v ho ho' h
    refine bytesAt_congr h fun t ht ↦ ?_
    have ht8 : t < 8 := by simpa [NativeRustcVm.length_wordBytes] using ht
    rw [off_add]
    refine hm2.get?_mem0 hwf fun hw ↦ ?_
    obtain ⟨x, hx, he⟩ := hwr _ hw
    rw [off_off] at he
    have := off_inj (b := fb m0) (N := 4520) hF.fnw (by omega) (by omega) he
    omega
  have hnew : WordAt st2.data.dmem (off (fb m0) (2368 + 8 * c)) (sumF (κ m0) (keyF (κ m0) c)).toUInt64 := by
    have := wordAt_write hm2 (r := 1) (o := 0) rfl (by decide) (fun t ht ↦ by simpa using hv17 t ht)
    rw [off_zero] at this
    rwa [show (Sym.load 0 0 8).eval env = (sumF (κ m0) (keyF (κ m0) c)).toUInt64.toBitVec from
      load_ofMachine (o := 0) rfl (by rw [off_zero, hd1]; exact hI.offs i hi),
      UInt64.ofBitVec_toBitVec] at this
  have hK2 := fun r (hr : r ∈ cs) ↦ kreg hm2 hK17 hr
  have hax2 : (reg st2.data .rax).toNat = i + 1 := by
    show (st2.data.regs.get64 .rax).toNat = _
    rw [hm2.regs .rax _ hax17]
    show (BinOp.apply .add .W64 (reg st1.data .rax) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hK1 .rax (by simp), hI.rax,
      BitVec.toNat_ofNat]
    omega
  have hnd := blockList_nodup
  have hK12 := fun r (hr : r ∈ cs) ↦ (hK2 r hr).trans (hK1 r (List.mem_cons_of_mem _ hr))
  have hI2 : I2 m0 (i + 1) st2.data :=
    ⟨hb2, by omega, hax2, by rw [hK12 .r14 (by simp [cs])]; exact hI.r14,
      (hK12 .rbx (by simp [cs])).trans hI.rbx, (hK12 .rbp (by simp [cs])).trans hI.rbp,
      (hK12 .r12 (by simp [cs])).trans hI.r12, by rw [hK12 .r13 (by simp [cs])]; exact hI.r13,
      (hK12 .r15 (by simp [cs])).trans hI.r15,
      fun q hq ↦ keep (by omega) (by omega) (hd1 ▸ hI.sizes q hq),
      fun q hq ↦ keep (by omega) (by omega) (hd1 ▸ hI.cols q hq),
      fun q hq ↦ keep (by omega) (by omega) (hd1 ▸ hI.offs q hq),
      fun q hq hqi ↦ by
        rcases Nat.lt_or_ge q i with h' | h'
        · have hne : blockList[q]'(by rw [blockList_length]; exact hq) ≠ c := fun he ↦ by
            have := (List.Nodup.getElem_inj_iff hnd).mp he
            omega
          have hqlt : blockList[q]'(by rw [blockList_length]; exact hq) < lit% columnCountW :=
            lt_of_mem_blockList (List.getElem_mem _)
          exact keep (by omega) (by omega) (hd1 ▸ hI.done q hq h')
        · obtain rfl : q = i := by omega
          exact hnew⟩
  simp only [PcOk] at hpc2
  obtain ⟨hy, hno⟩ := pc_of (P := ¬ lit% stackedCount = i + 1) hpc2 (by
    rw [SBool.eval, eq_eval, decide_not]
    have e1 : ((Sym.reg .r14).eval env).toNat = lit% stackedCount := by
      show (reg st1.data .r14).toNat = _; rw [hK1 .r14 (by simp [cs])]; exact hI.r14
    have e2 : ((Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval env).toNat = i + 1 := by
      show (BinOp.apply .add .W64 (reg st1.data .rax) (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hK1 .rax (by simp), hI.rax,
        BitVec.toNat_ofNat]
      omega
    rw [e1, e2])
  by_cases hl : i + 1 = lit% stackedCount
  · exact .done _ (.inr ⟨hl, hno (by omega), hl ▸ hI2⟩)
  · exact .done _ (.inl ⟨by omega, (hy (by omega)).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_13_at), hI2⟩)

/-- **The second loop**, to `b20`. -/
theorem loop2 (hp : Placed code k) (hF : Facts m0) {i : Nat} (hi : i < lit% stackedCount) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b18Offset)) (hI : I2 m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b20Offset) ∧
      I2 m0 lit% stackedCount s.data) st :=
  Sym.loop (fun n s ↦ ∃ i, i < lit% stackedCount ∧ lit% stackedCount - i = n ∧ s.pc =
    Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b18Offset) ∧ I2 m0 i s.data)
    (fun n s ⟨i, hi, hn, hpc, hI⟩ ↦ Eventually.mono (turn2 hp hF hi hpc hI) fun s' h ↦ by
      rcases h with ⟨hlt, hpc', hI'⟩ | ⟨-, hpc', hI'⟩
      · exact Or.inr ⟨lit% stackedCount - (i + 1), by omega, i + 1, hlt, rfl, hpc', hI'⟩
      · exact Or.inl ⟨hpc', hI'⟩)
    ⟨i, hi, rfl, hpc, hI⟩

/-- **`b20`**: the third loop's head. -/
theorem to3 (hp : Placed code k) (hF : Facts m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b20Offset))
      (hI : I2 m0 lit% stackedCount st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b24Offset) ∧ I3 m0 0 0 s.data) st := by
  obtain ⟨hok, hmem, hax, h15, hK⟩ := ok_b20
  refine step0 hF (b20_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b20 nofun hpc hI.b hok
    hmem fun st1 hm1 hpc1 hb1 hd1 ↦ .done _
      ⟨hpc1.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_18_at), ?_⟩
  have hK1 := fun r (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14]) ↦ kreg hm1 hK hr
  refine
    { b := hb1
      rbx := (hK1 .rbx (by simp)).trans hI.rbx
      rbp := (hK1 .rbp (by simp)).trans hI.rbp
      r12 := (hK1 .r12 (by simp)).trans hI.r12
      r13 := by rw [hK1 .r13 (by simp)]; exact hI.r13
      r14 := by rw [hK1 .r14 (by simp)]; exact hI.r14
      sizes := by rw [hd1]; exact hI.sizes
      offs := fun c hc ↦ ?_
      pl := fun c hc ↦ absurd hc (by omega)
      even := rfl
      rax := by show (st1.data.regs.get64 .rax).toNat = _; rw [hm1.regs .rax _ hax]; rfl
      r15 := ?_ }
  · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [hd1]
    exact hI.done q (by rw [blockList_length] at hq; exact hq) (by rw [blockList_length] at hq; exact hq)
  · show st1.data.regs.get64 .r15 = _
    rw [hm1.regs .r15 _ h15]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st.data .r15) = _
    rw [hI.r15]
    simp only [BinOp.apply, low_W64, ext_W64, off, Nat.mul_zero, Nat.zero_add]
    exact BitVec.add_comm _ _

end

end NativeRustcVmX64.Layout.PlacementsOf
