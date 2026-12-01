module

public import X86.Pilot.TfBAlloc

/-!
# `transform_block`: a slice

The slices' loop head 89 in the environment `E89` (region 1 the slice `j` of the `Vec`, at R10 - 8, apart from the
frame as the `Vec` is fresh: `apart_of_fresh`), walk `w89`: the slice written, then the next turn (`turn89`) or the
call to `layers` (`TfBLayCall`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa X86.Cfg

@[expose] public section

/-- The slices' loop's environment: region 1 the slice `j`. -/
def E89 [XHostV] (k : Nat) (m : MachineData) (v : BitVec 64) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(Bm m, 216), (v + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) (Host.addrOf (k + 104)).toBitVec

/-- The loop's test: another slice fits. -/
def c89 : SBool := .or (.cmp .ult .W64 (.reg .r12) (.bin .sub .W64 (.reg .r13) (.reg .r12)))
  (.cmp .eq .W64 (.reg .r12) (.bin .sub .W64 (.reg .r13) (.reg .r12)))

/-- A mapped range is apart from a block whose bytes were not data memory. -/
theorem apart_of_fresh {d : DataMem} {a v : BitVec 64} {k n : Nat}
    (hF : ∀ i < n, d.get? (v + BitVec.ofNat 64 i) = none) (hvn : NoWrap v n) (hM : Mapped d a k)
    (hk : 0 < k) (hn : 0 < n) : Apart a k v n := by
  unfold NoWrap at hvn
  have := v.isLt
  have := a.isLt
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  by_cases hva : v.toNat ≤ a.toNat
  · have e : v + BitVec.ofNat 64 (a.toNat - v.toNat) = a := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have h1 := hF _ (by omega : a.toNat - v.toNat < n)
    have h2 := hM 0 hk
    rw [e] at h1
    rw [BitVec.add_zero, h1] at h2
    exact absurd h2 (by decide)
  · have e : a + BitVec.ofNat 64 (v.toNat - a.toNat) = v := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have h1 := hF 0 hn
    have h2 := hM _ (by omega : v.toNat - a.toNat < k)
    rw [BitVec.add_zero] at h1
    rw [e, h1] at h2
    exact absurd h2 (by decide)

theorem apart_shift {a v : BitVec 64} {k n o n' : Nat} (h : Apart a k v n) (hv : NoWrap v n) (ho : o + n' ≤ n)
    (hn : 0 < n') :
    Apart a k (v + BitVec.ofNat 64 o) n' := by
  unfold Apart at h ⊢
  unfold NoWrap at hv
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A word of slot `o` misses the 16 bytes at `a` when apart. -/
theorem slot_miss {v : BitVec 64} {N o a i : Nat} (hnw : NoWrap v N) (h1 : o + 8 ≤ N) (h2 : a + 16 ≤ N)
    (hd : o + 8 ≤ a ∨ a + 16 ≤ o) (hi : i < 8) : ¬InRange (v + BitVec.ofNat 64 a) 16 (v + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toN (by omega), toN ha]; exact h), toN ha, toN (by omega),
    toN (by omega)]

theorem fwB_av89 (m : MachineData) : wordsAvoid (fwB m) 0 216 [(1, 0, 16)] = true := rfl
theorem ws_av89 (m : MachineData) : wordsAvoid (ws m) 0 216 [(1, 0, 16)] = true := rfl

section
variable [AllocModel] [XHostV]

theorem Pre.slot {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < cnt m) :
    subOf m * j + subOf m ≤ lenOf m := by
  rw [hpre.sub.2.1, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hj

/-- The `Vec`'s slice `j`: mapped, not wrapping, apart from the frame. -/
theorem At89.slice {k : Nat} {m : MachineData} {v : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hA : At89 k m v j st) : Mapped st.data.dmem (v + BitVec.ofNat 64 (16 * j)) 16 ∧
      NoWrap (v + BitVec.ofNat 64 (16 * j)) 16 ∧ Apart (v + BitVec.ofNat 64 (16 * j)) 16 (Bm m) 216 ∧
      Apart (Bm m) 216 v (16 * cnt m) := by
  obtain ⟨rM, rN, -, -, -⟩ := hpre.bm
  have hF := hA.mem.vec.fresh
  have hj := hA.lt
  have hA0 : Apart (Bm m) 216 v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 rM (by decide) (by omega)
  exact ⟨hF.2.2.1.shift (by omega), hF.1.shift (by omega) (by decide),
    (apart_shift hA0 hF.1 (by omega) (by decide)).symm, hA0⟩

theorem env89 {k : Nat} {m : MachineData} {v : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hA : At89 k m v j st) : (E89 k m v j st.data).WF ∧ Match (E89 k m v j st.data) S89 st.data := by
  obtain ⟨rM, rN, -, -, -⟩ := hpre.bm
  obtain ⟨m1, n1, a1, -⟩ := hA.slice hpre
  have hk := hA.mem.cf.kept
  refine ⟨Env.wf_of ⟨⟨rM.of_kept hk, rN⟩, ⟨m1, n1⟩, trivial⟩ (List.Pairwise.cons (fun a ha => by
    rw [List.mem_singleton] at ha; subst ha; exact a1.symm) (List.pairwise_singleton _ _)), ?_⟩
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial
    ⟨?_, trivial⟩
  show st.data.regs.get64 .r10 = (E89 k m v j st.data).base 1 + BitVec.ofInt 64 ((8 : Nat) : Int)
  rw [Env.base_eq (b := v + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, BitVec.ofInt_natCast, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  exact hA.r10

/-- **The next slice**: walk `w89`'s leaf 0. -/
theorem turn89 {k : Nat} {m : MachineData} {v : BitVec 64} {j : Nat} {st st1 : MachineState} (hpre : Pre m)
    (hA : At89 k m v j st) (hm1 : Match (E89 k m v j st.data) w89.S0 st1.data)
    (hc : c89.eval (E89 k m v j st.data) = true) (hpc1 : st1.pc = Host.addrOf (k + 89)) : At89 k m v (j + 1) st1 := by
  obtain ⟨hwf, -⟩ := env89 hpre hA
  obtain ⟨-, n1, a1, -⟩ := hA.slice hpre
  have hF := hA.mem.vec.fresh
  have hj := hA.lt
  have hsub := hpre.sub
  have hsl := hpre.slot hj
  have hlen := hpre.lenLt
  have hc8 := cnt8 m
  ok_split w89_0 with e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hkp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdi, .r8, .r9, .r12, .r15],
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (keeps_reg e1 hq)
  have hap : ∀ q ∈ [((1 : Nat), (0 : Nat), (16 : Nat))], q.1 ≠ 0 → ∀ b sz',
      [(Bm m, 216), (v + BitVec.ofNat 64 (16 * j), 16)][q.1]? = some (b, sz') → Apart b q.2.2 (Bm m) 216 :=
    fun q hq _ b sz' hb => by
      rw [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact a1
  have hS1 : SameOutside st.data.dmem st1.data.dmem (InRange (v + BitVec.ofNat 64 (16 * j)) 16) := by
    have := hm1.sameOutside_range hwf e8 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl n1 (by decide)
    rwa [BitVec.add_zero] at this
  have hin : ∀ q, InRange (v + BitVec.ofNat 64 (16 * j)) 16 q → InRange v (16 * cnt m) q := fun q h =>
    h.widen0 (by omega) hF.1
  have hc' : (CmpOp.apply .ult .W64 (st.data.regs.get64 .r12) (BinOp.apply .sub .W64 (st.data.regs.get64 .r13)
      (st.data.regs.get64 .r12)) || CmpOp.apply .eq .W64 (st.data.regs.get64 .r12)
      (BinOp.apply .sub .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r12))) = true := hc
  have hx : BitVec.ofNat 64 (lenOf m - subOf m * j) - BitVec.ofNat 64 (subOf m) =
      BitVec.ofNat 64 (lenOf m - subOf m * (j + 1)) := by
    rw [sub_ofNat (by omega) (by omega), Nat.mul_succ]
    congr 1
    omega
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (subOf m) := hA.r12
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (lenOf m - subOf m * j) := hA.r13
  rw [hr12, hr13, subE, hx] at hc'
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
  have hlt : j + 1 < cnt m := by
    have h2 : subOf m ≤ lenOf m - subOf m * (j + 1) := by
      rcases hc' with h | h
      · rw [toN (by omega), toN (by omega)] at h; omega
      · have := congrArg BitVec.toNat h
        rw [toN (by omega), toN (by omega)] at this; omega
    have h3 : subOf m * (j + 2) ≤ subOf m * cnt m := by rw [← hsub.2.1, Nat.mul_succ]; omega
    have := Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  refine ⟨hpc1, hA.big, hA.r1, hlt, (hm1.regs _ _ e3).trans (eval_ptr rfl 40), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, WordsAt.walk hA.fw hm1 hwf e8 (r := 0) (sz := 216) rfl (fwB_av89 m) hap,
    ⟨CallFrame.walk hA.mem.cf hm1 hwf e8 (r := 0) (sz := 216) rfl (ws_av89 m) hap,
      (hA.mem.f.trans hS1).mono fun q h => h.elim id fun h => .inr (hin q h), ?_⟩,
    (hA.fs.trans hS1).mono fun q h => h.elim id fun h => .inr (hin q h)⟩
  all_goals try simp only [reg]
  · rw [hkp _ (by simp)]; exact hA.rax
  · rw [hkp _ (by simp)]; exact hA.rbx
  · rw [hkp _ (by simp)]; exact hA.rcx
  · rw [hm1.regs _ _ e2]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [addE, show st.data.regs.get64 .rdx = _ from hA.rdx, BitVec.ofNat_add]
  · rw [hkp _ (by simp)]; exact hA.rdi
  · rw [hkp _ (by simp)]; exact hA.r8
  · rw [hkp _ (by simp)]; exact hA.r9
  · rw [hm1.regs _ _ e4]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r10) = _
    rw [addE, show st.data.regs.get64 .r10 = _ from hA.r10, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [hkp _ (by simp)]; exact hA.r12
  · rw [hm1.regs _ _ e5]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r12) = _
    rw [subE, hr13, hr12, hx]
  · rw [hm1.regs _ _ e6]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r14) = _
    rw [addE, show st.data.regs.get64 .r9 = _ from hA.r9, show st.data.regs.get64 .r14 = _ from hA.r14]
    unfold blkAt
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    congr 2
    rw [Nat.mul_add]
  · rw [hkp _ (by simp)]; exact hA.r15
  -- the `Vec`
  have hl1 : live st1.data.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hS1 _
    (not_inRange_of_apart (apart_shift hF.2.2.2.symm hF.1 (by omega) (by decide)) base_nw n1 hi)
  have hw := words_walk hm1 hwf (r := 1) (sz := 16) (by rw [e9]; rfl) rfl e7
  simp only [List.map] at hw
  obtain ⟨h0, hw⟩ := wuncons hw
  obtain ⟨h8, -⟩ := wuncons hw
  refine ⟨hA.mem.vec.nz, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm1.kept hwf), hF.2.2.2⟩, by rw [hl1]; exact hA.mem.vec.lvv,
    fun q hq => by rw [hl1]; exact hA.mem.vec.lv q hq, fun c hc => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
  · have hn := hF.1
    rw [hS1.word fun i hi => slot_miss hn (by omega) (by omega) (by omega) hi,
      hS1.word fun i hi => slot_miss hn (by omega) (by omega) (by omega) hi]
    exact hA.mem.vec.sl c hc
  · rw [BitVec.add_zero] at h0
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h8
    exact ⟨h0.trans hA.r14, h8.trans hr12⟩

end

end

end X86.Pilot.TfB
