module

public import X86.Pilot.TensorGrow
public import X86.Pilot.Memcpy

/-!
# `whir_induce::tensor`: the copy

`memcpy(ptr + 8 len, ptr, 8 len)` (`t.extend_from_within(..)`), the length doubled, on to the multiply loop.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.TensorWalks
open X86.Code.F.Whir_induce_tensor

@[expose] public section

section
variable [AllocModel] [Host]

/-- Back from `memcpy`: the vector `t ++ t` in the block, the length word not yet doubled. -/
structure AfterCpy (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  core : Core m i p c (2 ^ i) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = p
  r13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ i)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ i)
  r15 : reg st.data .r15 = xAt m i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  le : 2 * 2 ^ i ≤ c
  le4 : c ≤ 4 * 2 ^ i
  vals : vals st.data.dmem p (2 * 2 ^ i) = tAt m i ++ tAt m i

omit [AllocModel] [Host] in
theorem mul8 {a : Nat} (ha : 8 * a < 2 ^ 64) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 8) =
    BitVec.ofNat 64 (8 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := a) (by omega)]
  omega

/-- **The copy**: `memcpy` of the vector's `8 len` bytes to just past it. -/
theorem cpyCall {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    {st : MachineState} (hA : AtCpy k m i p c st) : Eventually (step1 Host.exe) (AfterCpy k m i p c) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  have hb := hc.blk
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hRm, hRn⟩ := frameAt hpre hk
  have hRn' := hRn
  unfold NoWrap at hRn'
  have hlt0 := hc.lt
  have hn59 := hpre.n59
  have hp58 : 2 ^ i ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hle := hA.le
  have hp1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have bNw := hb.nw
  unfold NoWrap at bNw
  let E := Env.ofMachine st.data [(B m, 104)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S34 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w34_ok with hsp1 hdi1 hsi1 hdx1 hcs1 hww1 hr1
  refine walk_then hp w34 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (b := B m) (sz := 104) (lo := 0) (hi := 8) rfl
      (hRn.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hRG : Apart (B m) 104 base size := (Stk.mono hpre.stk (fr := 96) (by omega)).frameG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hRG
  unfold NoWrap at b0
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_keep hf1 fun j hj h => by
    rw [inRange_iff (hRn.mono (by decide)), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hcf1 : CallFrame m (B m) (ws m) st1.data := X86.Cfg.CallFrame.walk1 hc.cf hm1 hwf hww1 (r := 0) (sz := 104)
    rfl rfl rfl
  have hcs := hm1.calleeSaved hcs1
  have hc1 : Core m i p c (2 ^ i) st1.data := hc.slot hpre hf1 hcf1 (hcs .r14 rfl) hl1 hk1
  have hsp1' : rspOf st1.data = B m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hL : 8 * 2 ^ i < 2 ^ 64 := by omega
  have hdst : reg st1.data .rdi = p + BitVec.ofNat 64 (8 * 2 ^ i) := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show BinOp.apply .add .W64 (reg st.data .r12) (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)) = _
    rw [hA.r12, hA.r13, mul8 hL]
    rfl
  have hsrc : reg st1.data .rsi = p := (hm1.regs .rsi _ hsi1).trans hA.r12
  have hlen : reg st1.data .rdx = BitVec.ofNat 64 (8 * 2 ^ i) := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx1]
    show BinOp.apply .mul .W64 (reg st.data .rbp) (BitVec.ofNat 64 8) = _
    rw [hA.rbp, mul8 hL]
  have hlenN : Memcpy.len st1.data = 8 * 2 ^ i := by
    unfold Memcpy.len; rw [hlen, BitVec.toNat_ofNat]; omega
  have hpe : (p + BitVec.ofNat 64 (8 * 2 ^ i)).toNat = p.toNat + 8 * 2 ^ i := toNat_add_ofNat _ _ (by omega)
  have hzone : Memcpy.zone st1.data = W 296 m + BitVec.ofNat 64 (stack + 160) := by
    unfold Memcpy.zone
    rw [hsp1']
    unfold B R W
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega),
      toNat_below (by rw [toNat_below (by omega)]; omega),
      toNat_below (by omega), toNat_below (by omega)]
    omega
  have hzN : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 136 := by
    rw [hzone, toNat_add_ofNat _ _ (by rw [hW]; omega), hW]; omega
  have hb1 := hc1.blk
  have hzM : Mapped m.dmem (Memcpy.zone st1.data) 48 := by
    rw [hzone]; exact hpre.stk.wMap.shift (by omega)
  have aZ : Apart p (c * 8) (Memcpy.zone st1.data) 48 := born_apart hb.born hb.nw hzM (by omega) (by decide)
  unfold Apart at aZ
  have hdM : Mapped st1.data.dmem (p + BitVec.ofNat 64 (8 * 2 ^ i)) (8 * 2 ^ i) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb1.map _ (by omega)
  have hsM : Mapped st1.data.dmem p (8 * 2 ^ i) := hb1.map.mono (by omega)
  have hPre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlenN]; unfold Memcpy.dst; rw [hdst]; exact hdM
    · rw [hlenN]; unfold Memcpy.dst; rw [hdst]; unfold NoWrap; omega
    · rw [hlenN]; unfold Memcpy.src; rw [hsrc]; exact hsM
    · rw [hlenN]; unfold Memcpy.src; rw [hsrc]; unfold NoWrap; omega
    · rw [hlenN]; unfold Memcpy.src Memcpy.dst; rw [hsrc, hdst]; unfold Apart; omega
    · exact hzM.of_kept (hk.trans hk1)
    · unfold NoWrap; rw [hzN]; omega
    · rw [hlenN]; unfold Memcpy.dst; rw [hdst]; unfold Apart; omega
    · rw [hlenN]; unfold Memcpy.src; rw [hsrc]; unfold Apart; omega
    · rw [hsp1']; unfold B R; rw [toNat_below (by omega)]; have := hpre.al; omega
    · exact hcf1.df.trans hpre.stk.df
  have aPB : Apart p (c * 8) (B m) 104 :=
    born_apart hb.born hb.nw (Stk.mono hpre.stk (fr := 96) (by omega)).frame.1 (by omega) (by decide)
  unfold Apart at aPB
  have hBe : ∀ j, j < 104 → (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  have hXB : ∀ j, 8 ≤ j → j < 104 → ¬(InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) (B m + BitVec.ofNat 64 j) ∨
      InRange (Memcpy.zone st1.data) 40 (B m + BitVec.ofNat 64 j)) := fun j h1 h2 hx => by
    unfold Memcpy.dst at hx
    rw [hdst, hlenN] at hx
    rcases hx with hx | hx
    · rw [inRange_iff (by omega), hpe, hBe j h2] at hx; omega
    · rw [inRange_iff (by omega), hzN, hBe j h2] at hx; omega
  have hzG : Apart (Memcpy.zone st1.data) 40 base size := by
    have g := hpre.stk.wG
    unfold Apart at g ⊢
    rw [hzN]; omega
  unfold Apart at hzG
  refine CallFrame.step (env := E) hcf1 hpc1 hmc hPre (X := fun q => InRange (Memcpy.dst st1.data)
    (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have ho : 48 ≤ q.1 ∧ q.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact hXB _ (by omega) (by omega) hx
  obtain ⟨hby, -, hf2, hsv2⟩ := hq
  have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_keep hf2 fun j hj hx => by
    unfold Memcpy.dst at hx
    rw [hdst, hlenN] at hx
    have bG := hb.g
    unfold Apart at bG
    rcases hx with hx | hx
    · rw [inRange_iff (by omega), hpe, toNat_add_ofNat _ _ (by omega)] at hx; omega
    · rw [inRange_iff (by omega), hzN, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hc2 : Core m i p c (2 ^ i) st2.data := hc1.frame hf2 (fun j h1 h2 => hXB j h1 (by omega)) (fun q hq => by
      rcases hq with hq | hq
      · unfold Memcpy.dst at hq
        rw [hdst, hlenN] at hq
        exact .inl (born_get hb.born (hq.widen (by omega) hb.nw (by omega)))
      · exact .inr (.inr (inW_of hpre (a := Memcpy.zone st1.data) (n := 40) (by rw [hzN]; omega)
          (by rw [hzN]; omega) hq)))
    hcf2 (hcs2 .r14 rfl) hl2 hsv2.2.1
  have hlow : ∀ j (hj : j < 2 ^ i), word st2.data.dmem (p + BitVec.ofNat 64 (8 * j)) = (tAt m i)[j]'(by
      rw [← hA.vals, length_vals]; exact hj) := fun j hj => by
    rw [← word_of_vals hA.vals hj]
    refine (hf2.word fun t ht hx => ?_).trans (hf1.word fun t ht hx => ?_)
    · unfold Memcpy.dst at hx
      rw [hdst, hlenN, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx
      · rw [inRange_iff (by omega), hpe, toNat_add_ofNat _ _ (by omega)] at hx; omega
      · rw [inRange_iff (by omega), hzN, toNat_add_ofNat _ _ (by omega)] at hx; omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hdM2 : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := by
    rw [hlenN]; unfold Memcpy.dst; rw [hdst]; exact hdM.of_kept hsv2.2.1
  refine ⟨hpc2, hc2, (hcs2 .rbx rfl).trans ((hcs .rbx rfl).trans hA.rbx),
    (hcs2 .r12 rfl).trans ((hcs .r12 rfl).trans hA.r12), (hcs2 .r13 rfl).trans ((hcs .r13 rfl).trans hA.r13),
    (hcs2 .rbp rfl).trans ((hcs .rbp rfl).trans hA.rbp), (hcs2 .r15 rfl).trans ((hcs .r15 rfl).trans hA.r15),
    hsp2.trans (by rw [hsp1'] <;> rfl), hle, hA.le4, ?_⟩
  have htl : (tAt m i).length = 2 ^ i := by rw [← hA.vals, length_vals]
  refine vals_eq (by rw [List.length_append, htl]; omega) fun j hj => ?_
  rw [List.getElem_append]
  split
  · exact hlow j (by omega)
  · have h := word_of_bytesOf hby (by unfold Memcpy.src; rw [hsrc, hlenN]; exact hsM) hdM2
      (o := 8 * (j - 2 ^ i)) (by rw [hlenN]; omega)
    unfold Memcpy.dst Memcpy.src at h
    rw [hdst, hsrc, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 2 ^ i + 8 * (j - 2 ^ i) = 8 * j by omega] at h
    rw [h]
    have h1 := word_of_vals hA.vals (j := j - 2 ^ i) (by omega)
    rw [← (hf1.word (a := p + BitVec.ofNat 64 (8 * (j - 2 ^ i))) fun t ht hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega)] at h1
    rw [h1]
    simp only [htl]

omit [AllocModel] [Host] in
theorem dbl_test [Labels] {E : Env} {b : Bool} {L : Nat} (hL : 2 * L < 2 ^ 64) (h0 : 0 < L)
    (h13 : E.regs .r13 = BitVec.ofNat 64 L) (hbp : E.regs .rbp = BitVec.ofNat 64 L)
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.reg .rbp)) (.lit 0)).eval E = b) : b = false := by
  simp only [SBool.eval, Sym.eval, h13, hbp, GrowAmortized.eq_eq, BinOp.apply, low_W64, ext_W64] at h
  rw [← h]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

/-- **Back from `memcpy`**: the length doubled, `x` in XMM0, the multiply loop's bounds. -/
theorem cpyBack {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    {st : MachineState} (hA : AfterCpy k m i p c st) : Eventually (step1 Host.exe) (In k m i p c 0) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hRm, hRn⟩ := frameAt hpre hk
  have hRn' := hRn
  unfold NoWrap at hRn'
  have hlt0 := hc.lt
  have hn59 := hpre.n59
  have hp58 : 2 ^ i ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have oW := hpre.oW
  have oN := hpre.oNw
  unfold NoWrap at oN
  unfold Apart at oW
  have aBo : Apart (B m) 104 (outOf m) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(B m, 104), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aBo)
  have hm : Match E S39 st.data := by
    have h0 : Match E (init [104, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 32 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hRm (by decide), hc.w32, Env.base_eq (b := outOf m) (n := 24) rfl,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split w39_ok with hsp3 hax3 hcx3 hbp3 hkp3 h24 hz3 hww3 hr3
  have hd : ∀ b, (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.reg .rbp)) (.lit 0)).eval E = b → b = false :=
    fun b h => dbl_test (by omega) (by omega) hA.r13 hA.rbp h
  refine walk_then hp w39 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc1, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun st3 ⟨hm3, hc1, hpc3⟩ => .done _ ?_, trivial⟩
  · exact absurd (hd _ hc1.2.1) (by decide)
  · exact absurd (hd _ hc1.2.1) (by decide)
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 24) 8) := by
    have h := hm3.sameOutside_range hwf hww3 (r := 0) (b := B m) (sz := 104) (lo := 24) (hi := 32) rfl
      (hRn.mono (by decide)) (by decide)
    exact h
  have hBe : ∀ j, j < 104 → (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {q : BitVec 64}, InRange (B m + BitVec.ofNat 64 24) 8 q → (B m).toNat + 24 ≤ q.toNat ∧
      q.toNat < (B m).toNat + 32 := fun h => by
    rw [inRange_iff (by rw [hBe 24 (by decide)]; omega), hBe 24 (by decide)] at h
    omega
  have hwd : ∀ o, o + 8 ≤ 104 → (o + 8 ≤ 24 ∨ 32 ≤ o) → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf3.word (a := B m + BitVec.ofNat 64 o) fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have := hin hx
      rw [hBe _ (by omega)] at this
      omega
  have hRG : Apart (B m) 104 base size := (Stk.mono hpre.stk (fr := 96) (by omega)).frameG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hRG
  unfold NoWrap at b0
  have hl3 : ∀ q, live st3.data.dmem q = live st.data.dmem q := live_keep hf3 fun j hj hx => by
    have := hin hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hcf3 : CallFrame m (B m) (ws m) st3.data := X86.Cfg.CallFrame.walk1 hc.cf hm3 hwf hww3 (r := 0) (sz := 104)
    rfl rfl rfl
  have hreg : ∀ q, q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] → reg st3.data q = reg st.data q := fun q hq =>
    hm3.regs q _ (keeps_reg hkp3 hq)
  have hL : 2 * 2 ^ i < 2 ^ 64 := by omega
  have hsum : BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ i)) (BitVec.ofNat 64 (2 ^ i)) =
      BitVec.ofNat 64 (2 * 2 ^ i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hdbl : (Sym.bin .add .W64 (.reg .r13) (.reg .rbp)).eval E = BitVec.ofNat 64 (2 * 2 ^ i) := by
    show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .rbp) = _
    rw [hA.r13, hA.rbp, hsum]
  refine ⟨hpc3, ⟨hc.lt, (hreg .r14 (by simp)).trans hc.r14, hcf3, (hwd 8 (by decide) (by omega)).trans hc.w8,
    (hwd 16 (by decide) (by omega)).trans hc.w16, ?_, (hwd 32 (by decide) (by omega)).trans hc.w32,
    (hwd 40 (by decide) (by omega)).trans hc.w40, hc.blk.keep hl3 hk3,
    (hc.fr.trans hf3).mono fun q hq => hq.elim id fun h => .inr (.inr (inW_of hpre
      (a := B m + BitVec.ofNat 64 24) (n := 8) (by rw [hBe 24 (by decide)]; omega)
      (by rw [hBe 24 (by decide)]; omega) h))⟩, ?_, ?_, (hreg .rbx (by simp)).trans hA.rbx,
    (hreg .r12 (by simp)).trans hA.r12, (hreg .r13 (by simp)).trans hA.r13, (hm3.regs .rbp _ hbp3).trans hdbl, ?_,
    ?_, (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 8), hp1, hA.le, hA.le4, ?_⟩
  · rw [hm3.word hwf (r := 0) (sz := 104) (by rw [hr3]; rfl) rfl (o := 24) (by decide), h24]
    exact hdbl
  · rw [show reg st3.data .rax = _ from hm3.regs .rax _ hax3]
    show BinOp.apply .and .W64 (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.reg .r13) (.reg .rbp)).eval E)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608) = _
    rw [hdbl]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [and_mask _ (k := 3) (by decide) (by decide)]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [show reg st3.data .rcx = _ from hm3.regs .rcx _ hcx3]
    show BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.reg .r13) (.reg .rbp)).eval E) (BitVec.ofNat 64 8) = _
    rw [hdbl, mul8 (by omega)]
    congr 1
    omega
  · exact (hreg .r15 (by simp)).trans hA.r15
  · rw [hm3.vregs .mm0 _ hz3]
    show (((Sym.lit 0).eval E ++ (Sym.lit 0).eval E) ++ ((Sym.lit 0).eval E ++ (Sym.reg .r15).eval E)).zeroExtend 512
      = _
    rw [show (Sym.reg .r15).eval E = xAt m i from hA.r15]
    rfl
  · rw [half_zero, ← hA.vals]
    exact vals_keep hc.blk hf3 (fun q hq => frame_in hpre (o := 32)  (by decide)
      ((hq.widen (by decide) (hRn.mono (by decide)) (by decide)))) (by have := hA.le; omega)

end

end

end X86.Pilot.Tensor
