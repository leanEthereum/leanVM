module

public import X86.Pilot.TensorHead
public import X86.Cfg.Tac2Kit

/-!
# `whir_induce::tensor`: the growth

`grow_amortized(&t, len, len, 8, 8)` (`GrowAmortized.PreNN`, `PostNN`): the block moves to one of `newCap` words
(`Blk.moved`), at most `4 len`; back from it, the header reloaded, on to the copy.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.TensorWalks
open X86.Code.F.Whir_induce_tensor
open X86.Pilot.GrowAmortized (PreNN PostNN selfOf capOf ptrOf osz newCap lenOf addOf alignOf elemOf minNZ)

@[expose] public section

section
variable [AllocModel]

/-- **A born block moved** by `grow_amortized` is a born block. -/
theorem Blk.moved {m : MachineData} {d d' : DataMem} {p p' : BitVec 64} {c c' al : Nat} (hb : Blk m d p c)
    (hc0 : 0 < c) (hk : Kept m.dmem d) (hM : GrowKit.Moved d d' p (c * 8) p' (c' * 8) al) (hc' : c' * 8 < 2 ^ 63) :
    Blk m d' p' c' := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, -, h9, h10, h11⟩ := hM
  refine ⟨hc', h1, h9, h3, h2, h4, fun t ht => ?_, fun q hq => ?_⟩
  · by_cases hin : InRange p (c * 8) (p' + BitVec.ofNat 64 t)
    · exact born_get hb.born hin
    · have h := h7 t ht hin
      cases hq : m.dmem.get? (p' + BitVec.ofNat 64 t) with
      | none => rfl
      | some x =>
        have := hk _ (by rw [hq]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  · by_cases hqp : q = p
    · subst hqp
      have h0 := hb.born 0 (by omega)
      rw [BitVec.add_zero] at h0
      exact .inr ⟨h10 (by omega) (Ne.symm (Ne.symm hq)), h0⟩
    · rw [h11 q (fun _ => hqp) hq]
      exact hb.regs q hqp

theorem wG_eq {m d : MachineData} (hsp : rspOf d = R 96 m) (hs : stack + 296 ≤ (rspOf m).toNat) :
    GrowAmortized.W d = W 296 m := by
  unfold GrowAmortized.W W
  rw [hsp]
  unfold R
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), toNat_below (by omega)]
  omega

end

section
variable [AllocModel] [Host]

/-- Back from `grow_amortized`: `Ok`, the block `(p, c)` moved, `2^(i+1) <= c <= 4 * 2^i`. -/
structure AfterGrow (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  rax : reg st.data .rax = BitVec.allOnes 64
  core : Core m i p c (2 ^ i) st.data
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ i)
  r15 : reg st.data .r15 = xAt m i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  le : 2 * 2 ^ i ≤ c
  le4 : c ≤ 4 * 2 ^ i
  vals : vals st.data.dmem p (2 ^ i) = tAt m i

omit [AllocModel] [Host] in
theorem minNZ8 : minNZ 8 = 4 := by decide

omit [AllocModel] [Host] in
theorem toNat_pow {i : Nat} (hi : i < 59) : (BitVec.ofNat 64 (2 ^ i)).toNat = 2 ^ i := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi) (by decide))

omit [Host] in
/-- The words of a moved block's first `n` bytes. -/
theorem vals_moved {d d' : DataMem} {p p' : BitVec 64} {n0 n1 al c : Nat}
    (hM : GrowKit.Moved d d' p n0 p' n1 al) (hm : Mapped d p n0) (hn : 8 * c ≤ n0) (hn1 : 8 * c ≤ n1) :
    vals d' p' c = vals d p c := by
  unfold vals
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have hb : bytesOf d' (p' + BitVec.ofNat 64 (8 * j)) 8 = bytesOf d (p + BitVec.ofNat 64 (8 * j)) 8 := by
    unfold bytesOf
    refine List.map_congr_left fun t ht => ?_
    have ht' := List.mem_range.mp ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hM.2.2.2.2.2.1 _ (by omega)]
  have hma : ∀ {e : DataMem} {a : BitVec 64} {n : Nat}, Mapped e a n → 8 * j + 8 ≤ n →
      Mapped e (a + BitVec.ofNat 64 (8 * j)) 8 := fun h hle t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)
  have h := word_of_bytesOf hb (hma hm (by omega)) (hma hM.2.2.1 (by omega)) (o := 0) (by decide)
  simpa only [BitVec.add_zero] using h

/-- **`grow_amortized`'s call**: the block moved to `newCap <= 4 len` words, the header and the frame kept. -/
theorem growCall {k : Nat} (hga : Spec (Labels.label gaL) PreNN PostNN) {m : MachineData} (hpre : Pre m) {i : Nat}
    {p : BitVec 64} {c : Nat} {st : MachineState} (hG : AtGrow k m i p c st) :
    Eventually (step1 Host.exe) (fun st' => ∃ p' c', AfterGrow k m i p' c' st') st := by
  have hc := hG.core
  have hk := hc.cf.kept
  have hb := hc.blk
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  have hs96 : Stk 96 m := Stk.mono hpre.stk (by omega)
  have hRm : Mapped m.dmem (B m) 104 := hs96.frame.1
  have hRn : NoWrap (B m) 104 := hs96.frame.2
  have hRG : Apart (B m) 104 base size := hs96.frameG
  have hRn' := hRn
  unfold NoWrap at hRn'
  unfold Apart at hRG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hi59 : i < 59 := Nat.lt_trans hc.lt hpre.n59
  have hp1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hlt0 := hc.lt
  have hn59 := hpre.n59
  have hp58 : 2 ^ i ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hc0 : 0 < c := by have := hG.le; omega
  have hc64 : c < 2 ^ 64 := by have := hb.c63; omega
  have hsp : rspOf st.data = R 96 m := hG.rsp
  have hWd : GrowAmortized.W st.data = W 296 m := wG_eq hsp hs0
  have hself : selfOf st.data = B m + BitVec.ofNat 64 8 := hG.rdi
  have hcap : capOf st.data = c := by
    unfold capOf
    rw [hself, hc.w8, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc64
  have h816 : B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr : ptrOf st.data = p := by unfold ptrOf; rw [hself, h816]; exact hc.w16
  have helem : elemOf st.data = 8 := by unfold elemOf; rw [hG.r8]; rfl
  have halign : alignOf st.data = 8 := by unfold alignOf; rw [hG.rcx]; rfl
  have hlen : lenOf st.data = 2 ^ i := by unfold lenOf; rw [hG.rsi, toNat_pow hi59]
  have hadd : addOf st.data = 2 ^ i := by unfold addOf; rw [hG.rdx, toNat_pow hi59]
  have hosz : osz st.data = c * 8 := by unfold osz; rw [hcap, helem]; split <;> omega
  have hnc : newCap st.data = max 4 (max (2 * c) (2 ^ i + 2 ^ i)) := by
    unfold newCap; rw [helem, hcap, hlen, hadd, minNZ8]
  have hlt := hG.lt
  have hle := hG.le
  have hnc1 : 2 * 2 ^ i ≤ newCap st.data := by rw [hnc]; omega
  have hnc2 : newCap st.data ≤ 4 * 2 ^ i := by rw [hnc]; omega
  have hb0 : B m + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 8 := rfl
  have bNw := hb.nw
  unfold NoWrap at bNw
  have aWB : ∀ {j : Nat}, j < 104 → ¬InRange p (c * 8) (B m + BitVec.ofNat 64 j) := fun hj => blk_out hb hRm hj
  have hBe : ∀ j, j < 104 → (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  have hPre : PreNN st.data := by
    refine ⟨⟨by rw [halign]; decide, by rw [helem]; decide, by rw [hcap, helem]; exact hb.c63, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, hc.cf.df.trans hpre.stk.df⟩, by rw [hlen, hadd]; omega, ?_⟩
    · rw [hsp]; unfold R; rw [toNat_below (by omega)]; omega
    · rw [hsp]; unfold R; rw [toNat_below (by omega)]; have := hpre.al; omega
    · rw [hWd]; exact (hpre.stk.wMap.mono (by omega)).of_kept hk
    · rw [hWd]; exact hpre.stk.wNw.mono (by omega)
    · rw [hWd]; exact hpre.stk.wG.mono (by omega) (Nat.le_refl _)
    · rw [hself]
      intro t ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hRm.of_kept hk _ (by omega)
    · rw [hself]; unfold NoWrap; rw [hBe 8 (by decide)]; omega
    · rw [hself]; unfold Apart; rw [hBe 8 (by decide)]; omega
    · rw [hself, hWd]; unfold Apart; rw [hBe 8 (by decide), hW]; omega
    · intro _
      rw [hcap, helem, hptr, hWd, hself]
      have aW : Apart p (c * 8) (W 296 m) (stack + 208) :=
        born_apart hb.born hb.nw (hpre.stk.wMap.mono (by omega)) (by omega) (by omega)
      have aS : Apart p (c * 8) (B m + BitVec.ofNat 64 8) 16 :=
        born_apart hb.born hb.nw (fun t ht => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hRm _ (by omega)) (by omega) (by omega)
      exact ⟨hb.p0, hb.lv, hb.map, hb.nw, hb.g, aW, aS⟩
    · rw [halign, helem]
      have : newCap st.data * 8 ≤ 32 * 2 ^ 57 := by omega
      omega
  have hwsB : ∀ q ∈ ws m, 48 ≤ q.1 ∧ q.1 ≤ 96 := fun q hq => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hW200 : ∀ {q : BitVec 64}, InRange (W 296 m) (stack + 200) q → (W 296 m).toNat ≤ q.toNat ∧
      q.toNat < (B m).toNat := fun h => by
    rw [inRange_iff (hpre.stk.wNw.mono (by omega))] at h
    omega
  have hS16 : ∀ {q : BitVec 64}, InRange (B m + BitVec.ofNat 64 8) 16 q → (B m).toNat + 8 ≤ q.toNat ∧
      q.toNat < (B m).toNat + 24 := fun h => by
    rw [inRange_iff (by rw [hBe 8 (by decide)]; omega), hBe 8 (by decide)] at h
    omega
  have hBG : ∀ {j : Nat}, j < 104 → ¬InRange base size (B m + BitVec.ofNat 64 j) := fun hj h => by
    rw [inRange_iff b0, hBe _ hj] at h
    omega
  refine X86.Cfg.CallFrame.free (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 83) hc.cf
    ⟨hG.pc, hG.ret⟩ hga hPre (X := fun q => InRange (B m + BitVec.ofNat 64 8) 16 q ∨ InRange p (c * 8) q ∨
      st.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (W 296 m) (stack + 200) q)
    (Rf := InRange p (c * 8)) (fun d' hq => ?_) (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨⟨h1, -, h3⟩, hax⟩ := hq
    obtain ⟨-, -, hM, hF⟩ := h1 hax
    rw [hptr, hosz, helem, halign, hself] at hM
    rw [hptr, hosz, helem, hself, hWd] at hF
    rw [hptr, hosz] at h3
    refine ⟨hF.mono fun q hq => ?_, h3⟩
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · by_cases hs : (st.data.dmem.get? q).isSome
      · by_cases ho : InRange p (c * 8) q
        · exact .inr (.inl ho)
        · exact absurd hq (hM.not_new hs ho)
      · exact .inr (.inr (.inl (Option.not_isSome_iff_eq_none.mp hs)))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
  · obtain ⟨ho1, ho2⟩ := hwsB q hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have he := hBe (q.1 + j) (by omega)
    rcases hx with hx | hx | hx | hx | hx
    · have := hS16 hx; omega
    · exact aWB (by omega) hx
    · have := hRm.of_kept hk (q.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
    · exact hBG (by omega) hx
    · have := hW200 hx; omega
  · obtain ⟨⟨h1, -, -⟩, hax⟩ := hq
    obtain ⟨-, hword, hM, hF⟩ := h1 hax
    rw [hptr, hosz, helem, halign, hself, h816] at hM
    rw [hptr, hosz, helem, hself, h816, hWd] at hF
    rw [hself] at hword
    have hfit : newCap st.data * 8 < 2 ^ 63 := by
      have : newCap st.data * 8 ≤ 32 * 2 ^ 57 := by omega
      omega
    have hb2 := hb.moved hc0 hk hM hfit
    have hk2 : Kept m.dmem st2.data.dmem := fun q hq' => by
      by_cases hin : InRange p (c * 8) q
      · rw [born_get hb.born hin] at hq'
        exact absurd hq' (by decide)
      · exact hcfo.kept q hin hq'
    have hwd2 : ∀ o, 24 ≤ o → o + 8 ≤ 104 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      hF.word (a := B m + BitVec.ofNat 64 o) fun j hj hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have he := hBe (o + j) (by omega)
        rcases hx with hx | hx | hx | hx | hx
        · have := hS16 hx; omega
        · exact aWB (by omega) hx
        · exact hM.not_new (hRm.of_kept hk _ (by omega)) (aWB (by omega)) hx
        · exact hBG (by omega) hx
        · have := hW200 hx; omega
    refine .done _ ⟨_, _, hpc2, hax, ⟨hc.lt, (hcs .r14 rfl).trans hc.r14, X86.Cfg.CallFrame.rebase hcfo rfl hk2,
      hword, rfl, (hwd2 24 (by decide) (by decide)).trans hc.w24, (hwd2 32 (by decide) (by decide)).trans hc.w32,
      (hwd2 40 (by decide) (by decide)).trans hc.w40, hb2, (hc.fr.trans hF).mono fun q hq => ?_⟩,
      (hcs .rbp rfl).trans hG.rbp, (hcs .r15 rfl).trans hG.r15, hsp2.trans (by rw [hsp]; rfl), hnc1, hnc2,
      (vals_moved hM hb.map (by omega) (by omega)).trans hG.vals⟩
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact hq
    · exact .inr (.inr (inW_of hpre (a := B m + BitVec.ofNat 64 8) (n := 16) (by rw [hBe 8 (by decide)]; omega)
        (by rw [hBe 8 (by decide)]; omega) hq))
    · exact .inl (born_get hb.born hq)
    · exact .inl (born_get hb2.born hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr (inW_of hpre (a := W 296 m) (n := stack + 200) (Nat.le_refl _) (by omega) hq))


/-- **Back from `grow_amortized`**: `Ok`, the header reloaded, on to the copy. -/
theorem growBack {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    {st : MachineState} (hA : AfterGrow k m i p c st) : Eventually (step1 Host.exe) (AtCpy k m i p c) st := by
  have hc := hA.core
  have hk := hc.cf.kept
  obtain ⟨hRm, hRn⟩ := frameAt hpre hk
  let E := Env.ofMachine st.data [(B m, 104)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S83 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w83_ok with hsp1 hbx1 h121 h131 hkp1 hmem1 hr1
  have hld : ∀ o, o + 8 ≤ 104 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hRm ho
  have hw0 : writesWithin w83.S1 [] = true := by unfold writesWithin; rw [hmem1]; rfl
  refine walk_then hp w83 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    trivial⟩
  · have h : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, GrowAmortized.eq_eq] at h
    rw [show E.regs .rax = BitVec.allOnes 64 from hA.rax] at h
    exact absurd h (by decide)
  · have hf0 := hm1.sameOutside_within hwf hw0
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := hf0.mono fun q ⟨_, hq, _⟩ => by simp at hq
    have hcf1 : CallFrame m (B m) (ws m) st1.data := X86.Cfg.CallFrame.walk1 hc.cf hm1 hwf hw0 (r := 0) (sz := 104)
      rfl rfl rfl
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_keep hf0 fun _ _ ⟨_, hq, _⟩ => by simp at hq
    exact ⟨hpc1, hc.slot hpre hf1 hcf1 (hm1.regs .r14 _ (keeps_reg hkp1 (q := .r14) (by simp))) hl1 (hm1.kept hwf),
      (hm1.regs .rbx _ hbx1).trans ((hld 8 (by decide)).trans hc.w8),
      (hm1.regs .r12 _ h121).trans ((hld 16 (by decide)).trans hc.w16),
      (hm1.regs .r13 _ h131).trans ((hld 24 (by decide)).trans hc.w24),
      (hm1.regs .rbp _ (keeps_reg hkp1 (q := .rbp) (by simp))).trans hA.rbp,
      (hm1.regs .r15 _ (keeps_reg hkp1 (q := .r15) (by simp))).trans hA.r15,
      (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), hA.le, hA.le4,
      (vals_keep hc.blk hf1 (fun q hq => frame_in hpre (o := 8) (by decide) hq) (by have := hA.le; omega)).trans
        hA.vals⟩

end

end

end X86.Pilot.Tensor
