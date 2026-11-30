module

public import X86.Pilot.NC38Head

/-!
# `New_call_38`: the product `high[i >> 10] * low[i % |low|]` stored at `out[i]`, the next head or the return
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_38 X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The pushes' words, as the frame keeps them. -/
theorem popsW {m d : MachineData} (hcf : CallFrame m (F m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 24 ∧ word d.dmem (F m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, hcf.words (0, m.regs.get64 .rbx) (by simp only [ws, List.mem_cons, true_or])⟩
  · exact ⟨by decide, hcf.words (8, m.regs.get64 .r14) (by simp only [ws, List.mem_cons, true_or, or_true])⟩

/-- The registers neither pushed nor written. -/
theorem keep_cs {m d : MachineData} (h : ∀ r ∈ kept4, d.regs.get64 r = m.regs.get64 r) :
    ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → d.regs.get64 q = m.regs.get64 q := by
  intro q hq hn
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp only [pops, List.map_cons, List.map_nil, List.mem_cons, true_or]) hn
  · exact h _ (by simp only [kept4, List.mem_cons, true_or])
  · exact h _ (by simp only [kept4, List.mem_cons, true_or, or_true])
  · exact h _ (by simp only [kept4, List.mem_cons, true_or, or_true])
  · exact absurd (by simp only [pops, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]) hn
  · exact h _ (by simp only [kept4, List.mem_cons, true_or, or_true])

theorem r9_next (x : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (x + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) =
      x + BitVec.ofNat 64 (16 * (i + 1)) + BitVec.ofNat 64 8 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 16 * (i + 1) = 16 * i + 16 by omega, BitVec.ofNat_add (16 * i) 16]
  ac_rfl

section
variable [Host]

/-- The product's environment: the stack, `low[i % |low|]`, `out[i]`. -/
abbrev EP (d m : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(F m, 24), (bP m + BitVec.ofNat 64 (16 * (i % bLen m)), 16), (rowA m i, 16)] (fun _ => 0) 0

/-- What a product's leaf leaves: `out[i]` written, nothing else but its bytes, the frame's words. -/
theorem afterP {k : Nat} {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : At7 k m i j st)
    (hwf : (EP st.data m i).WF) (S : SState) (st' : MachineState) (hm' : Match (EP st.data m i) S st'.data)
    (hst : stores S = true) :
    (∀ t, sOf m ≤ t → t < i + 1 → RowOk st'.data.dmem m t) ∧
      SameOutside m.dmem st'.data.dmem (Xr m (16 * (i + 1 - sOf m))) ∧ CallFrame m (F m) (ws m) st'.data := by
  have fx := hA.fx
  have hs := fx.ge
  have hi := fx.lt
  have hbz := hpre.bnz
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  have ri := row_nat hpre hs hi
  have hmod : i % bLen m < bLen m := Nat.mod_lt _ (Nat.pos_of_ne_zero hbz)
  have hrn : NoWrap (rowA m i) 16 := by unfold NoWrap; omega
  have hrK : Apart (rowA m i) 16 (F m) 24 := by unfold Apart; omega
  have hbm : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (16 * (i % bLen m))) 16 :=
    (hpre.bMap.shift (o := 16 * (i % bLen m)) (n' := 16) (by omega)).of_kept fx.cf.kept
  unfold stores at hst
  ok_split hst with hs0 hs8 hww hrg
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (rowA m i) 16) := by
    have h := hm'.sameOutside_range hwf hww (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl hrn (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have lB : ∀ h < 2, (EP st.data m i).load 1 (8 * h) 8 = bW m (i % bLen m) h := by
    intro h hh
    rw [load_eq (r := 1) rfl hbm (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keepA hpre (by omega) fx.frame hpre.bNw hpre.oBd.symm hpre.bK (o := 16 * (i % bLen m) + 8 * h) (by omega)
  have hv : ∀ h < 2, ((X86.Pilot.NC38Mul.SV.eval (EP st.data m i)).extractLsb' (64 * h) 64) = prod m i h := by
    intro h hh
    rw [X86.Pilot.NC38Mul.sv_lane _ hh, show (EP st.data m i).load 1 0 8 = _ from lB 0 (by decide),
      show (EP st.data m i).load 1 8 8 = _ from lB 1 (by decide)]
    show mulE (st.data.regs.get64 .r11) (st.data.regs.get64 .rbx) _ _ h = _
    rw [hA.r11, hA.rbx]
    rfl
  have hw0 : word st'.data.dmem (rowA m i) = prod m i 0 := by
    have e := hm'.word hwf (r := 2) (sz := 16) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
    rw [BitVec.add_zero, hs0] at e
    rw [e]
    exact hv 0 (by decide)
  have hw8 : word st'.data.dmem (rowA m i + BitVec.ofNat 64 8) = prod m i 1 := by
    have e := hm'.word hwf (r := 2) (sz := 16) (o := 8) (by rw [hrg]; rfl) rfl (by decide)
    rw [hs8] at e
    rw [e]
    exact hv 1 (by decide)
  refine ⟨fun t h1 h2 => ?_, (fx.frame.trans hf).mono fun p h => ?_,
    fx.cf.walk hm' hwf hww (r := 0) (sz := 24) rfl rfl fun q hq hne b sz' hbq => ?_⟩
  · rcases Nat.lt_or_ge t i with h | h
    · have rt := row_nat hpre h1 (by omega)
      have hk : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (rowA m t + BitVec.ofNat 64 o) =
          word st.data.dmem (rowA m t + BitVec.ofNat 64 o) := by
        intro o ho
        refine hf.word fun b hb hin => ?_
        rw [inRange_iff hrn, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
        omega
      have e0 := hk 0 (by decide)
      rw [BitVec.add_zero] at e0
      rw [RowOk, e0, hk 8 (by decide)]
      exact fx.done t h1 h
    · obtain rfl : t = i := by omega
      exact ⟨hw0, hw8⟩
  · rcases h with (h | h) | h
    · exact .inl (h.mono (by omega))
    · exact .inr h
    · rw [row_eq hs] at h
      exact .inl (h.widen (by omega) (hpre.oNw.mono (by omega)) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    cases hbq
    exact hrK

/-- **A product**: `out[i]` written; the next head, or the return. -/
theorem prodStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hA : At7 k m i j st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have fx := hA.fx
  have hs := fx.ge
  have hi := fx.lt
  have hbz := hpre.bnz
  have hkp := fx.cf.kept
  obtain ⟨a, b, hfe, ha, hb⟩ := wP_some hA.j
  have hk : Mapped st.data.dmem (F m) 24 := hpre.kMap.of_kept hkp
  have b0 := hpre.bNw
  have o0 := hpre.oNw
  have bK := hpre.bK
  have oK := hpre.oK
  have oBd := hpre.oBd
  unfold NoWrap at b0 o0
  unfold Apart at bK oK oBd
  have ri := row_nat hpre hs hi
  have hmod : i % bLen m < bLen m := Nat.mod_lt _ (Nat.pos_of_ne_zero hbz)
  have hB : (bP m + BitVec.ofNat 64 (16 * (i % bLen m))).toNat = (bP m).toNat + 16 * (i % bLen m) :=
    toNat_add_ofNat _ _ (by omega)
  have hbm : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (16 * (i % bLen m))) 16 :=
    (hpre.bMap.shift (o := 16 * (i % bLen m)) (n' := 16) (by omega)).of_kept hkp
  have hbn : NoWrap (bP m + BitVec.ofNat 64 (16 * (i % bLen m))) 16 := hpre.bNw.shift (by omega) (by omega)
  have hrm : Mapped st.data.dmem (rowA m i) 16 := by
    rw [row_eq hs]
    exact (hpre.oMap.shift (by omega)).of_kept hkp
  have hrn : NoWrap (rowA m i) 16 := by unfold NoWrap; omega
  have hwf : (EP st.data m i).WF := by
    env_with [⟨hk, hpre.kNw⟩, ⟨hbm, hbn⟩, ⟨hrm, hrn⟩] [bK, oK, oBd, hB, ri, hmod, hs, hi]
  have hi64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.le_of_lt (m.regs.get64 .rdx).isLt)
  have hi1 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hi (m.regs.get64 .rdx).isLt
  have h0 : Match (EP st.data m i) (init [24, 16, 16] [(.rsp, .ptr 0 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨fx.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EP st.data m i) SP st.data := by
    refine ((h0.withAlias ?_).withAlias ?_).withVReg .mm0 (v := tV) (fx.v0.trans (tV_val _).symm)
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .shl .W64 (st.data.regs.get64 .rdx)
        (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (16 * (i % bLen m))) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero, hA.r10, hA.rdx, shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show i % bLen m * 2 ^ 4 = 16 * (i % bLen m) by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show st.data.regs.get64 .r9 = _
      rw [Env.base_eq (b := rowA m i) (n := 16) rfl, fx.r9, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  unfold pLeaf0 at ha
  unfold pLeaf1 at hb
  ok_split ha with a0 a1 aS asp apop
  ok_split hb with b0 b1 bS bsp bk bsi br9 bv0
  refine walk_then hp hfe hwf ⟨by simp only [a0, Stop.RetOk], by simp only [b0, Stop.RetOk], trivial⟩ hA.pc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · rw [a1] at hc
    have heq : i + 1 = eOf m := by
      have h1 : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = true := hc.1
      rw [fx.rcx, fx.rsi, addN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1] at h1
      simp only [decide_eq_true_eq] at h1
      unfold eOf
      omega
    obtain ⟨hdone, hfr, hcf⟩ := afterP hpre hA hwf _ st' hm' aS
    rw [a0] at hpc'
    exact ⟨exit_ret (r := 0) rfl hk (o := 16) (by decide)
      (fx.cf.words (16, word m.dmem (rspOf m)) (by simp only [ws, List.mem_cons, true_or, or_true])) hpc',
      exit_rsp hm' rfl asp (k := 24) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t ht1 ht2 => hdone t ht1 (by omega), by rw [← heq]; exact hfr,
      exit_saved hm' rfl hk apop (popsW fx.cf) (keep_cs fx.cs), hcf.kept, hcf.df⟩
  · rw [b1] at hc
    have hne : i + 1 ≠ eOf m := by
      have h1 : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = false := hc.1
      rw [fx.rcx, fx.rsi, addN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1] at h1
      simp only [decide_eq_false_iff_not] at h1
      unfold eOf
      omega
    obtain ⟨hdone, hfr, hcf⟩ := afterP hpre hA hwf _ st' hm' bS
    rw [b0] at hpc'
    have kr : ∀ q ∈ [Reg64.rcx, .rdi, .r8, .rbp, .r12, .r13, .r15],
        st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq => kreg hm' bk hq
    refine ⟨hpc', ⟨by omega, by omega, (kr .rcx (by simp)).trans fx.rcx, ?_, (kr .r8 (by simp)).trans fx.r8,
      (kr .rdi (by simp)).trans fx.rdi, ?_, (hm'.regs .rsp _ bsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.vregs .mm0 _ bv0).trans (tV_val _), fun r hr => ?_, hcf, hdone, hfr⟩⟩
    · rw [hm'.regs .rsi _ bsi]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [fx.rsi, addN]
    · rw [hm'.regs .r9 _ br9]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r9) = _
      rw [fx.r9]
      exact r9_next _ _
    · have hr' : r ∈ [Reg64.rcx, .rdi, .r8, .rbp, .r12, .r13, .r15] := by
        simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      exact (kr r hr').trans (fx.cs r hr)

end

end

end X86.Pilot.NC38
