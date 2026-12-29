module

public import ProverX64V3Clmul.Pool.FinishCall.ExecScan
public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverX64V3Clmul.Pool.FinishCounts.Trampoline
public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# A pc of the count pass's inline scan in `segments::run` (x86-64)

`scan_pc`: from `L673` (`4131`) at pc `j` of the run's counts, with `K ≥ 1` segments, `run` makes
pc `j`'s counts serial as `slotScan` does: it reads the total into EBP, runs `K mod 4` segments in
the remainder loop (`L675`, `loopR`) and the rest four at a time (`L679`, `loopU`), then writes the
total back (`L680`), on to the next pc (`L682`, `4126`) or past the chunk's last (`L664`, `4076`).

The memory during the pass is the trampoline's (`FinishCounts.SegsAt`, `FinishCounts.PcAt`): the
code is the trampoline's loops inlined, with other registers. R8 holds `t << 14` and R9 the pc's
index in its chunk, so a segment's count is at `R8 + seg s + 4 R9` (`hAddr`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.FinishCall.Fix (renv_ptr)
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Pool.FinishCounts (pre PcAt SegsAt csum csum_succ csum_zero csum_four pre_add
  u32Byte_mod_add trunc32_ofNat add32_ofNat byteOf_mod32 u32Byte_mod32 wordOf_lt32 apart_of_inRange
  get?_written segsAt_zero mapped32)
open ProverX64V3Clmul.Pool.GPowers (lastS_apply remS_apply ult24_ofNat eq32_ofNat shl3_apply end_apply
  sub8_apply add_ofNat_eq_iff)
open ProverAsm.Runtime (WordAt wordOf u32Byte countAddr slotScan)

@[expose] public section

variable [Host] {k : Nat}

section
variable {tot sp R8 R9 : BitVec 64} {seg : Nat → BitVec 64} {K P j : Nat} {cell : BitVec 64}
  {d0 : DataMem}

/-- The memory after a segment's step from `d` at `a`: the count at `A` written with `x`, every
other byte `d`'s. -/
private theorem step_mem {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {A : BitVec 64} (hb : env.regions[1]? = some (A, 4)) (hnA : A.toNat + 4 ≤ 2 ^ 64)
    {v : Sym} (hmem : S.mem = [⟨1, 0, 4, v⟩]) :
    (∀ p, InRange A 4 p → m.dmem.get? p = some (Sym.byteOf (v.eval env) (p - A).toNat)) ∧
    (∀ p, ¬ InRange A 4 p → m.dmem.get? p = env.mem0.get? p) := by
  refine ⟨fun p hp ↦ get?_written hm hb (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp,
    fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ hp ?_⟩
  rw [hmem, List.mem_singleton] at hw'
  subst hw'
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact (inRange_iff hnA).mpr ⟨by omega, by omega⟩

/-- **The remainder loop** (`L675`): from `s` segments with `8 n` in R12, `0 < n < 4`, the
segments to `s + n`; then, with fewer than four segments, the total's write (`L680`), else the
unrolled loop (`L679`) with R10 `sp + 8 K`. -/
theorem loopR (hp : Placed code k) (hP : PcAt tot seg K P j cell sp d0) (hK1 : 1 ≤ K)
    (hAddr : ∀ s < K, R8 + seg s + R9 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    {R : MachineState → Prop} :
    ∀ n s, 0 < n → n < 4 → s + n ≤ K → ∀ st : MachineState,
      st.pc = Host.addrOf (k + 4143) → SegsAt tot seg j d0 st.data.dmem s →
      reg st.data .r11 = sp + BitVec.ofNat 64 (8 * s) →
      reg st.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32) →
      reg st.data .r12 = BitVec.ofNat 64 (8 * n) → reg st.data .r8 = R8 → reg st.data .r9 = R9 →
      reg st.data .r10 = BitVec.ofNat 64 K → reg st.data .r14 = sp →
      reg st.data .r15 = BitVec.ofNat 64 (8 * K - 8) →
      (∀ st', SegsAt tot seg j d0 st'.data.dmem (s + n) →
        reg st'.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 (s + n) % 2 ^ 32) →
        (∀ r ∈ segKeep, reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
        ((K < 4 ∧ st'.pc = Host.addrOf (k + 4184)) ∨
          (4 ≤ K ∧ st'.pc = Host.addrOf (k + 4160) ∧
            reg st'.data .r11 = sp + BitVec.ofNat 64 (8 * (s + n)) ∧
            reg st'.data .r10 = sp + BitVec.ofNat 64 (8 * K))) →
        Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, s, _, hn4, hsn, st, hpc, hsg, hr11, hrbp, hr12, hr8, hr9, hr10, hr14, hr15, cont => by
    have hs : s < K := by omega
    have hsp := hP.spNW
    have hK64 : 8 * K < 2 ^ 64 := (by have := hP.spNW; omega)
    set a := sp + BitVec.ofNat 64 (8 * s) with ha
    set A := countAddr tot seg j (s + 1) with hAd
    have hna : a.toNat + 8 ≤ 2 ^ 64 := by rw [ha, toNat_add_ofNat _ _ (by omega)]; omega
    have hnA := hP.cntNW (s + 1) (by omega)
    have hmA : Mapped st.data.dmem A 4 := hsg.mapped hP (by omega) (by omega) (by omega)
    have hw : WordAt st.data.dmem a 8 (seg s).toNat := hsg.segw hP (by omega) hs
    have hap : Apart A 4 a 8 := apart_of_inRange (by decide) (by decide) hnA hna
      fun p h ↦ hP.segApart (s + 1) (by omega) s hs p h
    let env : Env := { Env.ofMachine st.data [(a, 8), (A, 4)] with roRegions := [0] }
    have hwf : env.WFRo := by
      refine Env.wf_of_ro (env := env) ⟨⟨hw.1, hna⟩, ⟨hmA, hnA⟩, trivial⟩ ?_
      intro r r' b b' n n' hr hne h1 h2
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      have hr1 : r = 1 := by simp only [env, List.mem_singleton] at hr; omega
      have hr0 : r' = 0 := by omega
      subst hr1 hr0
      simp only [env] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hap
    have hld0 : env.load 0 0 8 = seg s := by
      rw [ProverX64V3Clmul.Trace.eval_load (v := (seg s).toNat)
        (by show WordAt st.data.dmem (a + BitVec.ofNat 64 0) 8 _; rw [BitVec.add_zero]; exact hw),
        ProverX64V3Clmul.Trace.ofNat_toNat']
    have hm : Match env scanR st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st.data .r11 = a + BitVec.ofInt 64 0
        rw [hr11, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .r8) (env.load 0 0 8))
          (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 4)) = A + BitVec.ofInt 64 0
        rw [hld0, hr8, hr9, ProverX64V3Clmul.Trace.add_ofInt_zero]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact hAddr s hs
    have hld1 : env.load 1 0 4 = BitVec.ofNat 64 (wordOf st.data.dmem A 4) := by
      rw [ProverX64V3Clmul.Trace.load_eq_wordOf', show env.base 1 + BitVec.ofNat 64 0 = A from
        BitVec.add_zero _]
      rfl
    have hwA : wordOf st.data.dmem A 4 = wordOf d0 A 4 := hsg.wordOf_eq hP (by omega) (by omega) (by omega)
    have hval : (Sym.un .trunc .W32 (.reg .rbp)).eval env =
        BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32 % 2 ^ 32) := by
      show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
      rw [hrbp, trunc32_ofNat]
    have hsum : (Sym.bin .add .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 0 4)).eval env =
        BitVec.ofNat 64 (pre tot seg j d0 (s + 1) % 2 ^ 32) := by
      show BinOp.apply .add .W32 ((Sym.un .trunc .W32 (.reg .rbp)).eval env) (env.load 1 0 4) = _
      rw [hval, hld1, hwA, add32_ofNat, Nat.mod_mod, Nat.mod_add_mod, pre_add tot seg j d0 s 1,
        csum_succ, csum_zero, Nat.zero_add, Nat.add_zero]
    -- The memory after the step, whichever leaf.
    have hmem : ∀ {S : SState} {m : MachineData}, Match env S m →
        S.mem = [⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] →
        SegsAt tot seg j d0 m.dmem (s + 1) := fun hm' hmS ↦ by
      obtain ⟨hin, hout⟩ := step_mem hm' hwf rfl hnA hmS
      refine hsg.step hP (n := 1) (by omega) (fun m hm p hp ↦ ?_) fun p hp ↦ hout p (hp 0 (by decide))
      obtain rfl : m = 0 := by omega
      rw [hin p hp, hval, byteOf_mod32 _ hp, u32Byte_mod32 _ hp]
      simp only [csum_zero, Nat.add_zero]
    have c_r0 : cR0.eval env = decide (n ≠ 0) := by
      show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (reg st.data .r12)) (BitVec.ofNat 64 0)) = _
      rw [hr12, sub8_apply, show BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      by_cases h0 : n = 0 <;> simp [h0]
    have c_24 : cR24.eval env = decide (K < 4) := by
      show CmpOp.apply .ult .W64 (reg st.data .r15) (BitVec.ofNat 64 24) = _
      rw [hr15]
      exact ult24_ofNat hK1 hK64
    have hr11' : sp + BitVec.ofNat 64 (8 * s) + BitVec.ofInt 64 8 = sp + BitVec.ofNat 64 (8 * (s + 1)) := by
      rw [BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        Nat.mul_succ]
    obtain ⟨⟨hbp0, h110, h120, hm0, hk0⟩, ⟨hbp1, hm1, hk1⟩, ⟨hbp2, h112, h102, hm2, hk2⟩⟩ := sR_S
    have keep : ∀ {S : SState} {m : MachineData} {rs : List Reg64}, Match env S m →
        keepsAll S rs = true → ∀ r ∈ rs, reg m r = reg st.data r :=
      fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
    refine walk_then hp sR_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
    · rintro st1 ⟨hm', ⟨hc1, -⟩, hpc1⟩
      rw [c_r0] at hc1
      have hn0 : n ≠ 0 := of_decide_eq_true hc1
      have hk : ∀ r ∈ .r10 :: segKeep, reg st1.data r = reg st.data r := keep hm' hk0
      refine loopR hp hP hK1 hAddr n (s + 1) (by omega) (by omega) (by omega) st1 hpc1 (hmem hm' hm0)
        ((hm'.regs .r11 _ h110).trans (by rw [← hr11']; rfl)) ((hm'.regs .rbp _ hbp0).trans hsum)
        ((hm'.regs .r12 _ h120).trans ?_) ((hk .r8 (by simp [segKeep])).trans hr8)
        ((hk .r9 (by simp [segKeep])).trans hr9) ((hk .r10 (by simp)).trans hr10)
        ((hk .r14 (by simp [segKeep])).trans hr14) ((hk .r15 (by simp [segKeep])).trans hr15)
        fun st' h1 h2 h3 h4 h5 ↦ ?_
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (reg st.data .r12) = _
        rw [hr12, sub8_apply]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · rw [show s + 1 + n = s + (n + 1) by omega] at h1 h2 h5
        exact cont st' h1 h2 (fun r hr ↦ (h3 r hr).trans (hk r (List.mem_cons_of_mem _ hr)))
          (h4.trans hm'.df) h5
    · rintro st1 ⟨hm', ⟨hc1, hc2, -⟩, hpc1⟩
      rw [c_24] at hc1
      rw [c_r0] at hc2
      obtain rfl : n = 0 := by simpa using hc2
      exact cont st1 (hmem hm' hm1) ((hm'.regs .rbp _ hbp1).trans hsum)
        (fun r hr ↦ keep hm' hk1 r (List.mem_cons_of_mem _ hr)) hm'.df
        (.inl ⟨of_decide_eq_true hc1, hpc1⟩)
    · rintro st1 ⟨hm', ⟨hc1, hc2, -⟩, hpc1⟩
      rw [c_24] at hc1
      rw [c_r0] at hc2
      obtain rfl : n = 0 := by simpa using hc2
      have hk : ∀ r ∈ segKeep, reg st1.data r = reg st.data r := keep hm' hk2
      refine cont st1 (hmem hm' hm2) ((hm'.regs .rbp _ hbp2).trans hsum) hk hm'.df
        (.inr ⟨by have := of_decide_eq_false hc1; omega, hpc1,
          (hm'.regs .r11 _ h112).trans (by rw [← hr11']; rfl), (hm'.regs .r10 _ h102).trans ?_⟩)
      show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r10)
        (BitVec.ofNat 64 8)) = _
      rw [hr14, hr10]
      exact end_apply sp K


/-- **The unrolled loop** (`L679`): from `s` segments, `K - s` a positive multiple of `4`, the
segments to `K`, then the total's write (`L680`). -/
theorem loopU (hp : Placed code k) (hP : PcAt tot seg K P j cell sp d0)
    (hAddr : ∀ s < K, R8 + seg s + R9 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    {R : MachineState → Prop} :
    ∀ n s, 0 < n → s + 4 * n = K → ∀ st : MachineState,
      st.pc = Host.addrOf (k + 4160) → SegsAt tot seg j d0 st.data.dmem s →
      reg st.data .r11 = sp + BitVec.ofNat 64 (8 * s) →
      reg st.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32) →
      reg st.data .r10 = sp + BitVec.ofNat 64 (8 * K) → reg st.data .r8 = R8 → reg st.data .r9 = R9 →
      (∀ st', SegsAt tot seg j d0 st'.data.dmem K →
        reg st'.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 K % 2 ^ 32) →
        (∀ r ∈ segKeepU, reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
        st'.pc = Host.addrOf (k + 4184) → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st
  | 0, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, s, _, hsn, st, hpc, hsg, hr11, hrbp, hr10, hr8, hr9, cont => by
    have hsp := hP.spNW
    set a := sp + BitVec.ofNat 64 (8 * s) with ha
    set A : Nat → BitVec 64 := fun m ↦ countAddr tot seg j (s + 1 + m) with hAd
    have hna : a.toNat + 32 ≤ 2 ^ 64 := by rw [ha, toNat_add_ofNat _ _ (by omega)]; omega
    have ham : ∀ m < 4, a + BitVec.ofNat 64 (8 * m) = sp + BitVec.ofNat 64 (8 * (s + m)) := fun m _ ↦ by
      rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    have hw : ∀ m < 4, WordAt st.data.dmem (a + BitVec.ofNat 64 (8 * m)) 8 (seg (s + m)).toNat :=
      fun m hm ↦ by rw [ham m hm]; exact hsg.segw hP (by omega) (by omega)
    have hnA : ∀ m < 4, (A m).toNat + 4 ≤ 2 ^ 64 := fun m hm ↦ hP.cntNW _ (by omega)
    have hmA : ∀ m < 4, Mapped st.data.dmem (A m) 4 := fun m hm ↦
      hsg.mapped hP (by omega) (by omega) (by omega)
    have hap : ∀ m < 4, Apart (A m) 4 a 32 := fun m hm ↦
      apart_of_inRange (by decide) (by decide) (hnA m hm) hna fun p h hin ↦ by
        rw [inRange_iff hna, ha, toNat_add_ofNat _ _ (by omega)] at hin
        refine hP.segApart _ (by omega) (s + (p.toNat - sp.toNat - 8 * s) / 8) (by omega) p h ?_
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        omega
    have hapc : ∀ m m', m < 4 → m' < 4 → m ≠ m' → Apart (A m) 4 (A m') 4 := fun m m' hm hm' hne ↦
      apart_of_inRange (by decide) (by decide) (hnA m hm) (hnA m' hm') fun p h ↦
        hP.dist (by omega) (by omega) (by omega) h
    let env : Env := { Env.ofMachine st.data [(a, 32), (A 0, 4), (A 1, 4), (A 2, 4), (A 3, 4)] with
      roRegions := [0] }
    have hwf : env.WFRo := by
      refine Env.wf_of_ro (env := env) ⟨⟨mapped32 fun m hm ↦ (hw m hm).1, hna⟩,
        ⟨hmA 0 (by decide), hnA 0 (by decide)⟩, ⟨hmA 1 (by decide), hnA 1 (by decide)⟩,
        ⟨hmA 2 (by decide), hnA 2 (by decide)⟩, ⟨hmA 3 (by decide), hnA 3 (by decide)⟩, trivial⟩ ?_
      intro r r' b b' n n' hr hne h1 h2
      have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
      have hr5' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
      have hr0 : r ≠ 0 := by rintro rfl; simp [env] at hr
      interval_cases r <;> interval_cases r' <;> simp only [env] at h1 h2 <;> (try omega) <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
        first
        | exact hap _ (by decide)
        | exact hapc _ _ (by decide) (by decide) (by decide)
    have hld : ∀ m < 4, env.load 0 (8 * m) 8 = seg (s + m) := fun m hm ↦ by
      rw [ProverX64V3Clmul.Trace.eval_load (v := (seg (s + m)).toNat) (hw m hm),
        ProverX64V3Clmul.Trace.ofNat_toNat']
    have hal : ∀ m < 4, (scanCnt (8 * m)).eval env = env.base (m + 1) + BitVec.ofInt 64 0 :=
      fun m hm ↦ by
        show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg st.data .r8) (env.load 0 (8 * m) 8))
          (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 4)) = _
        rw [hld m hm, hr8, hr9, ProverX64V3Clmul.Trace.add_ofInt_zero]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hAddr (s + m) (by omega), Nat.add_right_comm]
        interval_cases m <;> rfl
    have hm : Match env scanU st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
        ⟨hal 0 (by decide), hal 1 (by decide), hal 2 (by decide), hal 3 (by decide), trivial⟩
      show reg st.data .r11 = a + BitVec.ofInt 64 0
      rw [hr11, ProverX64V3Clmul.Trace.add_ofInt_zero]
    obtain ⟨c, hcd⟩ : ∃ c : Nat → Nat, c = fun m ↦ wordOf st.data.dmem (A m) 4 := ⟨_, rfl⟩
    have hc : ∀ m < 4, env.load (m + 1) 0 4 = BitVec.ofNat 64 (c m) := fun m hm ↦ by
      rw [ProverX64V3Clmul.Trace.load_eq_wordOf', BitVec.add_zero, hcd]
      interval_cases m <;> rfl
    set x := pre tot seg j d0 s % 2 ^ 32 with hx
    obtain ⟨s0, s1, s2, s3, s4⟩ := csum_four c x
    have v0 : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 (x % 2 ^ 32) := by
      show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
      rw [hrbp, trunc32_ofNat]
    have v1 : (sumU 1).eval env = BitVec.ofNat 64 ((x + c 0) % 2 ^ 32) := by
      show BinOp.apply .add .W32 (reg st.data .rbp) (env.load 1 0 4) = _
      rw [hrbp, hc 0 (by decide), add32_ofNat]
    have v2 : (sumU 2).eval env = BitVec.ofNat 64 ((x + c 0 + c 1) % 2 ^ 32) := by
      show BinOp.apply .add .W32 ((sumU 1).eval env) (env.load 2 0 4) = _
      rw [v1, hc 1 (by decide), add32_ofNat, Nat.mod_add_mod]
    have v3 : (sumU 3).eval env = BitVec.ofNat 64 ((x + c 0 + c 1 + c 2) % 2 ^ 32) := by
      show BinOp.apply .add .W32 ((sumU 2).eval env) (env.load 3 0 4) = _
      rw [v2, hc 2 (by decide), add32_ofNat, Nat.mod_add_mod]
    have v4 : (sumU 4).eval env = BitVec.ofNat 64 ((x + c 0 + c 1 + c 2 + c 3) % 2 ^ 32) := by
      show BinOp.apply .add .W32 ((sumU 3).eval env) (env.load 4 0 4) = _
      rw [v3, hc 3 (by decide), add32_ofNat, Nat.mod_add_mod]
    have hcs : ∀ m, m ≤ 4 → csum c m =
        csum (fun m ↦ wordOf d0 (countAddr tot seg j (s + 1 + m)) 4) m := by
      intro m hm
      simp only [csum, hcd]
      congr 1
      refine List.map_congr_left fun m' hm' ↦ ?_
      rw [List.mem_range] at hm'
      exact hsg.wordOf_eq hP (by omega) (by omega) (by omega)
    obtain ⟨hrbp', hr11', hmem, hkeep⟩ := sU_S
    have post : ∀ {m : MachineData}, Match env sU.S0 m →
        SegsAt tot seg j d0 m.dmem (s + 4) ∧
          reg m .rbp = BitVec.ofNat 64 (pre tot seg j d0 (s + 4) % 2 ^ 32) := fun hm' ↦ by
      refine ⟨hsg.step hP (n := 4) (by omega) (fun m hm4 p hp ↦ ?_) (fun p hp ↦ ?_), ?_⟩
      · have hi : (p - A m).toNat < 4 := hp
        rw [← hcs m (by omega), ← u32Byte_mod_add _ _ hi, ← hx]
        interval_cases m
        · rw [get?_written hm' (r := 1) (v := .un .trunc .W32 (.reg .rbp)) rfl
            (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v0, byteOf_mod32 _ hi, s0]
        · rw [get?_written hm' (r := 2) (v := sumU 1) rfl
            (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v1, byteOf_mod32 _ hi, s1]
        · rw [get?_written hm' (r := 3) (v := sumU 2) rfl
            (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v2, byteOf_mod32 _ hi, s2]
        · rw [get?_written hm' (r := 4) (v := sumU 3) rfl
            (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, v3, byteOf_mod32 _ hi, s3]
      · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
        simp only [hmem, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> simp only [env] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
          simp only at h1 h2
        · exact hp 3 (by decide) ((inRange_iff (hnA 3 (by decide))).mpr ⟨by omega, by omega⟩)
        · exact hp 2 (by decide) ((inRange_iff (hnA 2 (by decide))).mpr ⟨by omega, by omega⟩)
        · exact hp 1 (by decide) ((inRange_iff (hnA 1 (by decide))).mpr ⟨by omega, by omega⟩)
        · exact hp 0 (by decide) ((inRange_iff (hnA 0 (by decide))).mpr ⟨by omega, by omega⟩)
      · refine (hm'.regs .rbp _ hrbp').trans ?_
        rw [v4, ← s4, hcs 4 le_rfl, hx, Nat.mod_add_mod, pre_add tot seg j d0 s 4]
    have heq : a + BitVec.ofInt 64 32 = sp + BitVec.ofNat 64 (8 * (s + 4)) := by
      rw [ha, BitVec.add_assoc, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, Nat.mul_add]
    have c_u : cU.eval env = decide (n ≠ 0) := by
      show (!(a + BitVec.ofInt 64 32 == reg st.data .r10)) = _
      rw [heq, hr10]
      by_cases h0 : n = 0
      · subst h0
        rw [show s + 4 = K by omega]
        simp
      · rw [show (sp + BitVec.ofNat 64 (8 * (s + 4)) == sp + BitVec.ofNat 64 (8 * K)) = false from
          beq_eq_false_iff_ne.mpr fun h ↦ absurd ((ProverX64V3Clmul.Pool.GPowers.add_ofNat_eq_iff (by have := hP.spNW; omega) (by have := hP.spNW; omega)).mp h)
            (by omega)]
        simp [h0]
    have keep : ∀ {m : MachineData}, Match env sU.S0 m →
        ∀ r ∈ (.r10 :: .r12 :: segKeepU), reg m r = reg st.data r :=
      fun hm' r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
    refine walk_then hp sU_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
    · rintro st1 ⟨hm', ⟨hc1, -⟩, hpc1⟩
      rw [c_u] at hc1
      have hn0 : n ≠ 0 := of_decide_eq_true hc1
      obtain ⟨hs1, hb1⟩ := post hm'
      have hk := keep hm'
      refine loopU hp hP hAddr n (s + 4) (by omega) (by omega) st1 hpc1 hs1
        ((hm'.regs .r11 _ hr11').trans heq) hb1 ((hk .r10 (by simp)).trans hr10)
        ((hk .r8 (by simp [segKeepU])).trans hr8) ((hk .r9 (by simp [segKeepU])).trans hr9)
        fun st' h1 h2 h3 h4 h5 ↦ cont st' h1 h2
          (fun r hr ↦ (h3 r hr).trans (hk r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
          (h4.trans hm'.df) h5
    · rintro st1 ⟨hm', ⟨hc1, -⟩, hpc1⟩
      rw [c_u] at hc1
      obtain rfl : n = 0 := by simpa using hc1
      obtain ⟨hs1, hb1⟩ := post hm'
      rw [show s + 4 = K by omega] at hs1 hb1
      exact cont st1 hs1 hb1 (fun r hr ↦ keep hm' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
        hm'.df hpc1


/-- `L673`'s `K mod 4` and `K < 4`, `K` in R10. -/
theorem remK_eval {env : Env} {K : Nat} (hK1 : 1 ≤ K) (hK64 : 8 * K < 2 ^ 64)
    (h : env.regs .r10 = BitVec.ofNat 64 K) :
    lastK.eval env = BitVec.ofNat 64 (8 * K - 8) ∧ remK.eval env = BitVec.ofNat 64 (K % 4) := by
  have hl : lastK.eval env = BitVec.ofNat 64 (8 * K - 8) := by
    simp only [lastK, Sym.eval, h]
    exact lastS_apply hK1 hK64
  refine ⟨hl, ?_⟩
  simp only [remK, Sym.eval, hl]
  exact remS_apply hK1 hK64

/-- **The total written back** (`L680`): the total `x` to word `0` at `A` (RAX), then the next pc
(`L682`) or past the chunk (`L664`). -/
theorem scan_tot (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4184))
    {A : BitVec 64} {x : Nat} (hrax : reg st.data .rax = A) (hmA : Mapped st.data.dmem A 4)
    (hnA : A.toNat + 4 ≤ 2 ^ 64) (hrbp : reg st.data .rbp = BitVec.ofNat 64 x) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if A + 4#64 = reg st.data .rdx then Host.addrOf (k + 4076) else Host.addrOf (k + 4126)) ∧
      reg st'.data .rax = A + 4#64 ∧
      (∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9], reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df ∧
      (∀ p, InRange A 4 p → st'.data.dmem.get? p = some (u32Byte x (p - A).toNat)) ∧
      ∀ p, ¬ InRange A 4 p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  let env : Env := Env.ofMachine st.data [(A, 4)]
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmA, hnA⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env scanW st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rax = A + BitVec.ofInt 64 0
      rw [hrax, ProverX64V3Clmul.Trace.add_ofInt_zero], trivial⟩ trivial trivial trivial
  obtain ⟨hax, hmem, hk⟩ := sW_S
  have hval : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 (x % 2 ^ 32) := by
    show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
    rw [hrbp, trunc32_ofNat]
  have c_w : cW.eval env = !decide (A + 4#64 = reg st.data .rdx) := by
    show (!(A + BitVec.ofInt 64 4 == reg st.data .rdx)) = _
    rw [show BitVec.ofInt 64 4 = 4#64 from rfl]
    by_cases h : A + 4#64 = reg st.data .rdx <;> simp [h]
  have post : ∀ {m : MachineData}, Match env sW.S0 m →
      reg m .rax = A + 4#64 ∧ (∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9], reg m r = reg st.data r) ∧
      (∀ p, InRange A 4 p → m.dmem.get? p = some (u32Byte x (p - A).toNat)) ∧
      ∀ p, ¬ InRange A 4 p → m.dmem.get? p = st.data.dmem.get? p := fun hm' ↦ by
    refine ⟨(hm'.regs .rax _ hax).trans rfl,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [get?_written hm' (r := 0) (v := .un .trunc .W32 (.reg .rbp)) rfl
        (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, hval, byteOf_mod32 _ hp]
    · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
      rw [hmem, List.mem_singleton] at hw'
      subst hw'
      simp only [env, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact (inRange_iff hnA).mpr ⟨by omega, by omega⟩
  refine walk_then hp sW_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
  · rintro st' ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [c_w] at hc
    have hne : ¬ A + 4#64 = reg st.data .rdx := by simpa using hc
    obtain ⟨h1, h2, h3, h4⟩ := post hm'
    exact .done _ ⟨by rw [hpc', ite_eq_right hne], h1, h2, hm'.df, h3, h4⟩
  · rintro st' ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [c_w] at hc
    have he : A + 4#64 = reg st.data .rdx := by simpa using hc
    obtain ⟨h1, h2, h3, h4⟩ := post hm'
    exact .done _ ⟨by rw [hpc', ite_eq_left he], h1, h2, hm'.df, h3, h4⟩

/-- What a pc's pass of the inline scan leaves, from `st` at `L673`: RAX the next total's address,
on to `L682` or, past the chunk's end (RDX), `L664`; RCX, RDX, RSI, RDI, RSP, R8, R9 and the
direction flag kept; memory `slotScan`'s of pc `j`. -/
def ScanPcOut (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (st st' : MachineState) : Prop :=
  st'.pc = (if countAddr tot seg j 0 + 4#64 = reg st.data .rdx then Host.addrOf (k + 4076)
    else Host.addrOf (k + 4126)) ∧
  reg st'.data .rax = countAddr tot seg j 0 + 4#64 ∧
  (∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9], reg st'.data r = reg st.data r) ∧
  st'.data.df = st.data.df ∧
  ∀ p, st'.data.dmem.get? p = (slotScan tot seg K j st.data.dmem).get? p

/-- **A pc's pass of the inline scan** (`L673` to `L682` or `L664`): with `K ≥ 1` segments, pc
`j`'s counts made serial; the `Vec` of the segments' arrays at `R + 528` in `run`'s frame (RCX),
its buffer `sp` and length `K`. -/
theorem scan_pc (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4131))
    {R : BitVec 64} (hP : PcAt tot seg K P j cell sp st.data.dmem) (hK1 : 1 ≤ K)
    (hAddr : ∀ s < K, R8 + seg s + R9 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    (hrsp : reg st.data .rsp = R) (hrcx : reg st.data .rcx = R + 528#64)
    (hrax : reg st.data .rax = countAddr tot seg j 0) (hr8 : reg st.data .r8 = R8)
    (hr9 : reg st.data .r9 = R9) (hr10 : reg st.data .r10 = BitVec.ofNat 64 K)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hfnw : NoWrap (R - 8#64) 2456)
    (hwsp : WordAt st.data.dmem (R + 536#64) 8 sp.toNat)
    (hap : Apart (R - 8#64) 2456 (countAddr tot seg j 0) 4) :
    Eventually (step1 Host.exe) (ScanPcOut (k := k) tot seg K j st) st := by
  obtain ⟨d0, hd0⟩ : ∃ d0, st.data.dmem = d0 := ⟨_, rfl⟩
  rw [hd0] at hP hfm hwsp
  have hsp := hP.spNW
  have hK64 : 8 * K < 2 ^ 64 := (by have := hP.spNW; omega)
  have hnA0 := hP.cntNW 0 (by omega)
  let env : Env := renv R st.data [(countAddr tot seg j 0, 4)] [0]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨by show Mapped st.data.dmem _ _; rw [hd0]; exact hfm, hfnw⟩,
      ⟨by show Mapped st.data.dmem _ _; rw [hd0]; exact hP.cntM 0 (by omega), hnA0⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by simp only [env, List.mem_singleton] at hr; omega
    have hr0 : r' = 0 := by omega
    subst hr1 hr0
    simp only [env] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ProverX64V3Clmul.Trace.apart_symm hap
  have hm : Match env scanP st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, ?_, trivial⟩ trivial trivial
      trivial
    · show reg st.data .rcx = _
      rw [hrcx]; exact (renv_ptr 528).symm
    · show reg st.data .rax = countAddr tot seg j 0 + BitVec.ofInt 64 0
      rw [hrax, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hr10e : env.regs .r10 = BitVec.ofNat 64 K := hr10
  obtain ⟨hlast, hrem⟩ := remK_eval hK1 hK64 hr10e
  have c_rem : cRem0.eval env = decide (K % 4 = 0) := by
    simp only [cRem0, SBool.eval, Sym.eval, hrem]
    exact eq32_ofNat (Nat.mod_lt _ (by decide))
  have c_lt : cLt4.eval env = decide (K < 4) := by
    simp only [cLt4, SBool.eval, Sym.eval, hlast]
    exact ult24_ofNat hK1 hK64
  have hspv : (Sym.load 0 544 8).eval env = sp := by
    rw [show (544 : Nat) = 536 + 8 from rfl, renv_word (by rw [hd0]; exact hwsp),
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have htot : (Sym.load 1 0 4).eval env = BitVec.ofNat 64 (pre tot seg j d0 0 % 2 ^ 32) := by
    show env.load 1 0 4 = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', show env.base 1 + BitVec.ofNat 64 0 =
      countAddr tot seg j 0 from BitVec.add_zero _]
    show BitVec.ofNat 64 (wordOf st.data.dmem (countAddr tot seg j 0) 4) = _
    rw [hd0, pre, show csum (fun q ↦ wordOf d0 (countAddr tot seg j (q + 1)) 4) 0 = 0 from rfl,
      Nat.add_zero, Nat.mod_eq_of_lt (wordOf_lt32 _ _)]
  have hsp0 : sp + BitVec.ofNat 64 (8 * 0) = sp := by rw [Nat.mul_zero, BitVec.add_zero]
  -- The total written back, from `L680`, after the `K` segments.
  have tail : ∀ st5 : MachineState, st5.pc = Host.addrOf (k + 4184) →
      SegsAt tot seg j d0 st5.data.dmem K →
      reg st5.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 K % 2 ^ 32) →
      (∀ r ∈ (Reg64.rax :: [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9]),
        reg st5.data r = reg st.data r) → st5.data.df = st.data.df →
      Eventually (step1 Host.exe) (ScanPcOut (k := k) tot seg K j st) st5 := by
    intro st5 hpc5 hs5 hrbp5 hk5 hdf5
    refine (scan_tot hp hpc5 ((hk5 .rax (by simp)).trans hrax)
      (hs5.mapped hP (le_refl K) (by omega) (Or.inl rfl)) hnA0 hrbp5).mono
      fun st6 ⟨hpc6, hax6, hk6, hdf6, hin6, hout6⟩ ↦ ⟨?_, hax6,
        fun r hr ↦ (hk6 r hr).trans (hk5 r (List.mem_cons_of_mem _ hr)), hdf6.trans hdf5, ?_⟩
    · rw [hpc6, (hk5 .rdx (by simp))]
    · intro p
      rw [hd0]
      exact hs5.eq_slotScan hP (fun p hp ↦ by rw [hin6 p hp, u32Byte_mod32 _ (by exact hp)]) hout6 p
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨hax1, hcx1, hbp1, h111, h101, hmem1, hk1⟩,
    ⟨hax2, hcx2, hbp2, h112, h142, h152, h122, hmem2, hk2⟩⟩ := sP_S
  have keepP : ∀ {S' : SState} {m : MachineData} {rs : List Reg64}, Match env S' m →
      keepsAll S' rs = true → ∀ r ∈ rs, reg m r = reg st.data r :=
    fun hm' hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
  -- The registers the pass keeps, at the loops' heads.
  have kept : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.reg .rax = some (.ptr 1 0) →
      S'.reg .rcx = some (.ptr 0 536) → S'.reg .rsp = some (.ptr 0 8) →
      keepsAll S' scanKeep = true →
      ∀ r ∈ (Reg64.rax :: [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9]), reg m r = reg st.data r := by
    intro S' m hm' hax hcx hsp' hk r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm'.regs .rax _ hax).trans ((ProverX64V3Clmul.Trace.add_ofInt_zero _).trans hrax.symm)
    · exact (hm'.regs .rcx _ hcx).trans ((renv_ptr 528).trans hrcx.symm)
    · exact keepP hm' hk .rdx (by simp [scanKeep])
    · exact keepP hm' hk .rsi (by simp [scanKeep])
    · exact keepP hm' hk .rdi (by simp [scanKeep])
    · exact (hm'.regs .rsp _ hsp').trans (renv_rsp hrsp).symm
    · exact keepP hm' hk .r8 (by simp [scanKeep])
    · exact keepP hm' hk .r9 (by simp [scanKeep])
  have hseg0 : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.mem = [] →
      SegsAt tot seg j d0 m.dmem 0 := fun hm' hmem ↦ by
    rw [hm'.dmem_eq_ro hwf hmem]
    show SegsAt tot seg j d0 st.data.dmem 0
    rw [hd0]
    exact segsAt_zero tot seg j d0
  have mem_of : ∀ {r : Reg64}, r ∈ (Reg64.rax :: [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9]) →
      r ∈ segKeepU ∧ r ∈ segKeep := fun {r} hr ↦ by
    revert hr; cases r <;> simp [segKeepU, segKeep]
  refine walk_then hp sP_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [c_lt] at hc1
    rw [c_rem] at hc2
    have := of_decide_eq_true hc1
    have := of_decide_eq_true hc2
    omega
  · rintro st1 ⟨hm1, ⟨hc1, hc2, -⟩, hpc1⟩
    rw [c_lt] at hc1
    rw [c_rem] at hc2
    have hge : ¬ K < 4 := of_decide_eq_false hc1
    have h40 : K % 4 = 0 := of_decide_eq_true hc2
    have hkp := kept hm1 hax1 hcx1 sP_rsp.1 hk1
    refine loopU hp hP hAddr (K / 4) 0 (by omega) (by omega) st1 hpc1 (hseg0 hm1 hmem1)
      ((hm1.regs .r11 _ h111).trans (hspv.trans hsp0.symm)) ((hm1.regs .rbp _ hbp1).trans htot)
      ((hm1.regs .r10 _ h101).trans ?_) ((hkp .r8 (by simp)).trans hr8) ((hkp .r9 (by simp)).trans hr9)
      fun st' h1 h2 h3 h4 h5 ↦ tail st' h5 h1 h2
        (fun r hr ↦ (h3 r (mem_of hr).1).trans (hkp r hr)) (h4.trans hm1.df)
    show BinOp.apply .add .W64 ((Sym.load 0 544 8).eval env)
      (BinOp.apply .mul .W64 (reg st.data .r10) (BitVec.ofNat 64 8)) = _
    rw [hspv, hr10]
    exact end_apply sp K
  · rintro st2 ⟨hm2, ⟨hc2, -⟩, hpc2⟩
    rw [c_rem] at hc2
    have hne : K % 4 ≠ 0 := of_decide_eq_false hc2
    have hkp := kept hm2 hax2 hcx2 sP_rsp.2 (by
      simp only [keepsAll, List.all_cons, Bool.and_eq_true] at hk2 ⊢; exact hk2.2)
    have hk10 : reg st2.data .r10 = reg st.data .r10 := keepP hm2 hk2 .r10 (by simp)
    refine loopR hp hP hK1 hAddr (K % 4) 0 (by omega) (Nat.mod_lt _ (by decide)) (by omega) st2 hpc2
      (hseg0 hm2 hmem2) ((hm2.regs .r11 _ h112).trans (hspv.trans hsp0.symm))
      ((hm2.regs .rbp _ hbp2).trans htot) ((hm2.regs .r12 _ h122).trans ?_)
      ((hkp .r8 (by simp)).trans hr8) ((hkp .r9 (by simp)).trans hr9) (hk10.trans hr10)
      ((hm2.regs .r14 _ h142).trans hspv) ((hm2.regs .r15 _ h152).trans hlast)
      fun st' h1 h2 h3 h4 h5 ↦ ?_
    · show BinOp.apply .shl .W32 (remK.eval env) (BitVec.ofNat 64 3) = _
      rw [hrem]
      exact shl3_apply (Nat.mod_lt _ (by decide))
    · rw [Nat.zero_add] at h1 h2
      have hk3 : ∀ r ∈ (Reg64.rax :: [Reg64.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9]),
          reg st'.data r = reg st.data r := fun r hr ↦ (h3 r (mem_of hr).2).trans (hkp r hr)
      have hdf3 : st'.data.df = st.data.df := h4.trans hm2.df
      rcases h5 with ⟨hlt, hpc'⟩ | ⟨hge, hpc', h11', h10'⟩
      · rw [Nat.mod_eq_of_lt hlt] at h1 h2
        exact tail st' hpc' h1 h2 hk3 hdf3
      · rw [Nat.zero_add] at h11'
        exact loopU hp hP hAddr (K / 4) (K % 4) (by omega) (by omega) st' hpc' h1 h11' h2 h10'
          ((hk3 .r8 (by simp)).trans hr8) ((hk3 .r9 (by simp)).trans hr9)
          fun st'' g1 g2 g3 g4 g5 ↦ tail st'' g5 g1 g2
            (fun r hr ↦ (g3 r (mem_of hr).1).trans (hk3 r hr)) (g4.trans hdf3)

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
