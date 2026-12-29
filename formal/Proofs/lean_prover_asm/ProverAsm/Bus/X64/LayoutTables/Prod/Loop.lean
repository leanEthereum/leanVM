module

public import ProverAsm.Bus.X64.LayoutTables.Prod.Key
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Prod.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd

/-!
# `prod`: the loop

`gpow(n)` by squaring. At the head, an odd counter has `<E as Mul>::mul(64(%rsp), acc, base)`, which
returns to `mulR` (`head_step`), copied to the accumulator (`mulR_step`); then `E::square(64(%rsp), base)`
(`sqC_step`), copied to the base, and the counter shifted right: zero goes to `malloc(544)` with the
accumulator `gpow(n)`, anything else back to the head (`sqR_step`). Each turn halves the counter, so the
loop ends (`loop`), whatever the exponent.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Prod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutProd ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

sym_walk wHead := run code (jumpTable code) cuts head.i head.S

sym_walk wSqC := run code (jumpTable code) cuts sqC.i sqC.S

sym_walk wMulR := run code (jumpTable code) cuts mulR.i mulR.S

sym_walk wSqR := run code (jumpTable code) cuts sqR.i sqR.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The tables of the entry: `clmul`'s and `E::square`'s. -/
theorem tabs_left (hpre0 : ProdPre rt S σ0 m0) :
    Statement.TablesAt m0 S clmulRodata ∧
      ∀ t ∈ clmulRodata, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨fun t ht => (pre_tabs hpre0).1 t (List.mem_append_left _ ht),
    fun t ht => (pre_tabs hpre0).2 t (List.mem_append_left _ ht)⟩

theorem tabs_right (hpre0 : ProdPre rt S σ0 m0) :
    Statement.TablesAt m0 S squareRodata ∧
      ∀ t ∈ squareRodata, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨fun t ht => (pre_tabs hpre0).1 t (List.mem_append_right _ ht),
    fun t ht => (pre_tabs hpre0).2 t (List.mem_append_right _ ht)⟩

/-! ## The head -/

/-- **The loop's head**: an even counter goes to the square; an odd one multiplies the accumulator by
the base. -/
theorem head_step (hp : Placed code k) (hmul : EMulSpec Sr) (hSr : Sr + 144 ≤ S)
    (hpre0 : ProdPre rt S σ0 m0)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) head (PH rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqC (PSqC rt σ0 m0) g' st' (rtRel σ0.own) ∨
        At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) mulR (PM rt σ0 m0) g' st' (rtRel σ0.own)) ∧ ctr g' = ctr g) st :=
            by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 144 ≤ S := by omega
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hkey, hc0, hpow⟩ := hA.p
  have hstd0 : Std0 144 head = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  have hblk := rs1_blk (c := head) rfl hrt hl hnb (k := k) (d' := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an even counter: the square
    have hev : ctr g % 2 = 0 := (bit_test 29 hc.1).mp rfl
    refine .done _ ⟨_, .inl (hA.next (B := sqC) hm hpc (σ := []) (p := 6) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
        rtOk_leaf hC hA hstd hm (lim := []) (by decide +kernel) (by decide +kernel) hrt hblk,
        hl, hnb.kept (hm.kept_ro hA.wf)⟩, hkey, hc0, ?_⟩), rfl⟩
    have := hpow.step hc0
    simp only [show ¬ctr g % 2 = 1 by omega, ↓reduceIte] at this
    exact this
  · -- an odd counter: `<E as Mul>::mul(64(%rsp), acc, base)`
    have hodd : ctr g % 2 = 1 := by
      have : ¬ctr g % 2 = 0 := fun h => by
        have := (bit_test 29 hc.1).mpr h
        cases this
      omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hb0 := hstd.frame' (k := k) (d := st.data)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      exact (hstd.ptr 0).trans (BitVec.add_zero _)
    have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 72 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 72) rfl]
      exact hstd.ptr 72
    have hrsi : reg st1.data .rsi = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 8 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 8) rfl]
      exact hstd.ptr 8
    have hrdx : reg st1.data .rdx = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 40 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.ptr 0 40) rfl]
      exact hstd.ptr 40
    have hx : EsAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 8) [accOf g] :=
      esAt_known hA hm (r := 0) (o := 8) (a0 := 23) (a1 := 24) (a2 := 25) (by decide) (by decide)
        (by decide) hb0 (by decide) (by decide +kernel)
    have hy : EsAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 40) [baseOf g] :=
      esAt_known hA hm (r := 0) (o := 40) (a0 := 26) (a1 := 27) (a2 := 28) (by decide) (by decide)
        (by decide) hb0 (by decide) (by decide +kernel)
    have htab := callee_tables hC hSr hA (by decide) hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
      hrsp (tabs_left hpre0).1 (tabs_left hpre0).2 fun _ _ _ _ => not_inRegions_nil
    have hPc : EMulPre Sr (accOf g) (baseOf g) st1.data :=
      ⟨callee_stackOk_rt hC hSr hrsp hk0, htab, by rw [hrsi]; exact hx,
        by rw [hrdx]; exact hy, by rw [hrdi]; exact frame_mapped hA hstd hk1 (by decide),
        by rw [hrdi]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide),
        by rw [hrsi]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide),
        by rw [hrdx]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide)⟩
    refine Eventually.mono (At2.call hA hm hpc (hmul (accOf g) (baseOf g)) hPc rfl
      (σ := []) (res := []) (resM := [(0, 72, 35), (0, 80, 36), (0, 88, 37)]) (p := 6)
      (lim := [(0, 0, 8)]) (clim := [(0, 72, 96)]) (cp := []) (Rc := scratch st1.data Sr)
      (by decide +kernel) ?_) fun st2 h => ⟨_, .inr h, rfl⟩
    intro st2 ⟨hsv, hes, hso, hdf2⟩
    have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
      rtOk_leaf hC hA hstd hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) hrt hblk
    obtain ⟨heff, hrt2⟩ := ecall_eff hC hSr hstd hrsp (o := 72) (by decide) hrdi hrt1
      (rs1_ns (c := head) rfl hC hnb) hsv hso
    refine ⟨heff.toRel, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8]) (c := mulR)
        (g := gC [] [] [(0, 72, 35), (0, 80, 36), (0, 88, 37)] (head.envAt k g st.data) st2.data)
        (by decide) (frame0 (by decide +kernel) (by rw [← base17 hA]; rfl)),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(0, 72, 35), (0, 80, 36), (0, 88, 37)])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)),
      ⟨hdf2.trans ((df_leaf hm).trans hdf), hn0, h8, σ1, hrt2, hl, hnb.kept (hk1.trans hsv.2)⟩,
      hkey, hc0, ?_⟩
    have hw : ofWords (gC [] [] [(0, 72, 35), (0, 80, 36), (0, 88, 37)] (head.envAt k g st.data) st2.data 35)
        (gC [] [] [(0, 72, 35), (0, 80, 36), (0, 88, 37)] (head.envAt k g st.data) st2.data 36)
        (gC [] [] [(0, 72, 35), (0, 80, 36), (0, 88, 37)] (head.envAt k g st.data) st2.data 37) =
        accOf g * baseOf g := by
      show ofWords (word st2.data.dmem ((head.envAt k g st.data).base 0 + BitVec.ofNat 64 72))
        (word st2.data.dmem ((head.envAt k g st.data).base 0 + BitVec.ofNat 64 80))
        (word st2.data.dmem ((head.envAt k g st.data).base 0 + BitVec.ofNat 64 88)) = _
      rw [Env.base_eq hb0]
      rw [hrdi] at hes
      exact ofWords_of_esAt hes
    rw [hw]
    have := hpow.step hc0
    simp only [hodd, ↓reduceIte] at this
    exact this

/-! ## The square -/

/-- **`E::square(64(%rsp), base)`.** -/
theorem sqC_step (hp : Placed code k) (hsq : ESquareSpec Sr) (hSr : Sr + 144 ≤ S)
    (hpre0 : ProdPre rt S σ0 m0)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqC (PSqC rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqR (PSq rt σ0 m0) g' st' (rtRel σ0.own) ∧ ctr g' = ctr g) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 144 ≤ S := by omega
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hkey, hc0, hpow⟩ := hA.p
  have hstd0 : Std0 144 sqC = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  have hblk := rs1_blk (c := sqC) rfl hrt hl hnb (k := k) (d' := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSqC ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 72 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 72) rfl]
    exact hstd.ptr 72
  have hrsi : reg st1.data .rsi = rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 40 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 40) rfl]
    exact hstd.ptr 40
  have hy : EsAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 40) [baseOf g] :=
    esAt_known hA hm (r := 0) (o := 40) (a0 := 26) (a1 := 27) (a2 := 28) (by decide) (by decide)
      (by decide) hb0 (by decide) (by decide +kernel)
  have htab := callee_tables hC hSr hA (by decide) hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
    hrsp (tabs_right hpre0).1 (tabs_right hpre0).2 fun _ _ _ _ => not_inRegions_nil
  have hPc : ESquarePre Sr (baseOf g) st1.data :=
    ⟨callee_stackOk_rt hC hSr hrsp hk0, htab, by rw [hrsi]; exact hy,
      by rw [hrdi]; exact frame_mapped hA hstd hk1 (by decide),
      by rw [hrdi]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide),
      by rw [hrsi]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide),
      by rw [hrdi]; exact apartTables_frame hC (tabs_right hpre0).1 (by decide)⟩
  refine Eventually.mono (At2.call hA hm hpc (hsq (baseOf g)) hPc rfl
    (σ := []) (res := []) (resM := [(0, 72, 32), (0, 80, 33), (0, 88, 34)]) (p := 6)
    (lim := [(0, 0, 8)]) (clim := [(0, 72, 96)]) (cp := []) (Rc := scratch st1.data Sr)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, rfl⟩
  intro st2 ⟨hsv, hes, hso, hdf2⟩
  have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
    rtOk_leaf hC hA hstd hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) hrt hblk
  obtain ⟨heff, hrt2⟩ := ecall_eff hC hSr hstd hrsp (o := 72) (by decide) hrdi hrt1
    (rs1_ns (c := sqC) rfl hC hnb) hsv hso
  refine ⟨heff.toRel, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8, 40]) (c := sqR)
      (g := gC [] [] [(0, 72, 32), (0, 80, 33), (0, 88, 34)] (sqC.envAt k g st.data) st2.data)
      (by decide) (frame0 (by decide +kernel) (by rw [← base17 hA]; rfl)),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(0, 72, 32), (0, 80, 33), (0, 88, 34)])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)),
    ⟨hdf2.trans ((df_leaf hm).trans hdf), hn0, h8, σ1, hrt2, hl, hnb.kept (hk1.trans hsv.2)⟩,
    hkey, hc0, ?_⟩
  have hw : ofWords (gC [] [] [(0, 72, 32), (0, 80, 33), (0, 88, 34)] (sqC.envAt k g st.data) st2.data 32)
      (gC [] [] [(0, 72, 32), (0, 80, 33), (0, 88, 34)] (sqC.envAt k g st.data) st2.data 33)
      (gC [] [] [(0, 72, 32), (0, 80, 33), (0, 88, 34)] (sqC.envAt k g st.data) st2.data 34) =
      baseOf g * baseOf g := by
    show ofWords (word st2.data.dmem ((sqC.envAt k g st.data).base 0 + BitVec.ofNat 64 72))
      (word st2.data.dmem ((sqC.envAt k g st.data).base 0 + BitVec.ofNat 64 80))
      (word st2.data.dmem ((sqC.envAt k g st.data).base 0 + BitVec.ofNat 64 88)) = _
    rw [Env.base_eq hb0]
    rw [hrdi] at hes
    exact ofWords_of_esAt hes
  rw [hw]
  exact hpow

/-! ## After the product -/

/-- **The product copied to the accumulator.** -/
theorem mulR_step (hp : Placed code k) (hpre0 : ProdPre rt S σ0 m0) (hS : 144 ≤ S)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) mulR (PM rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqC (PSqC rt σ0 m0) g' st' (rtRel σ0.own) ∧ ctr g' = ctr g) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hkey, hc0, hpow⟩ := hA.p
  have hstd0 : Std0 144 mulR = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  have hblk := rs1_blk (c := mulR) rfl hrt hl hnb (k := k) (d' := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMulR ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact .done _ ⟨_, hA.next (B := sqC) hm hpc (σ := [(23, .var 35), (24, .var 36), (25, .var 37)])
    (p := 6) (lim := [(0, 8, 32)]) (by decide +kernel) (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
      rtOk_leaf hC hA hstd hm (lim := [(0, 8, 32)]) (by decide +kernel) (by decide +kernel) hrt hblk,
      hl, hnb.kept (hm.kept_ro hA.wf)⟩, hkey, hc0, hpow⟩, rfl⟩

/-! ## After the square -/

/-- **The square copied to the base, the counter shifted right**: zero goes to `malloc(544)` with the
accumulator `gpow(n)`, anything else back to the head with half the counter. -/
theorem sqR_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 144 ≤ S)
    (hpre0 : ProdPre rt S σ0 m0)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqR (PSq rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) head (PH rt σ0 m0) g' st' (rtRel σ0.own) ∧
          ctr g' = ctr g / 2) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 144 ≤ S := by omega
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hkey, hc0, hpow⟩ := hA.p
  have hstd0 : Std0 144 sqR = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  have hblk := rs1_blk (c := sqR) rfl hrt hl hnb (k := k) (d' := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSqR ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the counter ends: `malloc(544)`
    have hz : ctr g / 2 = 0 := (shr_test 29 hc.1).mp rfl
    rw [hz] at hpow
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      exact (hstd.ptr 0).trans (BitVec.add_zero _)
    have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
      rtOk_leaf hC hA hstd hm (lim := [(0, 0, 64)]) (by decide +kernel) (by decide +kernel) hrt hblk
    have hPc := callee_rtPre_rt hC hSr hrsp hk0 hrt1
    have hpos : 0 < (reg st1.data .rdi).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; show 0 < 544; decide
    refine Eventually.mono (At2.call hA hm hpc (hmal σ1) ⟨hPc, hpos, (df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := [(.rax, 22)]) (resM := []) (p := 6) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inl ⟨_, h⟩
    intro st2 ⟨⟨σ2, hal⟩, hdf2⟩
    have hpost := hal.1
    obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd hk1 hrsp hrt1 (fun r hr b n hb i hi =>
      ⟨(hblk r hr b n hb).2.2 i hi, rs1_ns (c := sqR) rfl hC hnb r hr b n hb i hi⟩) hpost hal.2.2
    have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
      rcases hpost.owns a h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 22)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)),
      hdf2, hn0, h8, hkey, hpow.done, σ2, hrt2, (hnb.kept hk1).step_rt hpost.keep hown2 fun i hi => (hnb.2.2 i hi).2,
          ?_⟩
    have h22 : gC [] [(.rax, 22)] [] (sqR.envAt k g st.data) st2.data 22 = reg st2.data .rax := rfl
    have h21 : gC [] [(.rax, 22)] [] (sqR.envAt k g st.data) st2.data 21 = g 21 := rfl
    rw [h22, h21]
    have hrdi : (reg st1.data .rdi).toNat = 544 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; rfl
    rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
    · exact .inl ⟨h0, by rw [hl2, hl]⟩
    · rw [hrdi] at hl2 hH hal8
      exact .inr ⟨h0, by rw [hl2, hl], newBlk_of_handed_rt hk0 hrt1.2 hH, hal8 3 (by decide) (by decide)⟩
  · -- the counter goes on: the head
    have hnz : ctr g / 2 ≠ 0 := fun h => by
      have := (shr_test 29 hc.1).mpr h
      cases this
    have hctr : ctr (gOf [(26, .var 32), (27, .var 33), (28, .var 34), (29, .bin .shr .W64 (.var 29) (.lit 1))]
        (sqR.envAt k g st.data)) = ctr g / 2 := shr_toNat (g 29)
    refine .done _ (.inr ⟨_, hA.next (B := head) hm hpc
      (σ := [(26, .var 32), (27, .var 33), (28, .var 34), (29, .bin .shr .W64 (.var 29) (.lit 1))]) (p := 6)
      (lim := [(0, 40, 64)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
        rtOk_leaf hC hA hstd hm (lim := [(0, 40, 64)]) (by decide +kernel) (by decide +kernel) hrt hblk,
        hl, hnb.kept (hm.kept_ro hA.wf)⟩, hkey, by rw [hctr]; exact hnz, by rw [hctr]; exact hpow⟩, hctr⟩)

/-! ## The loop ends -/

/-- **The loop ends at `malloc(544)`**: each turn halves the counter. -/
theorem loop (hp : Placed code k) (hmal : MallocSpec rt Sr) (hmul : EMulSpec Sr) (hsq : ESquareSpec Sr)
    (hSr : Sr + 144 ≤ S) (hpre0 : ProdPre rt S σ0 m0) (c : Nat) :
    ∀ g st, At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) head (PH rt σ0 m0) g st (rtRel σ0.own) → ctr g = c →
      Eventually (step1 Host.exe)
        (fun st' => ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st' (rtRel σ0.own)) st :=
            by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro g st hA hc
  have hS : 144 ≤ S := by omega
  -- the square, then the head again or the end
  have turn : ∀ g st, ctr g = c → At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) sqC (PSqC rt σ0 m0) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe)
        (fun st' => ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st' (rtRel σ0.own)) st :=
    fun g2 st2 hc2 hA2 =>
      Eventually.bind (sqC_step hp hsq hSr hpre0 hA2) fun st3 ⟨g3, hA3, hc3⟩ =>
        Eventually.bind (sqR_step hp hmal hSr hpre0 hA3) fun st4 h4 => by
          rcases h4 with h4 | ⟨g4, hA4, hc4⟩
          · exact .done _ h4
          · have h0 : ctr g3 ≠ 0 := hA3.p.2.2.1
            exact ih (ctr g4) (by omega) g4 st4 hA4 rfl
  refine Eventually.bind (head_step hp hmul hSr hpre0 hA) fun st1 ⟨g1, h1, hc1⟩ => ?_
  rcases h1 with hA1 | hA1
  · exact turn g1 st1 (hc1.trans hc) hA1
  · exact Eventually.bind (mulR_step hp hpre0 hS hA1) fun st2 ⟨g2, hA2, hc2⟩ => turn g2 st2 (by omega) hA2

end

end

end ProverAsm.Bus.X64.LayoutTables.Prod
