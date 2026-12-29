module

public import ProverAsm.Bus.X64.LayoutTables.Col.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `col`: the key's buffer and the value

After `malloc(8)` a null block ends at `handle_alloc_error`, a stop entry; a block is the key's
buffer (`post1_step`). The buffer gets the index and the value `gpow(exponent)` is made at `0(%rsp)`:
`E::ONE` for the exponent `0`, `E::ONE * E::GEN` by `<E as Mul>::mul` for `1` (`blk1_step`). Then
`malloc(544)` for the leaf (`pow_step`), whose null result ends at `handle_alloc_error`
(`post2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutCol ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

sym_walk wPost1 := run code (jumpTable code) cuts post1.i post1.S

sym_walk wBlk1 := run code (jumpTable code) cuts blk1.i blk1.S

sym_walk wPow := run code (jumpTable code) cuts pow.i pow.S

sym_walk wPost2 := run code (jumpTable code) cuts post2.i post2.S


/-- At `blk1`: the key's buffer of 8 bytes at ghost 21, the new live block. -/
def PB1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧
    σ1.live = (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 8

/-- At `pow`: `blk1`'s, and the value's words (ghosts 23, 24, 25) `gpow(exponent)`. -/
def PPow [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB1 rt σ0 m0 g d ∧ ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat

/-- After the second `malloc`: the runtime at some `σ2`, the key's buffer, and RAX (ghost 22) null
with the live blocks as they were, or the new live block of 544 bytes. -/
def P2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
    ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat ∧
    ∃ σ2, RtOk rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 8 ∧
      ((g 22 = 0 ∧ σ2.live = (g 21, 8) :: σ0.live) ∨
        (g 22 ≠ 0 ∧ σ2.live = (g 22, 544) :: (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
          (g 22).toNat % 8 = 0))

/-- At `blk2`: the key's buffer and the leaf, the new live blocks. -/
def PB2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ (g 22).toNat % 8 = 0 ∧
    ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat ∧
    ∃ σ2, RtOk rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 8 ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
      σ2.live = (g 22, 544) :: (g 21, 8) :: σ0.live

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-! ## After `malloc(8)` -/

/-- **After `malloc(8)`**: a null block ends at `handle_alloc_error`; a block is the key's buffer. -/
theorem post1_step (hp : Placed code k) (hpre0 : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post1 (P1 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) blk1 (PB1 rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, σ1, hrt, hcase⟩ := hA.p
  have hstd0 : Std0 64 post1 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 21 ≠ 0 := fun h => by
      have := (zero_test (.var 21) hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := blk1) hm hpc (σ := []) (p := 5) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8]) (by decide) (frame0 (by decide +kernel) (base17 hA)))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h0, h8, σ1, hrt.frame0 (R := fun _ => False)
        (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ _ _ h => h), hl, hnb'⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 21) (n := 8) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 5 := by
        have := regions_lt (B := blk1.toCut) hb2
        have : blk1.rs.length = 6 := rfl
        omega
      have hb2' : (post1.envAt k g st.data).regions[r2]? = some (b2, n2) := by
        rw [← region_same (c := post1) (c' := blk1) (d' := st'.data) hstd0 (by decide +kernel) hr2]
        exact hb2
      obtain ⟨hn2, he2⟩ := reg0_ok hC hstd hr2 hb2'
      exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The value -/

omit [Host] in
/-- `E::ONE * E::GEN` is `gpow(1)`. -/
theorem one_mul_gen : eNew 1 0 0 * eGen = gpowRs 1 := by decide

/-- **The key's buffer gets the index; the value is `gpow(exponent)`**: `E::ONE` for the exponent
`0`, `<E as Mul>::mul(&mut value, &E::ONE, &E::GEN)` for `1`. -/
theorem blk1_step (hp : Placed code k) (hmul : EMulSpec Sr) (hSr : Sr + 64 ≤ S)
    (hpre0 : ColPre rt S σ0 m0)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) blk1 (PB1 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) pow (PPow rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 64 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨-, -, -, -, -, -, -, hone, hgen⟩ := pre_parts hT
  have hrdx : (reg m0 .rdx).toNat ≤ 1 := hpre0.2.2.2.2.1
  obtain ⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩ := hA.p
  have hstd0 : Std0 64 blk1 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  obtain ⟨h17, h5, h18, h19, h20⟩ := base0 hA hstd0
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  set E0 := blk1.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (g 21, 8) := rfl
  -- the leaf writes the frame and the key's buffer
  have hblk : ∀ r, 5 ≤ r → ∀ b n, E0.regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) :=
    fun r hr b n hb => by
      have hr6 : r < 6 := by
        have := regions_lt (B := blk1.toCut) (g' := g) hb
        have : blk1.rs.length = 6 := rfl
        omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact blk_ok hrt (by norm_num) (by rw [hl]; exact List.mem_cons_self ..) hnb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk1 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the exponent `0`: `E::ONE`
    have hz : (reg m0 .rdx).toNat = 0 := by
      have : g 3 = 0 := (zero_test (.var 3) hc.1).mp rfl
      rw [h3] at this
      rw [this]; rfl
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ ⟨_, hA.next (B := pow) hm hpc (σ := [(23, .lit 1), (24, .lit 0), (25, .lit 0)]) (p := 6)
      (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
        rtOk_leaf hC hA hstd hm (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel)
          (by decide +kernel) hrt hblk,
        hl, hnb.kept hk⟩, by rw [hz]; exact one_eq_gpow0⟩⟩
  · -- the exponent `1`: `E::ONE * E::GEN`
    have hz : (reg m0 .rdx).toNat = 1 := by
      have h0 : g 3 ≠ 0 := fun h => by
        have := (zero_test (.var 3) hc.1).mpr h
        cases this
      rw [h3] at h0
      have : (reg m0 .rdx).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hb0 : E0.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) := hstd.frame'
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 8 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
      show E0.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]; rfl
    have hrsi : reg st1.data .rsi = oneAddr := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.label oneLabel) rfl]; rfl
    have hrdx' : reg st1.data .rdx = genAddr := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.label genLabel) rfl]; rfl
    have hb3 : E0.regions[3]? = some (oneAddr, 24) := by
      rw [region_get hstd0 (by decide), ← h19]; rfl
    have hb4 : E0.regions[4]? = some (genAddr, 24) := by
      rw [region_get hstd0 (by decide), ← h20]; rfl
    -- the operands
    have hx : EsAt st1.data.dmem oneAddr [eNew 1 0 0] := by
      refine esAt_const (v := 1) (one_bytes) hone.2.1.1 fun j hj i hi => ?_
      match j, hj with
      | 0, _ =>
        exact known_byte hA hm (w := ⟨3, 0, 8, .lit 1⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | 1, _ =>
        exact known_byte hA hm (w := ⟨3, 8, 8, .lit 0⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | 2, _ =>
        exact known_byte hA hm (w := ⟨3, 16, 8, .lit 0⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | _ + 3, h => exact absurd h (by omega)
    have hy : EsAt st1.data.dmem genAddr [eGen] := by
      refine esAt_const (v := 2) (gen_bytes) hgen.2.1.1 fun j hj i hi => ?_
      match j, hj with
      | 0, _ =>
        exact known_byte hA hm (w := ⟨4, 0, 8, .lit 2⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | 1, _ =>
        exact known_byte hA hm (w := ⟨4, 8, 8, .lit 0⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | 2, _ =>
        exact known_byte hA hm (w := ⟨4, 16, 8, .lit 0⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | _ + 3, h => exact absurd h (by omega)
    -- the callee's stack
    have hoffc : ∀ {a : BitVec 64}, OffStack m0 S a 24 → OffStack st1.data Sr a 24 := fun ⟨hnw, hap⟩ => by
      refine ⟨hnw, ?_⟩
      unfold Apart at hap ⊢
      rw [rsp_sub hS0] at hap
      rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
      omega
    have hro := pre_clmul hpre0
    have htab := callee_tables hC hSr hA (by decide) hm (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel)
      (by decide) hrsp hro.1 hro.2 fun _ _ _ _ => not_inRegions_nil
    have hPc : EMulPre Sr (eNew 1 0 0) eGen st1.data :=
      ⟨callee_stackOk_rt hC hSr hrsp hk0, htab, by rw [hrsi]; exact hx, by rw [hrdx']; exact hy,
        by rw [hrdi]; exact frame_mapped hA hstd hk1 (by decide),
        by rw [hrdi]; exact frame_offStack hC hSr hrsp (by decide) (by decide) (by decide),
        by rw [hrsi]; exact hoffc hone.2.1, by rw [hrdx']; exact hoffc hgen.2.1⟩
    refine Eventually.mono (At2.call hA hm hpc (hmul (eNew 1 0 0) eGen) hPc rfl
      (σ := []) (res := []) (resM := [(0, 8, 23), (0, 16, 24), (0, 24, 25)]) (p := 6)
      (lim := [(0, 0, 32), (5, 0, 8)]) (clim := [(0, 8, 32)]) (cp := [])
      (Rc := scratch st1.data Sr) (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨hsv, hes, hso, hdf2⟩
    have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
      rtOk_leaf hC hA hstd hm (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel)
        (by decide +kernel) hrt hblk
    obtain ⟨heff, hrt2⟩ := ecall_eff hC hSr hstd hrsp (o := 8) (by decide) hrdi hrt1
      (fun r hr b n hb i hi => by
        have hr6 : r < 6 := by
          have := regions_lt (B := blk1.toCut) (g' := g) hb
          have : blk1.rs.length = 6 := rfl
          omega
        obtain rfl : r = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact newBlk_not_stack hC hnb hi) hsv hso
    refine ⟨heff.toRel, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(0, 8, 23), (0, 16, 24), (0, 24, 25)])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)),
      ⟨hdf2.trans ((df_leaf hm).trans hdf), hn0, h8, σ1, hrt2, hl, hnb.kept (hk1.trans hsv.2)⟩, ?_⟩
    -- the value: `E::ONE * E::GEN`
    show ofWords (word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 8))
      (word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 16))
      (word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 24)) = _
    rw [Env.base_eq hb0, hz, ← one_mul_gen]
    rw [hrdi] at hes
    exact ofWords_of_esAt hes

/-! ## `malloc(544)` -/

/-- **From the value to `post2`**: `malloc(544)` through the GOT. -/
theorem pow_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre0 : ColPre rt S σ0 m0)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) pow (PPow rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hval⟩ := hA.p
  have hstd0 : Std0 64 pow = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  set E0 := pow.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (g 21, 8) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPow ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (hstd.frame')]
    exact BitVec.add_zero _
  have hblk : ∀ r, 5 ≤ r → ∀ b n, E0.regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) :=
    fun r hr b n hb => by
      have hr6 : r < 6 := by
        have := regions_lt (B := pow.toCut) (g' := g) hb
        have : pow.rs.length = 6 := rfl
        omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact blk_ok hrt (by norm_num) (by rw [hl]; exact List.mem_cons_self ..) hnb
  have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
    rtOk_leaf hC hA hstd hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) hrt hblk
  have hPc := callee_rtPre_rt hC hSr hrsp hk0 hrt1
  have hpos : 0 < (reg st1.data .rdi).toNat := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; show 0 < 544; decide
  refine Eventually.mono (At2.call hA hm hpc (hmal σ1) ⟨hPc, hpos, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 22)]) (resM := []) (p := 6) (lim := [(0, 0, 8)])
    (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hal⟩, hdf2⟩
  have hpost := hal.1
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.owns a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hnb2 : NewBlk σ0 m0 σ2 st2.data (g 21) 8 := (hnb.kept hk1).step_rt hpost.keep hown2
    fun i hi => (hnb.2.2 i hi).2
  obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd hk1 hrsp hrt1 (fun r hr b n hb i hi => by
    have hr6 : r < 6 := by
      have := regions_lt (B := pow.toCut) (g' := g) hb
      have : pow.rs.length = 6 := rfl
      omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(hnb.2.2 i hi).2, newBlk_not_stack hC hnb hi⟩) hpost hal.2.2
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 22)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    (hdf2 : st2.data.df = false), hn0, h8, hval, σ2, hrt2, hnb2, ?_⟩
  have h22 : gC [] [(.rax, 22)] [] E0 st2.data 22 = reg st2.data .rax := rfl
  have h21 : gC [] [(.rax, 22)] [] E0 st2.data 21 = g 21 := rfl
  rw [h22, h21]
  have hrdi : (reg st1.data .rdi).toNat = 544 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; rfl
  rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · exact .inl ⟨h0, by rw [hl2, hl]⟩
  · rw [hrdi] at hl2 hH hal8
    exact .inr ⟨h0, by rw [hl2, hl], newBlk_of_handed_rt hk0 hrt1.2 hH, hal8 3 (by decide) (by decide)⟩

/-- **After `malloc(544)`**: a null block ends at `handle_alloc_error`; a block is the leaf. -/
theorem post2_step (hp : Placed code k) (hpre0 : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) blk2 (PB2 rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, hn0, h8, hval, σ2, hrt, hnb1, hcase⟩ := hA.p
  have hstd0 : Std0 64 post2 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 22 ≠ 0 := fun h => by
      have := (zero_test (.var 22) hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8'⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    have hb5 : (blk2.regions (gOf [] (post2.envAt k g st.data)))[5]? = some (g 21, 8) := rfl
    refine .done _ (.inr ⟨_, hA.next (B := blk2) hm hpc (σ := []) (p := 6) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8]) (by decide) (frame0 (by decide +kernel) (base17 hA)))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hn0, h8, h8', hval, σ2, hrt.frame0 (R := fun _ => False)
        (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ _ _ h => h), hnb1.kept hk, hnb',
          hl⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 22) (n := 544) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 6 := by
        have := regions_lt (B := blk2.toCut) hb2
        have : blk2.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r2 5 with h5 | h5
      · have hb2' : (post2.envAt k g st.data).regions[r2]? = some (b2, n2) := by
          rw [← region_same (c := post2) (c' := blk2) (d' := st'.data) hstd0 (by decide +kernel) h5]
          exact hb2
        obtain ⟨hn2, he2⟩ := reg0_ok hC hstd h5 hb2'
        exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
      · obtain rfl : r2 = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        have hd := hrt.1.2.1.2.1
        unfold LiveDisjoint at hd
        rw [hl, List.pairwise_cons] at hd
        exact hd.1 _ (List.mem_cons_self ..)
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Col
