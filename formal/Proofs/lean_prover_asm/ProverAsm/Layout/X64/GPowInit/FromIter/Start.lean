module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Calls
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.GPowInit.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter

/-!
# `spec_from_iter`: the first product and the block

From `a`, `clmul(x, s)` (`a_step`) to `c1`; from there `malloc(32)` (`c1_step`) to `pm`; there (`pm_step`) a null
block ends at `raw_vec::handle_error`, a stop entry, else the block is `blk`'s born region.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base base17)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPost)
open NativeRustcVm.Field (clmul)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

sym_walk wA := run code (jumpTable code) cuts a.i a.S

sym_walk wC1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The frame, the result and `s`**, regions 0 to 2 of a cut from `a` on. -/
theorem rs3_ok (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st) (h0 : c.rs[0]? = some (17, 104))
    (h1 : c.rs[1]? = some (5, 24)) (h2 : c.rs[2]? = some (19, 8)) (h19 : g 19 = ps) {r : Nat} (hr : r < 3)
    {b : BitVec 64} {nn : Nat} (hb : (c.regions g)[r]? = some (b, nn)) :
    ∀ i < nn, Fr m0 (b + BitVec.ofNat 64 i) ∨ Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  rw [Cut.regions_get] at hb
  match r, hr with
  | 0, _ =>
    rw [h0] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    intro i hi
    refine .inl ?_
    unfold Fr
    rw [base17 hA, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    omega
  | 1, _ =>
    rw [h1] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    exact fun i hi => .inr (ProverAsm.Bus.X64.Coarsen.res_mine hB hi)
  | 2, _ =>
    rw [h2] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h19]
    exact fun i hi => .inr (s_mine hpre hi)

/-- A byte of the frame or one the function only reads: data memory at the entry, none of the runtime's. -/
theorem ent_of (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {a : BitVec 64} (h : Fr m0 a ∨ Mine σ0 S m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  h.elim (fun h => ⟨(ProverAsm.Bus.X64.Coarsen.frame_ok hB hS h.1 h.2).1,
    (ProverAsm.Bus.X64.Coarsen.frame_ok hB hS h.1 h.2).2.1⟩) fun h => ⟨h.1, h.2.1⟩

/-- `malloc`'s GOT slot's base ghost, at a cut that places it as region 3. -/
theorem got18 (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs : c.rs[3]? = some (18, 8))
    (hl : c.S.labels.lookup (gotLabel "malloc") = some 3) : g 18 = gotAddr "malloc" := by
  have hb : (c.envAt k g st.data).regions[3]? = some (g 18, 8) := by
    show (c.regions g)[3]? = _; rw [Cut.regions_get, hrs]; rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels _ _ hl

/-- `s`'s word, as a cut's walk loads it from region 2. -/
theorem load_s (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hd : ProverAsm.Bus.X64.Coarsen.DirtyOk c = true)
    (h2 : c.rs[2]? = some (19, 8)) (h19 : g 19 = ps) : (c.envAt k g st.data).load 2 0 8 = W s := by
  have hb2 : (c.envAt k g st.data).regions[2]? = some (ps, 8) := by
    show (c.regions g)[2]? = _; rw [Cut.regions_get, h2]; simp [h19]
  have hs := KsAt.usize hpre.2.2.2.2.2.2.2.2.1
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hb2 (v := (W s).toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [show ps + BitVec.ofNat 64 0 = ps by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]]
  exact ProverAsm.Bus.X64.UsizeAt.of_eq hs fun i hi =>
    ProverAsm.Bus.X64.Coarsen.mine_kept hpre.base hS hA hd (s_mine hpre hi)

/-! ## `clmul(x, s)` -/

/-- The edge from `a` to `c1`: `s`'s word. -/
def σA : List (Nat × Sym) := [(22, .load 2 0 8)]

/-- **From `a`**: `clmul(x, s)`, at `c1`. -/
theorem a_step (hp : Placed code k) (hc : ClmulSpec Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) a (PA rt σ0 x ps n m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c1 (PC1 rt σ0 x s ps n m0) g' st') st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨hh, hdf, hrt, h19, h20, h21⟩ := hA.p
  have hls := load_s hpre hS hA (by decide +kernel) rfl h19
  have hreg : RegsOk σ0 S m0 a g := fun r b nn hb => by
    rcases (show r < 3 ∨ r = 3 ∨ 3 < r by omega) with hr | rfl | hr
    · exact fun i hi => (rs3_ok hpre hS hA rfl rfl rfl h19 hr hb i hi).imp_right .inl
    · rw [Cut.regions_get] at hb
      simp only [a, rs4, rs3, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [got18 hA rfl rfl]
      exact fun i hi => .inr (.inl (ProverAsm.Bus.X64.Coarsen.got_mine hB (by decide) hi).1)
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [a, rs4, rs3]; omega)] at hb
      cases hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc', hpc⟩ => ?_, trivial⟩
  have hb0 : (a.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (a.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, base17 hA]; exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = W x := (hm.regs .rdi (.var 20) rfl).trans h20
  have hrsi : reg st1.data .rsi = W s := (hm.regs .rsi (.load 2 0 8) rfl).trans hls
  have hrt1 := ProverAsm.Bus.X64.Coarsen.rtAt_leaf (lim := [(0, 0, 96)]) hB hS hA rfl rfl hm (by decide +kernel)
    (by decide +kernel) hrt
  refine Eventually.mono (clmul_step hc hpre hSc hA (by decide +kernel) hreg hm hpc hrsp rfl (σ := σA) (res := [(.rax, 23), (.rdx, 24)])
    (p := 4) (lim := [(0, 0, 96)]) (by decide +kernel) (by decide +kernel) (fun _ _ => fresh2_none (by decide))
    rfl rfl (fun d a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 23), (.rdx, 24)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) fun h => .inr (.inl h)) fun st2 hq hhq => ?_) fun st2 h => ⟨_, h⟩
  refine ⟨⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hhq, hq.2.2.2.2.trans ((hm.df).trans hdf),
    rtAt_scratch hB hSc hrsp hrt1 hq.2.2.2.1 hq.1.2, h19, h20, h21⟩, hls, ?_, ?_⟩
  · show reg st2.data .rax = _
    rw [hq.2.1, hrdi, hrsi]
  · show reg st2.data .rdx = _
    rw [hq.2.2.1, hrdi, hrsi]

/-! ## `malloc(32)` -/

/-- **From `c1`**: `malloc(32)`, at `pm`. -/
theorem c1_step (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c1 (PC1 rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 x s ps n m0) g' st') st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨⟨hh, hdf, hrt, hinp⟩, hpr⟩ := hA.p
  have hfm : ∀ (r : Nat) (b : BitVec 64) (nn : Nat), (c1.regions g)[r]? = some (b, nn) → ∀ i < nn,
      Fr m0 (b + BitVec.ofNat 64 i) ∨ Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun r b nn hb => by
    rcases (show r < 3 ∨ r = 3 ∨ 3 < r by omega) with hr | rfl | hr
    · exact rs3_ok hpre hS hA rfl rfl rfl hinp.1 hr hb
    · rw [Cut.regions_get] at hb
      simp only [c1, rs4, rs3, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [got18 hA rfl rfl]
      exact fun i hi => .inr (ProverAsm.Bus.X64.Coarsen.got_mine hB (by decide) hi).1
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [c1, rs4, rs3]; omega)] at hb
      cases hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc', hpc⟩ => ?_, trivial⟩
  have hb0 : (c1.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (c1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, base17 hA]; exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 32 := hm.regs .rdi (.lit 32) rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrt1 := ProverAsm.Bus.X64.Coarsen.rtAt_leaf (lim := [(0, 0, 96)]) hB hS hA rfl rfl hm (by decide +kernel)
    (by decide +kernel) hrt
  have hPc := ProverAsm.Bus.X64.Coarsen.callee_rtPre hB hSc hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; decide, (hm.df).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 25)]) (resM := []) (p := 3) (lim := [(0, 0, 96)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => .inl (.inl h))
      (fun a h => .inl (ProverAsm.Bus.X64.Coarsen.callee_out hB hSc hrsp h)) (fun a h => h.elim)
      (fun r b nn hr i hi => hk1 _ (hA.wf.mapped r b nn hr i hi)) (fun r b nn hr i hi h => ?_),
    (fun c hc => absurd hc List.not_mem_nil), fresh2_none (by decide),
    (fun q hq => absurd hq List.not_mem_nil), (fun q hq => absurd hq List.not_mem_nil),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 25)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  · -- the callee's footprint misses `c1`'s regions
    have hb := hfm r b nn hr i hi
    rcases h with h | h | h
    · exact (ent_of hB hS hb).2 h
    · exact not_scratch hB hSc hrsp (hb.imp_right .inl) h
    · exact h
  · -- after the call
    have e : ∀ j, j ≠ 25 → gC [] [(.rax, 25)] [] (c1.envAt k g st.data) st2.data j = g j := fun j hj => by
      unfold gC
      rw [List.find?_eq_none.mpr (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp only [beq_iff_eq]
        exact fun h => hj h.symm)]
      rfl
    refine ⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hal.2.2, hdf2,
      ⟨(e 19 (by decide)).trans hinp.1, (e 20 (by decide)).trans hinp.2.1,
        by rw [e 21 (by decide)]; exact hinp.2.2⟩,
      ⟨(e 22 (by decide)).trans hpr.1, (e 23 (by decide)).trans hpr.2.1, (e 24 (by decide)).trans hpr.2.2⟩,
      σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a h with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk0 h)
      · exact h.elim
    · show reg st2.data .rax = 0 ∧ _ ∨ reg st2.data .rax ≠ 0 ∧ _
      rcases hal.2.1 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
      · exact .inl ⟨h0, hl⟩
      · have h32 : (reg st1.data .rdi).toNat = 32 := by rw [hrdi]; rfl
        rw [h32] at hl hH
        refine .inr ⟨h0, hl, hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk0 h)
        · exact h.elim

/-- **After `malloc`**: a null block ends at `handle_error`; a block is `blk`'s born region. -/
theorem pm_step (hp : Placed code k) (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) blk (PBlk rt σ0 x s ps n m0) g' st') st := by
  have hB := hpre.base
  obtain ⟨hh, hdf, hinp, hpr, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have hc1 : (BinOp.apply .and .W64 (g 25) (g 25) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars] using this
    have h0 : g 25 ≠ 0#64 := by simpa [ProverAsm.Bus.X64.Coarsen.and64] using hc1
    obtain ⟨-, hl, hnb⟩ := hcase.resolve_left fun h => h0 h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := blk) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel)
      (ProverAsm.Bus.X64.Coarsen.fresh_newBlk (B := blk) rfl (by decide) (by decide) rfl hnb'
        fun r2 hr2 b2 n2 hb2 => ⟨?_, fun i hi => ent_of hB hS (rs3_ok hpre hS hA rfl rfl rfl hinp.1 hr2 (by
          rw [Cut.regions_get] at hb2 ⊢
          match r2, hr2 with
          | 0, _ | 1, _ | 2, _ => exact hb2) i hi)⟩)
      (fun q hq => absurd hq List.not_mem_nil) (fun q hq => absurd hq List.not_mem_nil)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hh.trans (hole_walk hm hA.wf rfl), (hm.df).trans hdf, hinp, hpr, σ1,
        ProverAsm.Bus.X64.Coarsen.rtAt_leaf (lim := []) hB hS hA rfl rfl hm (by decide +kernel) (by decide +kernel)
          hrt, hl, hnb'⟩⟩)
    rw [Cut.regions_get] at hb2
    match r2, hr2 with
    | 0, _ => simp only [blk, rs3, List.cons_append, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb2; omega
    | 1, _ => simp only [blk, rs3, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2; omega
    | 2, _ => simp only [blk, rs3, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2; omega

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
