module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Drift
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `stack_offsets`: from the sort to the fold

`ri_step`, `rd_step`: after either sort, `calloc(8 n, 1)` (`calloc_pc`). `pc_step`: a null result
ends at `handle_error`; else the fold's head, no step done, the offsets' buffer all zeros.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wRi := run code (jumpTable code) cuts ri.i ri.S

sym_walk wRd := run code (jumpTable code) cuts rd.i rd.S

sym_walk wPc := run code (jumpTable code) cuts pc.i pc.S

/-- The edge from `pc` to `f`: no step done, the total `0`, the order's first word. -/
def σPF : List (Nat × Sym) := [(33, .lit 0), (34, .lit 0), (28, .var 26)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState}

/-- **A byte of a block the function allocated across a leaf** that writes the frame only. -/
theorem heap_kept (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 88))
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) {a : BitVec 64}
    (ha : σ0.own a ∨ Unm m0 a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl h
    obtain ⟨hmap, hno, -⟩ := frame_ok hpre hS h1 h2
    rcases ha with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap

/-- **A block's `usize`s across a leaf** that writes the frame only. -/
theorem heap_usizes (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 88))
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) {σ : RtState} {b : BitVec 64}
    {ns : List Nat} (hnb : NewBlk σ0 m0 σ st.data b (8 * ns.length))
    (h : UsizesAt st.data.dmem b ns) : UsizesAt st'.data.dmem b ns :=
  UsizesAt.of_eq h fun i hi => heap_kept hpre hS hA hrs0 hm hw hl (hnb.2.2 i hi).1

omit [Host] in
/-- The model's order has `n` indices. -/
theorem order_length (sizes : List Nat) : (offsetsOrder sizes).length = sizes.length := by
  simp [offsetsOrder]

/-- **After `insertion_sort_shift_left`**: `calloc(8 n, 1)`, to `pc`. -/
theorem ri_step (hp : Placed code k) (hcal : CallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) ri (PR rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pc (PPc rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, hnpos, σ1, hbuf, hord⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRi ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin wRi.S0 [(0, 0, 80)] = true := by decide +kernel
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
    rtAt_leaf hpre hS hA rfl hm hw (by decide) hbuf.1
  have hnb1 : NewBlk σ0 m0 σ1 st1.data (g 26) (8 * sizes.length) := hbuf.2.2.1.kept hk1
  have hord1 : UsizesAt st1.data.dmem (g 26) (offsetsOrder sizes) :=
    heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [order_length]; exact hbuf.2.2.1) hord
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (ri.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := ri.envAt k g st.data) (b := g 17) (n := 88) rfl, base17 hA]
    exact BitVec.add_zero _
  have hrdi : (reg st1.data .rdi).toNat = 8 * sizes.length := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 27) rfl]; exact h27
  have hrsi : (reg st1.data .rsi).toNat = 1 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.lit 1) rfl]; rfl
  have hscr : ∀ i < 8 * sizes.length, ¬scratch st1.data Sr (g 26 + BitVec.ofNat 64 i) :=
    fun i hi h => by
      obtain ⟨hm', ho⟩ := stack_ok hpre (callee_scratch hpre hSr hrsp h).2.2
      rcases (hnb1.2.2 i hi).1 with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
  have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hcal σ1) ⟨hPc, by rw [hrdi, hrsi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 32)]) (resM := []) (p := 10) (lim := [(0, 0, 80)])
    (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨hpost, hdf2⟩
  obtain ⟨σ2, hal, hz⟩ := hpost
  exact ⟨CallEff.of_rt hal.1 hk0 hrt1.2.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
        hrt1 hrsp (fun b n hb => by cases hb) (G := fun _ => False) (fun _ _ _ _ _ _ h => h)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 32)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    calloc_pc hrt1 hbuf.2.1 hnb1 hbuf.2.2.2.1 hbuf.2.2.2.2 hord1 h27 hnpos hrdi hrsi hk0
      hscr
      ⟨σ2, hal, hz⟩ hdf2 rfl⟩

/-- **After `driftsort_main`**: `calloc(8 n, 1)`, to `pc`. -/
theorem rd_step (hp : Placed code k) (hcal : CallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) rd (PR rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pc (PPc rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, hnpos, σ1, hbuf, hord⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin wRd.S0 [(0, 0, 80)] = true := by decide +kernel
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
    rtAt_leaf hpre hS hA rfl hm hw (by decide) hbuf.1
  have hnb1 : NewBlk σ0 m0 σ1 st1.data (g 26) (8 * sizes.length) := hbuf.2.2.1.kept hk1
  have hord1 : UsizesAt st1.data.dmem (g 26) (offsetsOrder sizes) :=
    heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [order_length]; exact hbuf.2.2.1) hord
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (rd.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := rd.envAt k g st.data) (b := g 17) (n := 88) rfl, base17 hA]
    exact BitVec.add_zero _
  have hrdi : (reg st1.data .rdi).toNat = 8 * sizes.length := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 27) rfl]; exact h27
  have hrsi : (reg st1.data .rsi).toNat = 1 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.lit 1) rfl]; rfl
  have hscr : ∀ i < 8 * sizes.length, ¬scratch st1.data Sr (g 26 + BitVec.ofNat 64 i) :=
    fun i hi h => by
      obtain ⟨hm', ho⟩ := stack_ok hpre (callee_scratch hpre hSr hrsp h).2.2
      rcases (hnb1.2.2 i hi).1 with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
  have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hcal σ1) ⟨hPc, by rw [hrdi, hrsi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 32)]) (resM := []) (p := 10) (lim := [(0, 0, 80)])
    (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨hpost, hdf2⟩
  obtain ⟨σ2, hal, hz⟩ := hpost
  exact ⟨CallEff.of_rt hal.1 hk0 hrt1.2.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
        hrt1 hrsp (fun b n hb => by cases hb) (G := fun _ => False) (fun _ _ _ _ _ _ h => h)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 32)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    calloc_pc hrt1 hbuf.2.1 hnb1 hbuf.2.2.2.1 hbuf.2.2.2.2 hord1 h27 hnpos hrdi hrsi hk0
      hscr
      ⟨σ2, hal, hz⟩ hdf2 rfl⟩

/-- **After `calloc`**: a null buffer ends at `handle_error`; else the fold's head, no step done. -/
theorem pc_step {Stp : MachineState → Prop} (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pc (PPc rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ0 sizes m0 st' ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h27, hnpos, hord, σ1, hrt, hnb, h0, h8, hcase⟩ := hA.p
  have hn8 := len8 hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPc ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hst _ (.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]
      show BitVec.ofNat 64 8 ≠ 0
      decide⟩))))
  · have hz : g 32 ≠ 0#64 := by
      have : (BinOp.apply .and .W64 (g 32) (g 32) == 0#64) = false := by
        simpa [SBool.eval, Sym.eval, eq64] using hc.1
      simpa [and64] using this
    obtain ⟨-, hlive, hnb32, h8', hz32⟩ := hcase.resolve_left fun h => hz h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hw : writesWithin wPc.S1 [] = true := by decide +kernel
    have hnb' : NewBlk σ0 m0 σ1 st'.data (g 26) (8 * sizes.length) := hnb.kept hk
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 26) 8 := by
      have := hnb'.sub (o := 0) (n' := 8) (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hrlen : (List.replicate sizes.length 0).length = sizes.length := List.length_replicate
    refine .done _ (.inr ⟨_, hA.nextF (k0 := 18) (B := f) hm hpc (σ := σPF) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, 0, hnpos, rfl, by show g 26 = g 26 + 0#64; simp,
        σ1, rtAt_leaf hpre hS hA rfl hm hw (by decide) hrt, hlive, hnb', hnb32.kept hk, h0, h8,
        hz, h8',
        heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [order_length]; exact hnb) hord,
        heap_usizes (ns := List.replicate sizes.length 0) hpre hS hA rfl hm hw (by decide) (by rw [hrlen]; exact hnb32) hz32, rfl⟩⟩)
    simp only [f, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := f.envAt k (gOf σPF (pc.envAt k g st.data)) st'.data) (b := g 26)
      (n := 8) rfl]
    show g 26 + 0#64 = g 26 + BitVec.ofInt 64 0
    rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
