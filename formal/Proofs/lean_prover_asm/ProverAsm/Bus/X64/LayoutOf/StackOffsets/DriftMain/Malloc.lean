module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Entry
import Elf.X64.Sym.Cfg.RtPost

/-!
# `driftsort_main`: the scratch's block

Every cut after the entry has the entry's three regions (`cut_regions`), whose bytes a callee's
footprint misses (`call_apart`). `ma_step`: `malloc` of `8 rN n` bytes, to `pm`. `pm_step`: a null
result stops (`handle_error`), else to `ds` with the block as the scratch.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (and64 eq64)
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

sym_walk wMa := run code (jumpTable code) cuts ma.i ma.S
sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes xs : List Nat}
  {sp c : BitVec 64} {m0 : MachineData} {cc : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's regions**: the frame and the GOT slots. -/
theorem cut_regions (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hrs : cc.rs = rs0)
    (hl : cc.labels = labels0) {d : MachineData} :
    (cc.envAt k g d).regions =
      [(rspOf m0 - BitVec.ofNat 64 4160, 4168), (gotAddr "malloc", 8), (gotAddr "free", 8)] := by
  have hb1 : (cc.envAt k g st.data).regions[1]? = some (g 18, 8) := by
    show (cc.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have hb2 : (cc.envAt k g st.data).regions[2]? = some (g 19, 8) := by
    show (cc.regions g)[2]? = _; rw [Cut.regions_get, hrs]; rfl
  have h18 : g 18 = gotAddr "malloc" := by
    rw [← Env.base_eq hb1]; exact hA.m.labels _ _ (by show cc.labels.lookup _ = _; rw [hl]; rfl)
  have h19 : g 19 = gotAddr "free" := by
    rw [← Env.base_eq hb2]; exact hA.m.labels _ _ (by show cc.labels.lookup _ = _; rw [hl]; rfl)
  show cc.regions g = _
  rw [Cut.regions, hrs]
  show [(g 17, 4168), (g 18, 8), (g 19, 8)] = _
  rw [base17 hA, h18, h19]

/-- **A callee's footprint misses a cut's regions**: the runtime's memory at `σ`, the callee's
scratch stack 4160 bytes below the entry's RSP, and `G`, which misses them. -/
theorem call_apart (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) (hSr : Sr + 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hrs : cc.rs = rs0) (hl : cc.labels = labels0)
    {σ : RtState} {d1 : MachineData} (hrt : RtAt rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 4160) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a ∨ InV m0 a)
    (r : Nat) (b : BitVec 64) (n : Nat) (hr : (cc.envAt k g st.data).regions[r]? = some (b, n))
    (i : Nat) (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨ G (b + BitVec.ofNat 64 i)) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  rw [cut_regions hA hrs hl] at hr
  have hmineG : ∀ {a}, Mine σ0 S m0 a → ¬(σ.own a ∨ scratch d1 Sr a ∨ G a) := fun hm h => by
    rcases h with h | h | h
    · exact mine_not_own hrt hm h
    · exact hm.2.2.1 (callee_scratch hpre hSr hrsp h).2.2
    · rcases hG _ h with h | h | h
      · exact hm.2.1 h
      · exact hm.not_unm h
      · exact hm.2.2.2 h
  match r, hr with
  | 0, hr =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hfr : (rspOf m0 - BitVec.ofNat 64 4160 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 4160 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hF]
    obtain ⟨hm, ho, hout⟩ := frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
    rintro (h | h | h)
    · exact frame_not_own hpre hS hrt (by rw [hfr]; omega) (by rw [hfr]; omega) h
    · have := (callee_scratch hpre hSr hrsp h).2.1; rw [hfr] at this; omega
    · rcases hG _ h with h | h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
      · exact hout (.inr (.inr h))
  | 1, hr =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hmineG (got_mine hpre (by simp [runtimeSyms]) hi)
  | 2, hr =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hmineG (got_mine hpre (by simp [runtimeSyms]) hi)

/-- **The slice across a call** that changes only the runtime's memory, the scratch stack, `G` and
what was not data memory, `G` missing the slice. -/
theorem v_call (hpre : Pre rt S σ0 sizes xs sp c m0) (hSr : Sr + 4160 ≤ S) {σ σ' : RtState}
    {d1 d2 : MachineData} {G Rel : BitVec 64 → Prop} (hpost : RtPostRel rt Sr σ σ' G Rel d1 d2)
    (hrt : RtAt rt σ0 m0 σ d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 4160)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hG : ∀ a, InV m0 a → ¬G a) {ys : List Nat}
    (hlen : ys.length = xs.length) (hv : UsizesAt d1.dmem (reg m0 .rdi) ys) :
    UsizesAt d2.dmem (reg m0 .rdi) ys := by
  have hend := hpre.2.2.2.2
  refine UsizesAt.of_eq hv fun i hi => hpost.2.2.2.1 _ fun h => ?_
  have hV : InV m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
    rw [inV_iff hpre, toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hm, hown0, hns⟩ := v_ok hpre hV
  rcases h with h | h | h | h
  · exact v_not_own hpre hrt hV h
  · exact hns (callee_scratch hpre hSr hrsp h).2.2
  · exact hG _ hV h
  · have := hk0.getRt hown0 hm; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- The runtime after a call that took it from `σ` to `σ'`, given nothing but bytes that were the
runtime's at the entry or not data memory then. -/
theorem rtAt_post {σ σ' : RtState} {d1 d2 : MachineData} {G Rel : BitVec 64 → Prop}
    (hpost : RtPostRel rt Sr σ σ' G Rel d1 d2) (hrt : RtAt rt σ0 m0 σ d1)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a) : RtAt rt σ0 m0 σ' d2 :=
  ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1.trans hrt.threads.1,
      hpost.2.2.2.2.2.2.2.trans hrt.threads.2⟩, fun a h => by
    rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt.2.2 a h
    · exact hk0.isNoneRt h
    · exact hG a h⟩

/-- **The call of `malloc`**: to `pm`, RAX its result. -/
theorem ma_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 4160 ≤ S)
    (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp ma (PMa rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 4160 (Out σ0 S m0) Hp pm (PPm rt σ0 m0 xs) g' st' (rtRel σ0.own)) st := by
  have hS : 4160 ≤ S := by omega
  obtain ⟨hdf, h20, h512, h21, h22, hv, hrt⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMa ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 4160 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (ma.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := ma.envAt k g st.data) (b := g 17) (n := 4168) rfl, base17 hA]
    exact BitVec.add_zero _
  have hrdi : (reg st1.data .rdi).toNat = 8 * rN xs.length := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 22) rfl]; exact h22
  have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
    rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrt
  have hv1 := v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) rfl hv
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0)
    ⟨callee_rtPre hpre hSr hrsp hk0 hrt1, by rw [hrdi]; omega, (Coarsen.df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 23)]) (resM := []) (p := 3) (lim := [(0, 0, 4160)]) (clim := [])
    (cp := []) (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hpost, hres, _⟩, hdf2⟩
  refine ⟨CallEff.of_rt hpost hk0 (fun a h => hrt1.2.2 a h) (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a (h : False) => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := fun _ => False) (fun a h => h.elim)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 23)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => (h : False).elim), hdf2,
    h20, h512, h21,
    v_call hpre hSr hpost hrt1 hrsp hk0 (fun _ _ h => h) rfl hv1, σ1,
    rtAt_post hpost hrt1 hk0 (fun a (h : False) => h.elim), ?_⟩
  show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧ _)
  rcases hres with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
  · exact .inl ⟨h0, hl⟩
  · rw [hrdi] at hl hH
    refine .inr ⟨h0, hl, hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact .inl h
    · exact hk0.isNoneRt h
    · exact h.elim

/-- **After `malloc`**: a null result stops, else to `ds`, the block the scratch. -/
theorem pm_step (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed code k) (hS : 4160 ≤ S) (hpre : Pre rt S σ0 sizes xs sp c m0)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp pm (PPm rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => (∃ g', At2 k m0 4160 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g' st' (rtRel σ0.own)) ∨
        Stp st') st := by
  obtain ⟨hdf, h20, h512, h21, hv, σ, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inr (hst _ (.inr ⟨hpc.1, by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]
    show BitVec.ofNat 64 8 ≠ 0
    decide⟩))),
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hc1 : (BinOp.apply .and .W64 (g 23) (g 23) == 0#64) = false := by
    have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
  have h0 : g 23 ≠ 0#64 := by simpa [and64] using hc1
  obtain ⟨-, hl, hnb⟩ := hcase.resolve_left fun h => h0 h.1
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine .done _ (.inl ⟨_, hA.next (B := ds) hm hpc (σ := []) (p := 3) (lim := [(0, 0, 4160)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr) ⟨(Coarsen.df_leaf hm).trans hdf, h20,
      v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) rfl hv, σ,
      rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrt,
      .inr ⟨h512, h21, h0, hl, hnb.kept hk1⟩⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
