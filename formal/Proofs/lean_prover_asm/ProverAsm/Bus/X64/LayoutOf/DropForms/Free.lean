module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Tree
public import ProverAsm.Runtime.Hole
import Elf.X64.Sym.Cfg.RtPost

/-!
# `drop_glue::<[Form]>`: a call of `free`

`free_step`: a call leaf of `free` on a live tree block `x`, from a cut whose regions past the frame
and the GOT slot are live tree blocks other than `x`, the leaf writing only the return address.
`free`'s footprint (the runtime's memory, its scratch stack, the block) misses the cut's regions
(`not_rc`); after the call `x` is freed (`mem_free`). Shared by the key's `free` (`kf`), the climb's
(`cc`) and the end's (`zl`, `zc`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_off inRange_nat nodup_of_apart apart_of_mem)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData}

/-- The trees' blocks are pairwise apart and not empty. -/
theorem tree_apart (hpre : DropFormsPre rt S σ0 fs ns m0) :
    (treeBlocks ns).Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) ∧ ∀ b ∈ treeBlocks ns, 0 < b.2 :=
  ⟨(pre_apart hpre).2.2.2.2, fun b hb => by
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hb
    exact formBlocks_pos t b ht⟩

/-- **Two different tree blocks** are apart. -/
theorem tree_apart2 (hpre : DropFormsPre rt S σ0 fs ns m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ treeBlocks ns) (hy : y ∈ treeBlocks ns) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 :=
  apart_of_mem (tree_apart hpre).1 hx hy hne

/-- **A byte of a tree block** is in no other one. -/
theorem tree_not_in (hpre : DropFormsPre rt S σ0 fs ns m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ treeBlocks ns) (hy : y ∈ treeBlocks ns) (hne : x ≠ y) {i : Nat} (hi : i < y.2) :
    ¬InRange x.1 x.2 (y.1 + BitVec.ofNat 64 i) := fun h => by
  have hap := tree_apart2 hpre hx hy hne
  obtain ⟨-, -, hnx, -⟩ := tree_facts hpre hx
  obtain ⟨-, -, hny, -⟩ := tree_facts hpre hy
  have h1 := inRange_nat hnx h
  rw [toNat_add_ofNat _ _ (by omega)] at h1
  unfold Apart at hap; omega

/-- **What the runtime owns** along the function: the entry's, what was not data memory then, or a
tree block's byte. -/
theorem rtF_own {F : List (BitVec 64 × Nat)} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (hp : (L ++ F).Perm (treeBlocks ns)) (hrt : RtF rt σ0 m0 F σ d) {a : BitVec 64} (ha : σ.own a) :
    σ0.own a ∨ Unm m0 a ∨ InRegions (treeBlocks ns) a := by
  rcases hrt.2.1 a ha with h | h | ⟨f, hf, hin⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨f, hp.mem_iff.mp (List.mem_append_right _ hf), hin⟩)

/-- **A callee's stack is there**: the stack's bytes are neither the runtime's nor the trees'. -/
theorem callee_stackOk_d (hpre : DropFormsPre rt S σ0 fs ns m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) (hk : KeptRel (dRel σ0 ns) m0.dmem d.dmem) :
    StackOk d Sr :=
  have hC := ctx hpre (by omega)
  callee_stackOk_of hC.stack.1 hC.stack.2 hSr hd fun _ ha =>
    hk.getRt (fun h => h.elim (stack_ok hC ha).2 fun h => (hC.xs _ h).2.2 ha) (stack_ok hC ha).1

/-- **A callee's runtime precondition**, entered 80 bytes below the entry's RSP. -/
theorem callee_pre (hpre : DropFormsPre rt S σ0 fs ns m0) (hSr : Sr + 80 ≤ S) {F L : List (BitVec 64 × Nat)}
    {σ : RtState} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80)
    (hk : KeptRel (dRel σ0 ns) m0.dmem d.dmem)
    (hp : (L ++ F).Perm (treeBlocks ns)) (hrt : RtF rt σ0 m0 F σ d) : RtPre rt Sr σ d := by
  have hC := ctx hpre (by omega)
  have hgo := hC.pre.2.2.2.2.2
  refine ⟨callee_stackOk_d hpre hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hgo l hl i hi (callee_stack hC hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hC hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hC hs
  rcases rtF_own hp hrt ho with h | h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact (hC.xs a h).2.2 hs

/-- **After `free` of the live tree block `x`**: the memory with `x` freed. -/
theorem mem_free (hpre : DropFormsPre rt S σ0 fs ns m0) (hSr : Sr + 80 ≤ S) {L L' : List (BitVec 64 × Nat)}
    {x : BitVec 64 × Nat} (hLx : L.Perm (x :: L')) {d d' : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) (hk : KeptRel (dRel σ0 ns) m0.dmem d.dmem)
    (hM : MemL rt σ0 m0 ns L d)
    {σ σ' : RtState} (hσ : ∃ F σr, (L ++ F).Perm (treeBlocks ns) ∧ RtF rt σ0 m0 F σ d ∧
      σ0.live.Perm (treeBlocks ns ++ σr) ∧ σ.live.Perm (L ++ σr))
    (hpost : RtPostFree rt Sr σ σ' (InRange x.1 x.2) d d') (hlive : σ'.live = σ.live.erase x)
    (hdf : d'.df = false) (hhole : HoleKept d d') : MemL rt σ0 m0 ns L' d' := by
  have hC := ctx hpre (by omega)
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨F, σr, hp, hrt, h0, h1⟩ := hσ
  obtain ⟨-, -, -, -, hkeep, hhole0⟩ := id hM
  have hxT : x ∈ treeBlocks ns := hp.mem_iff.mp (List.mem_append_left _ (hLx.mem_iff.mpr List.mem_cons_self))
  have hp' : (L' ++ (x :: F)).Perm (treeBlocks ns) :=
    (List.perm_middle.trans ((hLx.append_right F).symm)).trans hp
  have hnd : (treeBlocks ns).Nodup := nodup_of_apart (tree_apart hpre).1 (tree_apart hpre).2
  have hnd' := hp'.nodup_iff.mpr hnd
  refine ⟨x :: F, hdf, hp', ⟨σ', σr, ⟨hpost.rtAt, fun a ha => ?_,
    hpost.2.2.2.2.2.2.1.trans hrt.2.2.1, hpost.2.2.2.2.2.2.2.trans hrt.2.2.2⟩, h0, ?_⟩,
    fun b hb _ i hi => ?_, hhole0.trans hhole⟩
  · rcases hpost.owns a ha with h | h | h
    · rcases hrt.2.1 a h with h | h | ⟨f, hf, hin⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨f, List.mem_cons_of_mem _ hf, hin⟩)
    · rcases hk.isNoneRt h with (h' | hR) | h'
      · exact .inl h'
      · obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hR
        rcases List.mem_append.mp (hp.mem_iff.mpr hb) with hbL | hbF
        · have := memL_mapped hM hbL i hi
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
        · obtain ⟨-, -, hnwb, hne, -⟩ := tree_facts hpre hb
          exact .inr (.inr ⟨b, List.mem_cons_of_mem _ hbF, inRange_off hi (by omega)⟩)
      · exact .inr (.inl h')
    · exact .inr (.inr ⟨x, List.mem_cons_self, h⟩)
  · rw [hlive]
    exact (h1.erase x).trans (by
      rw [List.erase_append_left _ (hLx.mem_iff.mpr List.mem_cons_self)]
      exact ((hLx.erase x).trans (by simp)).append_right σr)
  · -- a live block not freed is as at the entry
    have hbL : b ∈ L := hLx.mem_iff.mpr (List.mem_cons_of_mem _ hb)
    have hbT : b ∈ treeBlocks ns := hp.mem_iff.mp (List.mem_append_left _ hbL)
    have hbx : b ≠ x := (List.nodup_append.mp hnd').2.2 b hb x List.mem_cons_self
    have hbσ : b ∈ σ.live := h1.mem_iff.mpr (List.mem_append_left _ hbL)
    rw [← hkeep b hbL List.not_mem_nil i hi]
    obtain ⟨-, -, hnwb, -, hapS⟩ := tree_facts hpre hbT
    refine hpost.frame _ fun h => ?_
    rcases h with h | h | h | h
    · exact hrt.1.2.1.1 b hbσ i hi h
    · obtain ⟨-, hlt, hsr⟩ := callee_out hC hSr hd h
      have := (hC.xs _ (tree_byte hpre hbT hi)).2.2
      exact this hsr
    · exact tree_not_in hpre hxT hbT (Ne.symm hbx) hi h
    · have := memL_mapped hM hbL i hi
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- **A call of `free`** on the live tree block `x`, its address in RDI, from a cut whose regions
past the frame and the GOT slot are ranges of live tree blocks other than `x`; the leaf writes only the
return address. -/
theorem free_step (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S) (hpre : DropFormsPre rt S σ0 fs ns m0)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    {v : Sym} (hrdiS : Sy.reg .rdi = some v) {x : BitVec 64 × Nat} (hv : v.eval (A.envAt k g st.data) = x.1)
    {L L' : List (BitVec 64 × Nat)} (hLx : L.Perm (x :: L')) (hM : MemL rt σ0 m0 ns L st.data)
    (hreg : ∀ r b n, 2 ≤ r → (A.regions g)[r]? = some (b, n) →
      ∃ y ∈ L', ∃ o, o + n ≤ y.2 ∧ b = y.1 + BitVec.ofNat 64 o)
    (hi : B.i = i) {p : Nat} {res : List (Reg64 × Nat)}
    (hres : ∀ q ∈ res, Sy.reg q.1 = some (.var q.2) ∧ calleeSaved q.1 = true)
    (hok : callOk2 [] res [] A B p Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf res []) A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hfresh : ∀ d2 : MachineData, MemL rt σ0 m0 ns L' d2 → KeptRel (dRel σ0 ns) m0.dmem d2.dmem →
      Fresh2 m0 d2 (Out 80 (treeBlocks ns) σ0 S m0) B g p)
    (hP' : ∀ d2 : MachineData, MemL rt σ0 m0 ns L' d2 → P' g d2) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) B P' g st2 (dRel σ0 ns)) st1 := by
  have hS : 80 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨h17, h18⟩ := base0 hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (dRel σ0 ns) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have r0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [region_get hA0 (by decide)]; simp [rs0, h17]
  have r1 : (A.envAt k g st.data).regions[1]? = some (gotAddr "free", 8) := by
    rw [region_get hA0 (by decide)]; simp [rs0, h18]
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = x.1 := by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS, hv]
  have hM1 := memL_leaf hpre hS hA hA0 hm hww (by decide) hM
  obtain ⟨F, hdf1, hp, ⟨σ, σr, hrt, h0, h1⟩, hkeep1, hhole1⟩ := hM1
  have hxL : x ∈ L := hLx.mem_iff.mpr List.mem_cons_self
  have hxT : x ∈ treeBlocks ns := hp.mem_iff.mp (List.mem_append_left _ hxL)
  have hxσ : x ∈ σ.live := h1.mem_iff.mpr (List.mem_append_left _ hxL)
  obtain ⟨-, -, hnwx, hx0, hapx⟩ := tree_facts hpre hxT
  have hnd : (treeBlocks ns).Nodup := nodup_of_apart (tree_apart hpre).1 (tree_apart hpre).2
  have hp' : (L' ++ (x :: F)).Perm (treeBlocks ns) :=
    (List.perm_middle.trans ((hLx.append_right F).symm)).trans hp
  have hnd' := hp'.nodup_iff.mpr hnd
  -- `free`'s precondition
  have hPc : FreePre rt Sr σ x.2 st1.data ∧ st1.data.df = false := by
    refine ⟨freePre_live (callee_pre hpre hSr hrsp hk0 hp hrt)
      (by show (reg st1.data .rdi, x.2) ∈ σ.live; rw [hrdi]; exact hxσ) fun j hj h => ?_, hdf1⟩
    rw [show st1.data.regs.get64 .rdi = x.1 from hrdi] at h
    exact (hC.xs _ (tree_byte hpre hxT hj)).2.2 (rtPre_callee_stack hC.pre hSr hrsp h).1
  -- a byte of the cut's regions is not in `free`'s footprint
  have hfr : ∀ a, (rspOf m0).toNat - 80 ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 →
      ¬(σ.own a ∨ scratch st1.data Sr a ∨ InRange x.1 x.2 a) := fun a h1' h2' h => by
    obtain ⟨hm', ho, hout⟩ := frame_ok hC h1' h2'
    rcases h with h | h | h
    · rcases rtF_own hp hrt h with h | h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
      · exact hout (.inr (.inr h))
    · obtain ⟨-, hlt, -⟩ := callee_out hC hSr hrsp h; omega
    · have := inRange_nat hnwx h
      unfold Apart at hapx; rw [rsp_sub hS0] at hapx; omega
  have hreg' : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ j < n, ¬(σ.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 j) ∨
        InRange x.1 x.2 (b + BitVec.ofNat 64 j)) := fun r b n hr j hj => by
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · match r, hr2 with
      | 0, _ =>
        rw [r0, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact hfr _ (frame_in hC hj).1 (frame_in hC hj).2
      | 1, _ =>
        rw [r1, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
        have hfree' : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
        rintro (h | h | h)
        · exact (hrt.1.2.2.1 _ hfree').2.2 j hj h
        · exact hC.pre.2.2.2.2.2 _ hfree' j hj (callee_out hC hSr hrsp h).2.2
        · exact hrt.1.2.2.2.1 x hxσ _ hfree' j hj h
    · obtain ⟨y, hy, o, hon, rfl⟩ := hreg r b n hr2 hr
      have hyL : y ∈ L := hLx.mem_iff.mpr (List.mem_cons_of_mem _ hy)
      have hyT : y ∈ treeBlocks ns := hp.mem_iff.mp (List.mem_append_left _ hyL)
      have hyσ : y ∈ σ.live := h1.mem_iff.mpr (List.mem_append_left _ hyL)
      have hyx : y ≠ x := (List.nodup_append.mp hnd').2.2 y hy x List.mem_cons_self
      obtain ⟨-, -, hnwy, -, hapy⟩ := tree_facts hpre hyT
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h | h)
      · exact hrt.1.2.1.1 y hyσ (o + j) (by omega) h
      · have hs := (callee_out hC hSr hrsp h).2.2
        exact (hC.xs _ (tree_byte hpre hyT (i := o + j) (by omega))).2.2 hs
      · exact tree_not_in hpre hxT hyT (Ne.symm hyx) (by omega) h
  refine Eventually.mono (At2.call hA hm hpc (hfree σ x.2) hPc hi (σ := []) (res := res)
    (resM := []) (p := p) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange x.1 x.2 a ∨ (st1.data.dmem.get? a).isNone)
    (P' := fun g' d => P' g d ∧ g' = g) hok ?_) fun st2 h => by
      obtain ⟨hp'', he⟩ := h.p
      rw [he] at h
      exact { h with p := hp'' }
  intro st2 ⟨hpost, hdf2⟩
  obtain ⟨σ', hcase⟩ := hpost
  rw [hrdi] at hcase
  obtain ⟨-, hrp, hlive⟩ := hcase.1.resolve_left fun h => hx0 (by rw [h.1]; rfl)
  have hk2 : KeptRel (dRel σ0 ns) m0.dmem st2.data.dmem :=
    hk0.trans_rt hrp.keepFree (fun _ h => h) fun a h => by
      rcases h with h | h
      · rcases rtF_own hp hrt h with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)
      · exact .inl (.inr ⟨x, hxT, h⟩)
  have hMf := mem_free hpre hSr hLx hrsp hk0
    ⟨F, hdf1, hp, ⟨σ, σr, hrt, h0, h1⟩, hkeep1, hhole1⟩ ⟨F, σr, hp, hrt, h0, h1⟩ hrp hlive hdf2 hcase.2
  have hgC : gC [] res [] (A.envAt k g st.data) st2.data = g := by
    funext j
    unfold gC
    split
    · rename_i q hq
      obtain ⟨hq1, hq2⟩ := List.find?_eq_some_iff_append.mp hq
      have hqm : q ∈ res := List.mem_of_find?_eq_some hq
      obtain ⟨hr, hcs⟩ := hres q hqm
      simp only [beq_iff_eq] at hq1
      rw [hrp.regs q.1 hcs, hm.regs q.1 _ hr, ← hq1]
      rfl
    · rfl
  rw [hgC]
  refine ⟨CallEff.of_rt_free hrp hk0
      (fun a h => by
        rcases rtF_own hp hrt h with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h))
      (fun a h => .inl (h.elim .inl fun h => .inr (.inr h)))
      (fun a h => .inl (callee_out hC hSr hrsp h).1)
      (fun a h => .inl (.inr ⟨x, hxT, h⟩))
      (fun r b n hr j hj => hk1 _ (hA.wf.mapped r b n hr j hj)) hreg',
    (fun c hc => by cases hc), hfresh _ hMf hk2, (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf res []) (fun _ _ => rfl) hcov h))
      (fun h => .inr (.inl h)), ⟨hP' _ hMf, rfl⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
