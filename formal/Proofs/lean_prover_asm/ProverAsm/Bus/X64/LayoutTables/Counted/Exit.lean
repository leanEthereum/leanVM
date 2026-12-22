module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Counted.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0

/-!
# `counted`'s closure meets its contract

After the last pass (`head 3`), the `Vec` copied to RDI and the counter's copy dropped:
`drop_glue::<[Form]>(copy, 1)` gives the counter's tree back (`head3_step`). The result's bytes and blocks are
none of what it writes; its blocks, live before, stay live, the counter's tree no longer (`Fin`). Then the return
(`retD_step`), and the cuts in order give `counted_closure_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.CountedClosure0

set_option Elab.async false

@[expose] public section

theorem done_three (pre suf : List FormRs) (fc : FormRs) : done pre suf fc 3 = pre ++ fc :: suf := by
  simp [done, slices]

section
variable [Kraken.Labels]

/-- **After the drop**: the direction flag clear; the runtime at `σ` in `d`, owning what it owned at the entry,
what was unmapped then or the counter's tree; the result at RDI holding `fs` in the blocks `sh`, those the live
blocks the call added, the counter's tree taken back, each handed out during the call, pairwise apart. -/
def Fin (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tc : Option Node) (fs : List FormRs) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ ∃ σ sh, RtAt rt σ d.dmem ∧
    (∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (formBlocks tc) a) ∧ FormsAt d.dmem (reg m0 .rdi) fs sh ∧
    LiveSwap σ0 σ (formBlocks tc) sh.blocks ∧ (∀ x ∈ sh.blocks, NewBlk σ0 m0 σ d x.1 x.2) ∧
    sh.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {p s : BitVec 64}
  {pre suf : List FormRs} {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte a leaf writes** on a `Std` cut's regions: data memory at the entry, none of the runtime's. -/
theorem inlim_fixed (hC : Ctx rt 144 S (formBlocks tc) σ0 m0)
    (hstd : StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g) (hc : Std c = true) {lim : List (Nat × Nat × Nat)}
    (hl : WriteOk 5 [1] c lim = true) {d : MachineData} {a : BitVec 64} (ha : InLim (c.envAt k g d) lim a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  have h5 : q.1 < 5 := Classical.byContradiction fun h5 => by
    rw [std_none hc (by omega)] at hb'
    cases hb'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact (reg0_ok hC hstd h5 hb).2 i hi

sym_walk wHead3 := run code (jumpTable code) cuts (head 3).i (head 3).S

/-- **The drop**: the `Vec` copied to RDI, then `drop_glue::<[Form]>(copy, 1)`, which gives the counter's tree
back. -/
theorem head3_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 144 ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx rt 144 S (formBlocks tc) σ0 m0)
    {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (head 3)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      retD (Fin rt σ0 m0 tc fs) g' st') st := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hc : Std (head 3) = true := by decide +kernel
  have hstd := std_cut h hC hA hc
  obtain ⟨-, h5, -, -, -⟩ := base0 hA hc
  obtain ⟨hdf, hkx, hfx, σ, sh, hrt, hB⟩ := hA.p
  obtain ⟨hF, hcap, hsw, hnb, hpw⟩ := hB
  have hno5 : ∀ r, 5 ≤ r → (((head 3).regions g)[r]? = none) := fun r hr => std_none hc hr
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hb1 : ((head 3).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show ((head 3).regions g)[1]? = _
    rw [region_get hc 1, ← h5]
    rfl
  have hf40 := frAt_toNat hC (o := 40) (by omega)
  have hlo := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  have hpwb := pre_blks_pw h
  have htc : ∀ x ∈ formBlocks tc, x ∈ blks tp ts tc := fun x hx => List.mem_append_right _ hx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead3 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] (head 3) retD 5 wHead3.S0 [(0, 0, 8), (1, 0, 24)] [] [] = true := by
    decide +kernel
  have hw := callOk2_within hok
  have hl : WriteOk 5 [1] (head 3) [(0, 0, 8), (1, 0, 24)] = true := by decide +kernel
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso := hm.sameOutside_within hA.wf hw
  -- a byte the leaf writes is no block's
  have hnew : ∀ {x : BitVec 64 × Nat}, (∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i)) →
      ∀ i < x.2, ¬InLim ((head 3).envAt k g st.data) [(0, 0, 8), (1, 0, 24)] (x.1 + BitVec.ofNat 64 i) :=
    fun hx i hi ha => by
      obtain ⟨hm0, hno⟩ := inlim_fixed hC hstd hc hl ha
      rcases hx i hi with h' | h'
      · exact hno h'
      · unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm0
        cases hm0
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b n hb => by
    have hb' : ((head 3).regions g)[r]? = some (b, n) := hb
    rw [hno5 r hr] at hb'
    cases hb'
  have hkx1 : KeptXs (formBlocks tc) m0 st1.data := hkx.frame hso (lim_not_xs hC hstd hl fun r hr b n hb => by
    have hb' : ((head 3).regions g)[r]? = some (b, n) := hb
    rw [hno5 r hr] at hb'
    cases hb')
  -- the result: the `Vec` copied
  have hres : FormsAt st1.data.dmem (reg m0 .rdi) fs sh := by
    have hcp := copy_same hm hb1 (od := 0) (rs := 0) (os := 16) (w := 3) (by omega) (by decide +kernel)
      (fun i hi => by
        rw [Env.base_eq hb0, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hA.wf.mapped 0 _ _ hb0 (16 + i) (by omega))
    rw [Env.base_eq hb0, show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at hcp
    exact hF.move hcp fun a ha => by
      obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
      exact hso _ (hnew (fun j hj => ((hnb x hx).2.2 j hj).1) i hi)
  -- the counter's copy
  have hrdi : reg st1.data .rdi = frAt m0 40 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 40) rfl]
    exact hstd.ptr 40
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hsame := counter_copy h hA hstd hfx (fun w hw => by simp [head, mk, List.mem_append, hw]) hm
    (by decide +kernel)
  have hagree : Agree m0.dmem st1.data.dmem (formBlocks tc) := fun a ha => hkx1 a ha
  have htcL : ∀ x ∈ formBlocks tc, x ∈ σ0.live := fun x hx => (pre_blk h (htc x hx)).1
  have hpre : DropFormsPre rt Sr σ [fc] [tc] st1.data := by
    refine ⟨callee_rtPre hC hSr hrsp hk0 hrt1, (df_leaf hm).trans hdf,
      by rw [show reg st1.data .rsi = _ from hm.regs .rsi (.lit 1) rfl]; rfl, rfl, fun i hi _ => ?_,
      fun x hx => ?_, ?_, ?_⟩
    · match i, hi with
      | 0, _ =>
        rw [hrdi, show off (frAt m0 40) (24 * 0) = frAt m0 40 from BitVec.add_zero _]
        exact FormAt.move h.2.2.2.2.2.2.2.2.2.2.2.1 hsame hagree
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      obtain ⟨hl', hmx, hnwx, -⟩ := pre_blk h (htc x hx)
      exact ⟨(hsw x).mpr (.inl ⟨hl', by simp⟩), fun i hi => hk0 _ (hmx i hi), hnwx⟩
    · intro a ha
      obtain ⟨r, hr, i, hi, rfl⟩ := InRegions.cases ha
      simp only [List.mem_singleton, List.length_singleton] at hr
      subst hr
      rw [hrdi]
      exact fun ho => (hrt1.2 _ ho).elim (frame_byte hC (o := 40) (by simp at hi; omega)).2.2 fun hu => by
        have := (frame_byte hC (o := 40) (i := i) (by simp at hi; omega)).2.1
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
    · rw [hrdi]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
        List.singleton_append]
      have hstk : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 144 - Sr := by
        rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr
        ⟨fun y hy => ?_, (List.pairwise_append.mp hpwb).2.1⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · show (frAt m0 40).toNat + 24 * 1 ≤ 2 ^ 64
          rw [hf40]
          omega
        rcases List.mem_cons.mp hr with rfl | hr
        · show (rspOf st1.data - BitVec.ofNat 64 Sr).toNat + (Sr + 8) ≤ 2 ^ 64
          rw [hstk]
          omega
        · exact (pre_blk h (htc r hr)).2.2.1
      · rcases List.mem_cons.mp hy with rfl | hy
        · show Apart (frAt m0 40) (24 * 1) (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8)
          unfold Apart
          rw [hf40, hstk]
          omega
        · have := (pre_blk h (htc y hy)).2.2.2
          show Apart (frAt m0 40) (24 * 1) y.1 y.2
          unfold Apart at this ⊢
          rw [rsp_sub hS0] at this
          rw [hf40]
          omega
      · have := (pre_blk h (htc y hy)).2.2.2
        show Apart (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) _ _
        unfold Apart at this ⊢
        rw [rsp_sub hS0] at this
        rw [hstk]
        omega
  refine Eventually.mono (At2.call hA hm hpc (hdrop σ [fc] [tc]) hpre rfl (σ := []) (res := []) (resM := [])
    (p := 5) (lim := [(0, 0, 8), (1, 0, 24)]) (clim := []) (cp := []) hok
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions (formBlocks tc) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨σf, hrp, hperm, hdf2⟩
  have hrp' : RtPost rt Sr σ σf (InRegions (formBlocks tc)) st1.data st2.data := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hrp
  have hperm' : σ.live.Perm (formBlocks tc ++ σf.live) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hperm
  -- a block of the result: none of what the drop writes
  have hsep : ∀ x ∈ sh.blocks, ∀ i < x.2, ¬(σ.own (x.1 + BitVec.ofNat 64 i) ∨
      scratch st1.data Sr (x.1 + BitVec.ofNat 64 i) ∨ InRegions (formBlocks tc) (x.1 + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone) := fun x hx i hi hR => by
    have hn := (hnb x hx).kept hk1
    rcases hR with ho | hs | ht | hu
    · exact (hn.2.2 i hi).2 ho
    · exact newBlk_not_stack hC hn hi (callee_out hC hSr hrsp hs).2.2
    · obtain ⟨hm0, hno, -⟩ := hC.xs _ ht
      rcases (hn.2.2 i hi).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm0
        cases hm0
    · have := hn.1 i hi
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  -- the result's bytes: none of what the drop writes
  have hsepR : ∀ i < 24, ¬(σ.own (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      scratch st1.data Sr (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      InRegions (formBlocks tc) (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isNone) := fun i hi hR => by
    have hmine := (rsA_mine h hC (by simp [rsA] : (reg m0 .rdi, 24) ∈ rsA m0) (j := i) hi).2
    rcases hR with ho | hs | ht | hu
    · exact mine_not_own hrt1 hmine ho
    · exact hmine.2.2.1 (callee_out hC hSr hrsp hs).2.2
    · exact hmine.2.2.2 ht
    · have := hk0 _ hmine.1
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  refine ⟨gift_eff hC hSr hA hstd hk1 hrsp hrt1 (fun r hr b n hb => by
      have hb' : ((head 3).regions g)[r]? = some (b, n) := hb
      rw [hno5 r hr] at hb'
      cases hb') (clim := []) (fun a h => .inr h) hrp', nofun, fresh2_none (by decide),
    (fun q hq => by simp [retD, mk] at hq), (fun q hq => by simp [retD, mk] at hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h))),
    hdf2, σf, sh, ⟨hrp'.2.1, hrp'.2.2.1, hrp'.2.2.2.2.2⟩, fun a ho => ?_, ?_, ?_, fun x hx => ?_, hpw⟩
  · rcases hrp'.2.2.2.2.1 a ho with h' | h' | h'
    · exact (hrt1.2 a h').imp_right .inl
    · exact .inr (.inl (unm_of_kept hk0 h'))
    · exact .inr (.inr h')
  · exact hres.move (fun i hi => hrp'.2.2.2.1 _ (hsepR i hi)) fun a ha => by
      obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
      exact hrp'.2.2.2.1 _ (hsep x hx i hi)
  · -- the live blocks: the counter's tree taken back
    have hdisj := hrt1.1.2.1.2.1
    have hnd : ∀ x, x ∈ formBlocks tc → x ∈ σf.live → False := fun x h1 h2 =>
      not_mem_both ((hperm'.pairwise_iff fun h => Or.symm h).mp hdisj) h1 h2 (formBlocks_pos x h1)
    have hnt : ∀ x ∈ sh.blocks, x ∉ formBlocks tc := fun x hx ht => by
      have hp := formBlocks_pos x ht
      obtain ⟨hm0, hno⟩ : (m0.dmem.get? (x.1 + BitVec.ofNat 64 0)).isSome ∧ ¬σ0.own (x.1 + BitVec.ofNat 64 0) :=
        ⟨(pre_blk h (htc x ht)).2.1 0 hp, hC.pre.2.2.1.1 x (htcL x ht) 0 hp⟩
      rcases ((hnb x hx).2.2 0 hp).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm0
        cases hm0
    intro x
    have hσ := hsw x
    simp only [List.not_mem_nil, not_false_eq_true, and_true] at hσ
    constructor
    · intro hx
      have hxσ : x ∈ σ.live := hperm'.mem_iff.mpr (List.mem_append_right _ hx)
      have hxt : x ∉ formBlocks tc := fun ht => hnd x ht hx
      exact (hσ.mp hxσ).imp (fun h => ⟨h, hxt⟩) id
    · rintro (⟨h0, hxt⟩ | hx)
      · rcases List.mem_append.mp (hperm'.mem_iff.mp (hσ.mpr (.inl h0))) with h' | h'
        · exact absurd h' hxt
        · exact h'
      · rcases List.mem_append.mp (hperm'.mem_iff.mp (hσ.mpr (.inr hx))) with h' | h'
        · exact absurd h' (hnt x hx)
        · exact h'
  · -- each block handed out during the call, live, none of the runtime's
    have hn := (hnb x hx).kept (hk1.trans hrp'.1.2)
    refine ⟨hn.1, hn.2.1, fun i hi => ⟨(hn.2.2 i hi).1, fun ho => ?_⟩⟩
    rcases hrp'.2.2.2.2.1 _ ho with h' | h' | h'
    · exact (hn.2.2 i hi).2 h'
    · have := ((hnb x hx).kept hk1).1 i hi
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this
    · exact hsep x hx i hi (.inr (.inr (.inl h')))

sym_walk wRetD := run code (jumpTable code) cuts retD.i retD.S

/-- **The return**: `CountedClosurePost`. -/
theorem retD_step (hp : Placed code k) (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx rt 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) retD (Fin rt σ0 m0 tc (pre ++ fc :: suf)) g st) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      CountedClosurePost rt S σ0 pre suf fc tc m0 st'.data) ∨ AtStop st') st := by
  have hc : Std retD = true := by decide +kernel
  have hstd := std_cut h hC hA hc
  obtain ⟨-, h5, -, -, -⟩ := base0 hA hc
  obtain ⟨hdf, σf, sh, hrtA, hown, hres, hsw, hnb, hpw⟩ := hA.p
  have hnw : NoWrap (reg m0 .rdi) 24 := ((pre_rs h).1 (reg m0 .rdi, 24) (by simp [rsP, rsA])).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRetD ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hdd : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
    (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨_, hq, _⟩ => by cases hq
  have hkd : Kept st.data.dmem st'.data.dmem := fun a ha => by rw [hdd]; exact ha
  have hframe := exit_frame hC hA hstd (R := InRange (reg m0 .rdi) 24) (fun i hi b n hb j hj => by
      simp only [List.mem_singleton] at hi
      subst hi
      rw [region_get hc 1] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, h5] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnw
      unfold InRange
      rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
      exact hj) (lim := []) (by decide +kernel) e4
  refine .done _ (.inl ⟨e1, e2, σf, sh, ⟨e3, rt.inv_frame σf _ _ hrtA.1 fun a _ => hdd a,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrtA.2.1 hkd, hframe.mono fun a ha => ?_, fun a ho => ?_,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrtA.2.2 (W := fun _ => False) (fun a _ => hdd a)
      fun _ _ _ _ h => h⟩,
    hres.move (fun i _ => hdd _) (fun a _ => hdd a), hsw, fun b hb => handed_of hC (hnb b hb) hkd, hpw,
    (df_leaf hm).trans hdf⟩)
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl (.inl ha)))
    · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hown a ho with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr h'))

/-- **`counted`'s closure meets its contract**, with `malloc`'s, `spec_extend`'s and `drop_glue::<[Form]>`'s
contracts for `Sr` bytes of stack. -/
theorem counted_closure_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hspec : SpecExtendSpec rt Sr)
    (hdrop : DropFormsSpec rt Sr) : CountedClosureSpec rt Sr := by
  intro S H σ0 p s pre suf tp ts fc tc hS m0 h
  have hSr : Sr + 144 ≤ S := by
    unfold countedClosureStack specExtendStack at hS
    omega
  have hC := ctx h (by omega)
  have hl : Kraken.label! countedClosureLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp (by omega) h) fun st h1 => ?_
  obtain h1 | ⟨hcap, g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (chk_step hp hmal hSr h hC hcap hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post_step hp h hC hcap hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (head0_step hp hspec hS h hC hA) fun st h1 => ?_
  obtain ⟨g, hA⟩ | h1 := h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (ret0_step hp h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (head1_step hp hspec hS h hC hA) fun st h1 => ?_
  obtain ⟨g, hA⟩ | h1 := h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (ret1_step hp h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (head2_step hp hspec hS h hC hA) fun st h1 => ?_
  obtain ⟨g, hA⟩ | h1 := h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (ret2_step hp h hC hA) fun st ⟨g, hA⟩ => ?_
  rw [done_three] at hA
  refine Eventually.bind (head3_step hp hdrop hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  exact retD_step hp h hC hA

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Counted.counted_closure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counted_closure_spec

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
