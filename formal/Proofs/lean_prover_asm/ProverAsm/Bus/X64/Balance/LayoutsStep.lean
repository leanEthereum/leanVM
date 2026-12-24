module

public import ProverAsm.Bus.X64.Balance.Layouts
public import ProverAsm.Bus.X64.Balance.LayoutsPre
public import ProverAsm.Bus.X64.Balance.TuplesStep
public import ProverAsm.Bus.X64.LeafLayout.Call

/-!
# `leaf::prove_balance`: the three `layout` calls (75 to 84)

From `c75` with the sixteen tuples (`P75`) the walks `w75`, `wL0`, `wL1` reach the calls of `layout` on the push,
pull and count blocks; by `LeafLayoutSpec` each returns to `cL l` (`layout_call`), or stops. After call `l` the
facts are `PLy (l + 1)`: the tuples' block as before, and layout `j ≤ l` in the frame (`LayAt`): its offsets'
capacity and length the side's block count, its `μ`, its offsets in a block handed out during the call (none for no
blocks). `layouts_step` takes the run from `c75` to `cL 2`.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.LeafLayout ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.Bus (balanceRodata)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- **Layout `l` in the frame** (ghosts `42 + 4 l` to `45 + 4 l`): its offsets' capacity and length side `l`'s
block count, its `μ` the model's, its offsets at ghost `43 + 4 l`, in a live block handed out since the entry unless
the side has no blocks. -/
def LayAt (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (σ : RtState) (d : MachineData)
    (g : Nat → BitVec 64) (l : Nat) : Prop :=
  (g (42 + 4 * l)).toNat = (sideBs a l).length ∧ (g (44 + 4 * l)).toNat = (sideBs a l).length ∧
    (g (45 + 4 * l)).toNat = (layout (sideBs a l)).mu ∧
    UsizesAt d.dmem (g (43 + 4 * l)) (layout (sideBs a l)).offsets ∧
    (sideBs a l = [] ∨ (g (43 + 4 * l), 8 * (sideBs a l).length) ∈ σ.live ∧
      NewBlk σ0 m0 σ d (g (43 + 4 * l)) (8 * (sideBs a l).length))

/-- **After `l` layouts**: the tuples' block (ghost 33) live and in place, the bytecode's length (ghost 27) `16 n`;
the runtime at some `σ`; layouts `0` to `l - 1` in the frame. -/
def PLy [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (n l : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG g m0 ∧ g 33 ≠ 0 ∧ (g 33).toNat % 16 = 0 ∧ (g 27).toNat = n * 16 ∧
    (∀ j < 16, TupleAt d.dmem (g 33) (g 26) n j) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ (g 33, 256) ∈ σ.live ∧ NewBlk σ0 m0 σ d (g 33) 256 ∧
      ∀ j < l, LayAt σ0 m0 a σ d g j

theorem ply_of_p75 [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {n : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (h : P75 rt σ0 m0 n g d) : PLy rt σ0 m0 a n 0 g d := by
  obtain ⟨⟨hdf, hargs, h33, h16, σ1, hrt, hl, hnb⟩, h27, htup⟩ := h
  exact ⟨hdf, hargs, h33, h16, h27, htup, σ1, hrt, by rw [hl]; exact List.mem_cons_self, hnb,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The model's offsets: one per block. -/
theorem offsets_len (bs : List Block) : (layout bs).offsets.length = bs.length := by
  rw [LeafLayout.layout_eq]
  exact (LeafLayout.offsets_length _).trans (List.length_map ..)

/-! ## The ghosts after a call -/

theorem gC_res [Kraken.Labels] (env : Env) (d : MachineData) {l i : Nat} (hl : l < 3) (hi : i < 4) :
    gC [] [] (resL l) env d (42 + 4 * l + i) = word d.dmem (env.base 0 + BitVec.ofNat 64 (1304 + 32 * l + 8 * i)) := by
  interval_cases l <;> interval_cases i <;> rfl

theorem gC_keep [Kraken.Labels] (env : Env) (d : MachineData) {l j : Nat} (hj : j < 42 + 4 * l ∨ 46 + 4 * l ≤ j) :
    gC [] [] (resL l) env d j = env.vars j := by
  have hf : (resL l).find? (fun q => q.2.2 == j) = none := by
    refine List.find?_eq_none.mpr fun x hx => ?_
    simp only [resL, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [beq_iff_eq]
    omega
  unfold gC
  rw [hf]
  rfl

/-! ## The call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The side's ghosts**: its slice the entry's, its length the side's block count. -/
theorem side_ghosts (h : BalancePre rt S σ0 T pool wp cell sc a m0) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (hargs : ArgsG g m0) {l : Nat} (hl : l < 3) :
    g (sG l) = sideP m0 l ∧ (g (lG l)).toNat = (sideBs a l).length := by
  have hin := pre_inputs h (d := m0.dmem) fun _ _ => rfl
  obtain ⟨-, h0, -, h1, -, h2, -⟩ := hin
  interval_cases l
  · exact ⟨hA.fixed.regs .rsi, by show (g 3).toNat = _; rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact h0⟩
  · exact ⟨hA.fixed.regs .rcx, by show (g 8).toNat = _; rw [show (8 : Nat) = Reg64.r8.idx from rfl, hA.fixed.regs .r8]; exact h1⟩
  · refine ⟨hA.fixed.regs .r9, ?_⟩
    show (g (23 + 0)).toNat = _
    rw [hargs 0 (by decide), arg_toNat (pre_frame h).2.2.2.2.1 (by decide)]
    exact h2

/-- **A cut's regions at a call**, the start's: none of the runtime's at `σ`, none on the callee's stack. -/
theorem regs_off (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (hrs : A.rs = rsF) (hlab : A.labels = labsF) {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d Sr (b + BitVec.ofNat 64 i)) := by
  intro r b n hr i hi hc
  have hrA : (A.regions g)[r]? = some (b, n) := hr
  have hr7 : r < 7 := by
    by_contra hge
    rw [Cut.regions_get, hrs, List.getElem?_eq_none (by rw [rsF_eq]; simp; omega)] at hrA
    cases hrA
  have hr' : (startRegions m0)[r]? = some (b, n) := by
    rw [← regions_rsF hA (rest := []) (by rw [hrs, List.append_nil]) hlab hr7]; exact hrA
  obtain ⟨hno, hst⟩ := start_regions_ok h hS r b n hr' i hi
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr')
  rcases hc with ho | hsc
  · exact entry_not_own hrt (hx.2.1 i hi) hno ho
  · obtain ⟨hs, hlt⟩ := scratch_below h hSr hd hsc
    rcases hst with rfl | hst
    · simp only [startRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      obtain ⟨hS0, hS1⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs

/-- A byte the runtime owned or that was not data memory at the entry is not on its stack. -/
theorem heap_not_ret (h : BalancePre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64} (hx : σ0.own x ∨ Unm m0 x) :
    ¬scratchRet m0 S x := fun hs => by
  obtain ⟨hm, hn⟩ := ret_entry h hs
  rcases hx with ho | hu
  · exact hn ho
  · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm

/-- **The call of `layout` `l`** from a leaf of a walk from a cut `A` (the start's regions, the frame and the
result dirty) with `PLy l`: to `cL l` with `PLy (l + 1)`, or `layout` stops. -/
theorem layout_call (hlay : LeafLayoutSpec rt Sr) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hSr : Sr + fsz ≤ S) {l n : Nat} (hl : l < 3) {A : Cut2} (hrs : A.rs = rsF) (hlab : A.labels = labsF)
    (hdirty : A.dirty = dirtyF) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (PLy rt σ0 m0 a n l) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call leafLayoutLabel (76 + 4 * l)))
    (hrdiS : Sy.reg .rdi = some (.ptr 0 ((1304 + 32 * l : Nat) : Int)))
    (hrsiS : Sy.reg .rsi = some (.var (sG l))) (hrdxS : Sy.reg .rdx = some (.var (lG l)))
    (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 [] [] (resL l) A (cL l) 7 Sy limE (climL l) [] = true)
    (hcov : (A.dirty ++ limE ++ climL l).all (covered [] (exOf [] (resL l)) A (cL l)) = true)
    (hw : writesWithin Sy limE = true) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cL l) (PLy rt σ0 m0 a n (l + 1)) g' st') ∨
        AtStop st') st1 := by
  have hfz : fsz = 2464 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hdf, hargs, h33, h16, h27, htup, σ, hrt, hlv, hnb, hlays⟩ := hA.p
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrs]; rfl
  have hrs' : A.rs = rsF ++ [] := by rw [hrs, List.append_nil]
  have hd : ∀ q ∈ A.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ A.born ∧ ∃ j n, A.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := by
    rw [hdirty]
    intro q hq
    simp only [dirtyF, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw' : writesWithin Sy [(0, 0, fsz)] = true := hw
  have hrsp := call_rsp hA h0 hm hrspS
  have hrt1 := rtAt_leaf h hS hA h0 hm hw' hrt
  have hb0 := region0 hA h0 (d := st.data)
  have hrdi : reg st1.data .rdi = slotA m0 l := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [Env.base_eq hb0]
    unfold slotA
    congr 1
  obtain ⟨hgs, hgl⟩ := side_ghosts h hA hargs hl
  have hrsi : reg st1.data .rsi = sideP m0 l := by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsiS]; exact hgs
  have hrdx : (reg st1.data .rdx).toNat = (sideBs a l).length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdxS]; exact hgl
  -- the inputs and the tables at the call
  have hinp : ∀ p, a.inputs p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp =>
    (leaf_kept h hS hA h0 hm hw' (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp).2.2.2.2.1).trans
      (input_kept h hS hA hrs' hlab hd hp)
  have htab : ∀ t ∈ balanceRodata, ∀ i < t.2.length,
      st1.data.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi =>
    (leaf_kept h hS hA h0 hm hw' (offStack_not_ret h ((pre_regs h).1 _ (List.mem_append_right _ (table_mem ht))).1 hi)).trans
      (table_kept h hS hA hrs' hlab hd ht hi)
  have hPc := layout_pre h hS hSr hrt1 hk0 hrsp hl hrdi hrsi hrdx (hm.df.trans hdf) hinp htab
  -- a heap byte of the cut, through the leaf and the call
  have hheap : ∀ {x : BitVec 64}, (σ0.own x ∨ Unm m0 x) → ¬σ.own x → (st.data.dmem.get? x).isSome →
      ∀ {σ2 : RtState} {d2 : MachineData}, RtPost rt Sr σ σ2 (InRange (slotA m0 l) 32) st1.data d2 →
        d2.dmem.get? x = st.data.dmem.get? x := by
    intro x hx hnx hmx σ2 d2 hpost
    have hret := heap_not_ret h hx
    have e1 := leaf_kept h hS hA h0 hm hw' hret
    refine (hpost.2.2.2.1 x fun hc => ?_).trans e1
    rcases hc with ho | hsc | hg | hu
    · exact hnx ho
    · exact hret (scratch_below h hSr hrsp hsc).1
    · rw [inRange_iff (by rw [slot_toNat h hS hl]; omega), slot_toNat h hS hl] at hg
      obtain ⟨j, hj, he⟩ := addr_of_range (b := slotA m0 l) (a := x) (n := 32)
        (by rw [slot_toNat h hS hl]; omega) (by rw [slot_toNat h hS hl]; omega)
      exact hret (he ▸ (slot_facts h hS hl hj).2.2)
    · rw [e1] at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hmx
      cases hmx
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hlay σ (sideBs a l)) hPc rfl
    (σ := []) (res := []) (resM := resL l) (p := 7) (lim := limE) (clim := climL l) (cp := [])
    (Rc := fun x => σ.own x ∨ scratch st1.data Sr x ∨ (st1.data.dmem.get? x).isNone)
    (H' := Hp σ0 m0) (P' := PLy rt σ0 m0 a n (l + 1)) hok ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  rintro st2 ⟨σ2, q, hpost, hng, ⟨⟨cap, hcap, hw8, hw16, -, -, hq0, hq8⟩, hoffs⟩, hn', hmu, hcase2, hdf2⟩
  rw [hrdi] at hpost hcap hw8 hw16 hn' hmu
  rw [offsets_len] at hw16
  -- the ghosts after the call
  have hword : ∀ i < 4, ∀ v, UsizeAt st2.data.dmem (off (slotA m0 l) (8 * i)) v →
      gC [] [] (resL l) (A.envAt k g st.data) st2.data (42 + 4 * l + i) = BitVec.ofNat 64 v := by
    intro i hi v hv
    rw [gC_res _ _ hl hi, Env.base_eq hb0]
    rw [show rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (1304 + 32 * l + 8 * i) = off (slotA m0 l) (8 * i) by
      simp only [off, slotA, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact word_of_usizeAt hv
  have g0 := hword 0 (by decide) _ (by simpa [off] using hn')
  have g1 := hword 1 (by decide) _ hw8
  have g2 := hword 2 (by decide) _ hw16
  have g3 := hword 3 (by decide) _ hmu
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at g1
  have hkeep : ∀ j, j < 42 + 4 * l → gC [] [] (resL l) (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_keep _ _ (.inl hj)
  set g' := gC [] [] (resL l) (A.envAt k g st.data) st2.data with hg'
  have hlen64 : (sideBs a l).length < 2 ^ 64 := hn'.1
  -- the runtime after the call
  have hrt2 : RtAt rt σ0 m0 σ2 st2.data :=
    ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun x hx => by
      rcases hng x hx with h1 | h1
      · exact hrt1.2.2 x h1
      · exact .inr (unm_of_kept hk0 h1)⟩
  have hlive : ∀ b ∈ σ.live, b ∈ σ2.live := fun b hb => by
    rcases hcase2 with ⟨-, hl2⟩ | ⟨-, -, hl2⟩
    · rw [hl2]; exact hb
    · rw [hl2]; exact List.mem_cons_of_mem _ hb
  have hnew : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ st.data b m → NewBlk σ0 m0 σ2 st2.data b m :=
    fun {b m} hb => ⟨fun i hi => hpost.1.2 _ (hk1 _ (hb.1 i hi)), hb.2.1, fun i hi => ⟨(hb.2.2 i hi).1, fun ho => by
      rcases hng _ ho with h1 | h1
      · exact (hb.2.2 i hi).2 h1
      · have := hk1 _ (hb.1 i hi); rw [Option.isNone_iff_eq_none.mp h1] at this; cases this⟩⟩
  have hbyte : ∀ {b : BitVec 64} {m : Nat}, NewBlk σ0 m0 σ st.data b m → ∀ i < m,
      st2.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun hb i hi => hheap (hb.2.2 i hi).1 (hb.2.2 i hi).2 (hb.1 i hi) hpost
  refine ⟨CallEff.of_rtpost_in hpost hk0 (fun x hx => (hrt1.2.2 x hx).imp Or.inl id)
      (fun x hx => .inl (callee_out h hSr hrsp hx)) (fun x hx => ?_)
      (fun r b m hr i hi => hk1 _ (hA.wf.mapped r b m hr i hi))
      (regs_off h hS hSr hA hrs hlab hrt1 hrsp),
    (fun c hc => by cases hc), fresh2_none (by show rsF.length ≤ 7; decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun x hx => hx.elim (fun hx => .inl (covered_all (ex := exOf [] (resL l)) (gC_gok _ _ _ _ _) hcov hx))
      (fun hx => .inr (.inl hx)), ?_⟩
  · -- the gift: the slot, layout `l`'s 32 bytes
    have hst := slot_toNat h hS hl
    rw [inRange_iff (by rw [hst]; omega), hst] at hx
    refine ⟨(0, 1304 + 32 * l, 1336 + 32 * l), List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩ <;>
      (dsimp only; rw [toNat_sub_ofNat (by omega)]; omega)
  · -- the facts after the call
    refine ⟨hdf2, fun j hj => ?_, by rw [hkeep 33 (by omega)]; exact h33, by rw [hkeep 33 (by omega)]; exact h16,
      by rw [hkeep 27 (by omega)]; exact h27, fun j hj => ?_, σ2, hrt2, by rw [hkeep 33 (by omega)]; exact hlive _ hlv, ?_, fun j hj => ?_⟩
    · rw [hkeep _ (by omega)]; exact hargs j hj
    · rw [hkeep 33 (by omega), hkeep 26 (by omega)]
      obtain ⟨t1, t2⟩ := htup j hj
      refine ⟨UsizeAt.of_eq t1 fun i hi => ?_, UsizeAt.of_eq t2 fun i hi => ?_⟩ <;>
        (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbyte hnb _ (by omega))
    · rw [hkeep 33 (by omega)]; exact hnew hnb
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      swap
      · rw [hj]
        -- layout `l`, from `layout`'s return
        refine ⟨by rw [show 42 + 4 * l = 42 + 4 * l + 0 from rfl, g0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64],
          by rw [show 44 + 4 * l = 42 + 4 * l + 2 by omega, g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64],
          by rw [show 45 + 4 * l = 42 + 4 * l + 3 by omega, g3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmu.1],
          by rw [show 43 + 4 * l = 42 + 4 * l + 1 by omega, g1]; exact hoffs, ?_⟩
        rw [show 43 + 4 * l = 42 + 4 * l + 1 by omega, g1]
        rcases hcase2 with ⟨hn0, -⟩ | ⟨-, hH, hl2⟩
        · exact .inl (List.eq_nil_of_length_eq_zero hn0)
        · refine .inr ⟨by rw [hl2]; exact List.mem_cons_self, hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
          rcases (hH.2.2 i hi).1 with h1 | h1 | h1
          · exact hrt1.2.2 _ h1
          · exact .inr (unm_of_kept hk0 h1)
          · exact h1.elim
      · -- an earlier layout: its ghosts and its block kept
        obtain ⟨l0, l2, l3, lu, lb⟩ := hlays j hj
        have hk : ∀ i < 4, g' (42 + 4 * j + i) = g (42 + 4 * j + i) := fun i hi => hkeep _ (by omega)
        refine ⟨by rw [show 42 + 4 * j = 42 + 4 * j + 0 from rfl, hk 0 (by decide)]; exact l0,
          by rw [show 44 + 4 * j = 42 + 4 * j + 2 by omega, hk 2 (by decide)]; rw [show 42 + 4 * j + 2 = 44 + 4 * j by omega]; exact l2,
          by rw [show 45 + 4 * j = 42 + 4 * j + 3 by omega, hk 3 (by decide)]; rw [show 42 + 4 * j + 3 = 45 + 4 * j by omega]; exact l3,
          ?_, ?_⟩
        · rw [show 43 + 4 * j = 42 + 4 * j + 1 by omega, hk 1 (by decide), show 42 + 4 * j + 1 = 43 + 4 * j by omega]
          refine LayoutOf.StackOffsets.UsizesAt.of_eq lu fun i hi => ?_
          rw [offsets_len] at hi
          rcases lb with he | ⟨-, hb⟩
          · rw [he] at hi; exact absurd hi (Nat.not_lt_zero _)
          · exact hbyte hb i hi
        · rw [show 43 + 4 * j = 42 + 4 * j + 1 by omega, hk 1 (by decide), show 42 + 4 * j + 1 = 43 + 4 * j by omega]
          rcases lb with he | ⟨hm', hb⟩
          · exact .inl he
          · exact .inr ⟨hlive _ hm', hnew hb⟩

/-- **The three `layout` calls**: from `c75` with the sixteen tuples, the run reaches `cL 2` with the three layouts
in the frame, or a stop. -/
theorem layouts_step (hp : Placed code k) (hlay : LeafLayoutSpec rt Sr) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hS : fsz ≤ S) (hSr : Sr + fsz ≤ S) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c75 (P75 rt σ0 m0 n) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cL 2) (PLy rt σ0 m0 a n 3) g' st') st := by
  have hA0 : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c75 (PLy rt σ0 m0 a n 0) g st :=
    { hA with p := ply_of_p75 hA.p }
  refine At2.walk hp hA0 (cuts := cutsA) (jt := jumpTargets) w75 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.bind (layout_call hlay h hS hSr (l := 0) (by decide) (A := c75) rfl rfl rfl hA0 hm hpc w_args.1 w_args.2.1
    w_args.2.2.1 w_args.2.2.2.1 e75.1 e75.2.1 e75.2.2) fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | hs
  swap; · exact .done _ (.inl hs)
  refine At2.walk hp hA2 (cuts := cutsA) (jt := jumpTargets) wL0 ⟨rfl, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  refine Eventually.bind (layout_call hlay h hS hSr (l := 1) (by decide) (A := cL 0) rfl rfl rfl hA2 hm3 hpc3 w_args.2.2.2.2.1
    w_args.2.2.2.2.2.1 w_args.2.2.2.2.2.2.1 w_args.2.2.2.2.2.2.2.1 eL0.1 eL0.2.1 eL0.2.2) fun st4 h4 => ?_
  rcases h4 with ⟨g4, hA4⟩ | hs
  swap; · exact .done _ (.inl hs)
  refine At2.walk hp hA4 (cuts := cutsA) (jt := jumpTargets) wL1 ⟨rfl, trivial⟩ ⟨fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
  exact (layout_call hlay h hS hSr (l := 2) (by decide) (A := cL 1) rfl rfl rfl hA4 hm5 hpc5 w_args.2.2.2.2.2.2.2.2.1
    w_args.2.2.2.2.2.2.2.2.2.1 w_args.2.2.2.2.2.2.2.2.2.2.1 w_args.2.2.2.2.2.2.2.2.2.2.2 eL1.1 eL1.2.1
    eL1.2.2).mono fun _ h => h.symm

end

end

end ProverAsm.Bus.X64.Balance
