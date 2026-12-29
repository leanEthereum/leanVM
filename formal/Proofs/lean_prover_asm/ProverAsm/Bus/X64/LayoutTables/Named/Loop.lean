module

public import ProverAsm.Bus.X64.LayoutTables.Named.Facts
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `named`: the loop's cuts

Every loop cut is `mk`'s: the regions every cut has, name `i`'s `&str` (region 4) and its slot (region 5, born).
Here what they share: their aliases (`mk_aliases`), standard (`loop_std`), the two regions new at an edge to the
loop's head (`loop_fresh`), the name's words (`name_loads`), a leaf's writes on the frame and the slot (`LimFS`),
which keep the copies so far (`made_leaf`) and fill the slot (`slot_string`), and the return (`exit_post`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Ctx Out Hp Mine StdCut DirtyOk WriteOk ExOk reg0_ok frame_ok frame_in
  frame_stack mine_kept mine_not_own rtOk_leaf exit_frame handed_of newBlk_not_stack not_inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize usize_wrote add_eq)

set_option Elab.async false

@[expose] public section

/-- A region's two descriptions are one. -/
theorem reg_at {l : List (BitVec 64 × Nat)} {r : Nat} {b b' : BitVec 64} {n n' : Nat} (h : l[r]? = some (b, n))
    (h' : l[r]? = some (b', n')) : b' = b ∧ n' = n := by
  rw [h, Option.some.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

/-- A leaf's ranges: on the frame (below the return address) or the slot (region 5). -/
def LimFS (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 5 && decide (q.2.2 ≤ 24))

/-- A leaf's ranges: on the frame, the result (region 1) or the slot. -/
def LimFR (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (q.1 == 5 && decide (q.2.2 ≤ 24))

section
variable {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat}

/-- A loop cut's regions. -/
theorem mk_regions (g : Nat → BitVec 64) :
    (mk i regs words ret).regions g =
      [(g 17, 88), (g 5, 24), (g 18, 8), (g 19, 8), (g 21, 16), (g 22, 24)] := rfl

theorem mk_nstd : NStd (mk i regs words ret) = true := rfl

/-- **A loop cut's aliases**: R12 and RBX into the name's `&str` and its slot. -/
theorem mk_aliases [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ (mk i regs words ret).aliases, q.1.eval ((mk i regs words ret).envAt k g d) =
      ((mk i regs words ret).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h4 : ((mk i regs words ret).envAt k g d).base 4 = g 21 := Env.base_eq rfl
  have h5 : ((mk i regs words ret).envAt k g d).base 5 = g 22 := Env.base_eq rfl
  intro q hq
  simp only [mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show g 21 = _ + BitVec.ofInt 64 0
    rw [h4, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 8) = _ + BitVec.ofInt 64 8
    rw [h4, add_eq, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide]
  · show g 22 = _ + BitVec.ofInt 64 0
    rw [h5, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 16) = _ + BitVec.ofInt 64 16
    rw [h5, add_eq, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cs : List String} {ps : List (BitVec 64)}
  {m0 : MachineData} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat}
  {g : Nat → BitVec 64}

/-- **A loop cut is standard.** -/
theorem loop_std (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hg : Bases m0 g) {j : Nat}
    (hpos : Pos m0 cs j g) : StdCut 80 5 [1] [] σ0 S m0 (mk i regs words ret) g :=
  std_cut hpre hS mk_nstd hg fun x sz h => by
    have h4 : (mk i regs words ret).rs[4]? = some (21, 16) := rfl
    rw [h4, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, j, hpos.1, hpos.2.2.1⟩

/-- **A block the call allocated is apart from the runtime's GOT slots.** -/
theorem newBlk_gotApart (hpre : NamedPre rt S σ0 cs ps m0) {σ : RtState} {d : MachineData} {b : BitVec 64}
    {n : Nat} (hb : NewBlk σ0 m0 σ d b n) : GotApart b n := by
  intro l hl t ht hin
  have hgs := (pre_parts hpre).1.2.2.2.2.1
  have hnw := hb.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨j, hj, he⟩ := addr_of_range hin.1 hin.2
  have hm := GotSlots.byte hgs hl ht
  rcases (hb.2.2 j hj).1 with h | h
  · exact (hgs.1 l hl).2.2 t ht (he ▸ h)
  · unfold Unm at h; rw [← he, hm] at h; cases h

omit [Host] in
/-- The slot of name `j`, a part of the buffer. -/
theorem slot_newBlk {σ : RtState} {d : MachineData} {j : Nat} (hpos : Pos m0 cs j g)
    (hbuf : NewBlk σ0 m0 σ d (g 20) (24 * cs.length)) : NewBlk σ0 m0 σ d (g 22) 24 := by
  rw [hpos.2.2.2.1]
  exact hbuf.sub (by have := hpos.1; omega) (by decide)

/-- **The loop's regions new at an edge to a loop cut**: name `j`'s `&str` and its slot. -/
theorem loop_fresh (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hg : Bases m0 g) {j : Nat}
    (hpos : Pos m0 cs j g) {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {σ : RtState}
    (hbuf : NewBlk σ0 m0 σ d (g 20) (24 * cs.length)) :
    Fresh2 m0 d (Out 80 [] σ0 S m0) (mk i regs words ret) g 4 := by
  have hC := ctx hpre hS
  have hstd := loop_std (i := i) (regs := regs) (words := words) (ret := ret) hpre hS hg hpos
  have hslot := slot_newBlk hpos hbuf
  have hname : ∀ t < 16, Mine [] σ0 S m0 (g 21 + BitVec.ofNat 64 t) := fun t ht => by
    rw [hpos.2.2.1]; exact name_mine hpre hS hpos.1 ht
  have hent : ∀ r2 b2 n2, r2 < 5 → ((mk i regs words ret).regions g)[r2]? = some (b2, n2) →
      0 < n2 ∧ ∀ t < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 t)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 t) :=
    fun r2 b2 n2 hr2 hb2 => reg0_ok (k := 0) (d := d) hC hstd hr2 hb2
  have hnew : ∀ t < 24, σ0.own (g 22 + BitVec.ofNat 64 t) ∨ Unm m0 (g 22 + BitVec.ofNat 64 t) :=
    fun t ht => (hslot.2.2 t ht).1
  intro r hr b n hb
  have hr6 := regions_lt (B := (mk i regs words ret).toCut) hb
  have hl6 : (mk i regs words ret).rs.length = 6 := rfl
  rcases (by omega : r = 4 ∨ r = 5) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := reg_at (by rw [mk_regions]; rfl) hb
    refine ⟨fun t ht => hk.getRt (hname t ht).2.1 (hname t ht).1, (hstd.mine 4 _ _ (by decide) (by decide) hb).2.1,
      fun r2 b2 n2 hne hb2 hro => ?_, fun _ t ht => (hname t ht).not_out hC, fun h => absurd h (by simp [mk])⟩
    have hr26 := regions_lt (B := (mk i regs words ret).toCut) hb2
    rcases (by omega : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 5) with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := reg_at (by rw [mk_regions]; rfl) hb2
      refine apart_of_sep (Q := fun p => ¬scratchRet m0 S p) (by decide) (by decide)
        (fun t ht => (hname t ht).2.2.1) fun t ht h => h ?_
      rw [hg.1]
      exact frame_stack hC (frame_in hC ht).1 (frame_in hC ht).2
    · obtain ⟨rfl, rfl⟩ := reg_at (by rw [mk_regions]; rfl) hb2
      have hap := ro_apart hpre (tbl_mem (m0 := m0) (cs := cs) (ps := ps))
      obtain ⟨-, ht⟩ := name_noWrap hpre hpos.1
      unfold Apart at hap ⊢
      dsimp only at hap
      rw [hpos.2.2.1, ht, hg.2.1]
      have := hpos.1
      omega
    · exact absurd hro (by simp [mk])
    · exact absurd hro (by simp [mk])
    · obtain ⟨rfl, rfl⟩ := reg_at (by rw [mk_regions]; rfl) hb2
      have := apart_of_new (by decide) hnew (by decide) fun t ht => ⟨(hname t ht).1, (hname t ht).2.1⟩
      unfold Apart at this ⊢
      omega
  · obtain ⟨rfl, rfl⟩ := reg_at (by rw [mk_regions]; rfl) hb
    refine ⟨hslot.1, hslot.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [mk]) h, fun _ t ht => ?_⟩
    · have hr26 := regions_lt (B := (mk i regs words ret).toCut) hb2
      obtain ⟨hn2, he⟩ := hent r2 b2 n2 (by omega) hb2
      exact apart_of_new (by decide) hnew hn2 he
    · rcases hnew t ht with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **Name `j`'s words at a loop cut**: its bytes' address and its length, as at the entry. -/
theorem name_loads (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own))
    {j : Nat} (hpos : Pos m0 cs j g) (hj' : j < ps.length) :
    ((mk i regs words ret).envAt k g st.data).load 4 0 8 = ps[j] ∧
      ((mk i regs words ret).envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 (cs[j]'hpos.1).utf8ByteSize := by
  have hC := ctx hpre hS
  obtain ⟨-, hstr⟩ := (pre_parts hpre).2.2.1
  obtain ⟨u0, u8, -⟩ := hstr j hpos.1 hj'
  have hb4 : ((mk i regs words ret).envAt k g st.data).base 4 = g 21 := Env.base_eq rfl
  have hkeep : ∀ {o v : Nat}, o + 8 ≤ 16 → UsizeAt m0.dmem (off (reg m0 .rsi) (16 * j + o)) v →
      ((mk i regs words ret).envAt k g st.data).load 4 o 8 = BitVec.ofNat 64 v := fun {o v} ho h => by
    have ha : ((mk i regs words ret).envAt k g st.data).base 4 + BitVec.ofNat 64 o =
        off (reg m0 .rsi) (16 * j + o) := by rw [hb4, hpos.2.2.1, addr_add]
    refine load_usize ?_
    rw [ha]
    refine UsizeAt.move h fun t ht => mine_kept hC hA (std0_dirty mk_nstd) ?_
    have := name_mine hpre hS hpos.1 (j := o + t) (by omega)
    rwa [addr_add, ← Nat.add_assoc, ← addr_add] at this
  have u0' : UsizeAt m0.dmem (off (reg m0 .rsi) (16 * j + 0)) ps[j].toNat := u0
  refine ⟨?_, hkeep (by decide) u8⟩
  rw [hkeep (by decide) u0', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## A leaf's writes -/

/-- **A byte a leaf writes** on the frame or the slot: a frame byte, or one of the slot's. -/
theorem lim_cases (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hg : Bases m0 g) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : LimFS lim = true) {a : BitVec 64}
    (ha : InLim ((mk i regs words ret).envAt k g d) lim a) :
    ((rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
      ∃ t < 24, a = g 22 + BitVec.ofNat 64 t := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h0, hle⟩ | ⟨h5, hle⟩
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[0]? = _; rw [mk_regions]; rfl) hb
    rw [hg.1, rsp_sub (by omega)] at h1 h2
    exact .inl ⟨by omega, by omega⟩
  · rw [h5] at hb
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl) hb
    exact .inr (addr_of_range (by omega) (by omega))

/-- **A byte a leaf writes** on the frame, the result or the slot: data memory at the entry none of the runtime's,
or one of the slot's. -/
theorem lim_data (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hg : Bases m0 g) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : LimFR lim = true) {a : BitVec 64}
    (ha : InLim ((mk i regs words ret).envAt k g d) lim a) :
    ((m0.dmem.get? a).isSome ∧ ¬σ0.own a) ∨ ∃ t < 24, a = g 22 + BitVec.ofNat 64 t := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with (⟨h0, hle⟩ | ⟨h1', hle⟩) | ⟨h5, hle⟩
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[0]? = _; rw [mk_regions]; rfl) hb
    rw [hg.1, rsp_sub (by omega)] at h1 h2
    obtain ⟨hm, ho, -⟩ := frame_ok hC (a := a) (by omega) (by omega)
    exact .inl ⟨hm, ho⟩
  · rw [h1'] at hb
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[1]? = _; rw [mk_regions]; rfl) hb
    obtain ⟨t, ht, rfl⟩ := addr_of_range (b := g 5) (a := a) (n := 24) (by omega) (by omega)
    rw [hg.2.1]
    exact .inl ⟨(res_mine hpre hS ht).1, (res_mine hpre hS ht).2.1⟩
  · rw [h5] at hb
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl) hb
    exact .inr (addr_of_range (by omega) (by omega))

/-- **A leaf's writes keep what the copies keep**: a frame byte was data memory at the entry and none of the
runtime's; the slot is past the filled ones, inside the buffer, apart from the names' blocks. -/
theorem lim_kept (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hg : Bases m0 g) {j : Nat}
    (hpos : Pos m0 cs j g) {σ : RtState} {d d' : MachineData} {names : List Buf}
    {xs : List (BitVec 64 × Nat)} (hB : Made rt σ0 m0 cs σ d (g 20) names xs) (hn : names.length = j)
    {lim : List (Nat × Nat × Nat)} (hl : LimFR lim = true) {a : BitVec 64}
    (ha : InLim ((mk i regs words ret).envAt k g d') lim a) : ¬InRegions (kept (g 20) names) a := by
  have hC := ctx hpre hS
  have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
  have hnw := hbuf.2.1
  unfold NoWrap at hnw
  dsimp only at hnw
  rcases lim_data hpre hS hg hl ha with ⟨hm, ho⟩ | ⟨t, ht, rfl⟩
  · exact fun hin => not_made hB hm ho (kept_sub (by rw [hn]; exact hpos.1.le) hin)
  · have := hpos.1
    have hs : (g 22 + BitVec.ofNat 64 t).toNat = (g 20).toNat + (24 * j + t) := by
      rw [hpos.2.2.2.1, addr_add, toNat_add_ofNat _ _ (by have := hpos.1; omega)]
    rintro ⟨b, hb, hin⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [inRange_iff (by dsimp only; omega), hs] at hin
      dsimp only at hin
      omega
    · have hpw := made_pairwise hB
      rw [List.pairwise_append] at hpw
      have hap := (List.pairwise_cons.mp hpw.2.1).1 b hb
      have hbn := (made_live hB (List.mem_append_right _ (List.mem_cons_of_mem _ hb))).2.2.1
      unfold Apart at hap
      unfold NoWrap at hbn
      rw [inRange_iff hbn, hs] at hin
      dsimp only at hap
      have := hpos.1
      omega

/-- **The runtime across a leaf** that writes on the frame and the slot. -/
theorem rt_leaf (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own))
    {j : Nat} (hpos : Pos m0 cs j g) {σ : RtState} (hrt : RtOk rt σ0 m0 σ st.data)
    (hbuf : NewBlk σ0 m0 σ st.data (g 20) (24 * cs.length)) {Sy : SState} {st' : MachineState}
    (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwk : WriteOk 5 [1] (mk i regs words ret) lim = true) :
    RtOk rt σ0 m0 σ st'.data := by
  have hslot := slot_newBlk hpos hbuf
  refine rtOk_leaf (ctx hpre hS) hA (loop_std hpre hS (base0 hA mk_nstd) hpos) hm hw hwk hrt
    fun r hr b n hb => ?_
  have hr6 := regions_lt (B := (mk i regs words ret).toCut) hb
  obtain rfl : r = 5 := by have : (mk i regs words ret).rs.length = 6 := rfl; omega
  obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl) hb
  exact ⟨by decide, newBlk_gotApart hpre hslot, fun t ht => (hslot.2.2 t ht).2⟩

/-- **The copies across a leaf** that writes on the frame and the slot. -/
theorem made_leaf (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own))
    {j : Nat} (hpos : Pos m0 cs j g) {σ : RtState} {names : List Buf} {xs : List (BitVec 64 × Nat)}
    (hB : Made rt σ0 m0 cs σ st.data (g 20) names xs) (hn : names.length = j) {Sy : SState}
    {st' : MachineState} (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hwk : WriteOk 5 [1] (mk i regs words ret) lim = true) (hl : LimFR lim = true) :
    RtOk rt σ0 m0 σ st'.data ∧ Made rt σ0 m0 cs σ st'.data (g 20) names xs ∧
      SameOutside st.data.dmem st'.data.dmem (InLim ((mk i regs words ret).envAt k g st.data) lim) := by
  have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
  have hrt := rt_leaf hpre hS hA hpos hB.1 hbuf hm hw hwk
  have hs := hm.sameOutside_within hA.wf hw
  exact ⟨hrt, hB.frame hrt (hm.kept_ro hA.wf) hs fun p hp =>
    lim_kept hpre hS (base0 hA mk_nstd) hpos hB hn hl hp, hs⟩

/-- **The slot a leaf filled**: its words `cap`, `ptr` and `len`, a string of `s` in the buffer `⟨cap, ptr⟩`. -/
theorem slot_string {Sy : SState} {d : MachineData} {env : Env} (hm : Match env Sy d)
    (hb : env.regions[5]? = some (g 22, 24)) {j : Nat} (hpos : Pos m0 cs j g) {cap ptr len : Sym} {s : String}
    {p : BitVec 64} (hcap : (cap.eval env).toNat = s.utf8ByteSize)
    (hptr : ptr.eval env = p) (hlen : (len.eval env).toNat = s.utf8ByteSize)
    (w0 : ∀ t < 8, findWrite 5 (0 + t) Sy.mem = some (cap, t))
    (w8 : ∀ t < 8, findWrite 5 (8 + t) Sy.mem = some (ptr, t))
    (w16 : ∀ t < 8, findWrite 5 (16 + t) Sy.mem = some (len, t)) (h63 : s.utf8ByteSize < 2 ^ 63) (hp : p ≠ 0)
    (hby : BytesAt d.dmem p s.toUTF8.toList) :
    StringAt d.dmem (off (g 20) (24 * j)) ⟨s.utf8ByteSize, p⟩ s := by
  have e : off (g 20) (24 * j) = g 22 := hpos.2.2.2.1.symm
  have u0 := usize_wrote hm hb (by decide) w0
  have u8 := usize_wrote hm hb (by decide) w8
  have u16 := usize_wrote hm hb (by decide) w16
  rw [hcap] at u0
  rw [hptr] at u8
  rw [hlen] at u16
  have e0 : off (g 22) 0 = g 22 := by simp [off]
  rw [e0] at u0
  rw [e]
  exact ⟨u0, u8, u16, le_rfl, h63, hp, hby⟩

/-! ## The return -/

/-- **The return**: the buffer's words in the result, every name copied; then `NamedPost`. -/
theorem exit_post (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hstd : StdCut 80 5 [1] [] σ0 S m0 c g)
    (h1 : c.rs[1]? = some (5, 24)) {lim : List (Nat × Nat × Nat)} (hx : ExOk 80 [1] c lim = true)
    (hpc : st'.pc = retOf m0) (hrsp : rspOf st'.data = rspOf m0 + 8#64) (hsv : SavedRel (rtRel σ0.own) m0 st'.data)
    (hs : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out 80 [] σ0 S m0 q ∨ Unm m0 q))
    {σ : RtState} {names : List Buf} (hB : Made rt σ0 m0 cs σ st'.data (g 20) names [])
    (hlen : names.length = cs.length)
    (r0 : UsizeAt st'.data.dmem (reg m0 .rdi) cs.length)
    (r8 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) (g 20).toNat)
    (r16 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) cs.length) (h0 : g 20 ≠ 0) (h8 : (g 20).toNat % 8 = 0)
    (hdf : st'.data.df = false) : Done rt S σ0 cs m0 st' := by
  have hC := ctx hpre hS
  obtain ⟨-, -, -, -, hn0, h63, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  have hnw : NoWrap (reg m0 .rdi) 24 := (hall _ List.mem_cons_self).1.1
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hfr := exit_frame hC hA hstd (R := InRange (reg m0 .rdi) 24) (fun r hr b n hb t ht => by
    simp only [List.mem_singleton] at hr
    subst hr
    rw [Cut.regions_get, h1] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact inRange_add ht) hx hs
  obtain ⟨hrt, -, hstr, bs, hperm, hl, hnew⟩ := hB
  have hcap : cs.length ≠ 0 := by omega
  have hblk : (⟨cs.length, g 20⟩ : Buf).block 24 = [(g 20, 24 * cs.length)] := by simp [Buf.block, hcap]
  rw [List.nil_append] at hperm
  refine .inl ⟨hpc, hrsp, σ, ⟨cs.length, g 20⟩, names,
      ⟨rtPost_saved hsv fun _ h => h, hrt.1.1, hrt.1.2.1, hfr.mono fun a h => ?_,
    fun p ho => (hrt.2 p ho).elim .inl fun hu => .inr (.inl hu), hrt.1.2.2, hrt.threads⟩,
    ⟨⟨r0, r8, r16, le_rfl, show cs.length < 2 ^ 63 by omega, h0, h8⟩, hlen, fun j hj hj' => hstr j hj' hj⟩,
        ⟨fun b hb => ?_, ?_, ?_⟩,
    fun p ⟨r, hr, hp⟩ ho => ?_, hdf, hrt.hole⟩
  · rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · rw [hblk] at hb
    exact handed_of hC (hnew b (hperm.symm.subset hb)) (Kept.refl _)
  · rw [hblk]
    have hd := hrt.1.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hl] at hd
    exact (hperm.pairwise_iff fun {x y} (h : Apart x.1 x.2 y.1 y.2) => by
      unfold Apart at h ⊢; omega).1 (List.pairwise_append.mp hd).1
  · rw [hblk, hl]
    exact hperm.append_right _
  · rw [List.mem_singleton] at hr
    subst hr
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hp
    obtain ⟨t, ht, rfl⟩ := addr_of_range hp.1 hp.2
    exact mine_not_own hrt (res_mine hpre hS ht) ho

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
