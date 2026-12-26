module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Facts
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `from_iter<F192>`: what every cut shares

Every cut's first five regions are `rs0`: the frame (ghost 17, 56 bytes), the result (5, 24), the iterator (4,
24), `malloc`'s GOT slot (18, 8) and the table (19, 16), the last two label regions (`labsAt`); its dirty ranges
are on the frame's first 48 bytes or on born regions (`DirtyOk`). Here: their bases (`base0`), what each region of
the five is (`reg0_mine`), a byte the function only reads as at the entry (`mine_kept`), and the return (`exit_post`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees (FPre Out objAddrs)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars' [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) :
    (c.envAt k g d).vars j = g j := rfl

/-- The ranges `lim` of a return's writes and the cut's dirty ranges: on the frame's first 48 bytes, on the
result, or on a born region, each within its region. -/
def ExOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q =>
    (q.1 == 0 && decide (q.2.2 ≤ 48) || q.1 == 1 && decide (q.2.2 ≤ 24) || c.born.contains q.1) &&
      decide (q.2.2 ≤ sizeAt c.toCut q.1)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 5) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 5) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 48 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi ∧
      g 18 = gotAddr "malloc" ∧ g 19 = tabAddr := by
  have hl : c.labels = labsAt := by simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labsAt.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h3 := hlab (gotLabel "malloc") 3 rfl
  have h4 := hlab ".LCPI385_0" 4 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 4) (by decide))] at h4
  exact ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, hA.fixed.regs .rsi, h3, h4⟩

/-- The frame region. -/
theorem region0 (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
  rw [region_get hc (by decide), ← (base0 hA hc).1]
  rfl

/-- **The regions `1` to `4`** are bytes the function only reads. -/
theorem reg0_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 5) (hi0 : 0 < i) {b : BitVec 64} {n : Nat}
    (h : (c.envAt k g d).regions[i]? = some (b, n)) : ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j) := by
  obtain ⟨-, h5, h4, h18, h19⟩ := base0 hA hc
  rw [region_get hc hi] at h
  match i, hi, hi0 with
  | 1, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]; exact fun j hj => res_mine hpre hj
  | 2, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h4]; exact fun j hj => it_mine hpre hj
  | 3, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h18]; exact fun j hj => got_mine hpre hj
  | 4, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h19]; exact fun j hj => tab_mine hpre hj

/-- A byte of the frame region's first `48` bytes is on the scratch stack, its 56 a frame byte. -/
theorem frame_byte (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {a : BitVec 64} {lo hi : Nat}
    (hhi : hi ≤ 56) (h1 : (rspOf m0 - BitVec.ofNat 64 48).toNat + lo ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0 - BitVec.ofNat 64 48).toNat + hi) :
    Frm m0 a ∧ (hi ≤ 48 → scratch m0 S a) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [hlo] at h1 h2
  refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A dirty byte** is a frame byte, outer memory or not data memory at the entry. -/
theorem dirty_cases (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : Frm m0 a ∨ Ou σ0 S m0 a ∨ Unm m0 a := by
  simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with ⟨h0, -⟩ | hborn
  · rw [h0, Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hA.fixed.base_eq] at h1 h2
    exact .inl (frame_byte hpre hS (lo := q.2.1) (hi := q.2.2) hsz h1 h2).1
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  have hu : ¬Unm m0 a := fun hu => ha.not_blk (.inr hu)
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA hc h with h | h | h
    · exact ha.not_frm hpre hS h
    · exact ha.not_out hpre h
    · exact hu h
  · exact h.elim ha.2.1 hu
  · exact ha.not_out hpre h
  · exact hu h

/-- A byte the function may write when the runtime is at `σ1`: none of its, none of its GOT slots'. -/
def Safe (σ1 : RtState) (a : BitVec 64) : Prop :=
  ¬σ1.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

/-- A frame byte may be written. -/
theorem frm_safe (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {σ1 : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ1 d) {a : BitVec 64} (h : Frm m0 a) : Safe σ1 a := by
  have hs := frm_stack hpre hS h
  obtain ⟨hm, ho⟩ := stack_ok hpre hs
  refine ⟨fun h1 => (hrt.2.2 a h1).elim ho fun hu => ?_, fun l hl i hi he => ?_⟩
  · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  · exact (pre_parts hpre).1.2.2.2.2.2 l hl i hi (he ▸ hs)

/-- A byte of the result may be written. -/
theorem res_safe (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {σ1 : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ1 d) {j : Nat} (hj : j < 24) : Safe σ1 (reg m0 .rdi + BitVec.ofNat 64 j) := by
  have hmi := res_mine hpre hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨⟨hnw, -⟩, -, hg⟩ := hall _ (List.mem_cons_self ..)
  refine ⟨fun h1 => (hrt.2.2 _ h1).elim hmi.2.1 fun hu => hmi.not_blk (.inr hu), fun l hl i hi he => ?_⟩
  refine hg l hl i hi ?_
  rw [← he, inRange_nat hnw, toNat_off hnw hj]
  omega

/-- **The return**: from a cut whose dirty ranges and the leaf's writes lie on the frame's first 48 bytes, the
result or born regions whose bytes may be written, the contract's return with the runtime at `σ1`. -/
theorem exit_post (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {S' : SState}
    {st' : MachineState} {lim : List (Nat × Nat × Nat)} (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 48 c.toCut S' (.var 16) lim = true) (hx : ExOk c lim = true) {σ1 : RtState}
    (hrt : RtAt rt σ0 m0 σ1 st.data) (hdf : st.data.df = false)
    (hborn : ∀ q ∈ lim, q.1 ∈ c.born → ∀ a, InLim (c.envAt k g st.data) [q] a → Safe σ1 a) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧ RtAt rt σ0 m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (InRange (reg m0 .rdi) 24) m0 st'.data := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl := ProverAsm.Bus.X64.LayoutTables.exitOk_within hok
  have hso := hm.sameOutside_within hA.wf hwl
  have h5 := (base0 hA hc).2.1
  simp only [ExOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_eq_mem] at hx
  -- what a range of the cut or the leaf is
  have hcase : ∀ q ∈ c.dirty ++ lim, ∀ a, InLim (c.envAt k g st.data) [q] a →
      (Frm m0 a ∧ scratch m0 S a) ∨ InRange (reg m0 .rdi) 24 a ∨
        (q.1 ∈ c.born ∧ (Ou σ0 S m0 a ∨ Unm m0 a)) := by
    intro q hq a hin
    obtain ⟨q', hq', b, sz, hb, ha1, ha2⟩ := hin
    rw [List.mem_singleton] at hq'
    subst q'
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    obtain ⟨hr, hsz⟩ := hx q hq
    rw [sizeAt_of hb'] at hsz
    have hnw := hA.wf.noWrap q.1 b sz hb
    rcases hr with (⟨h0, hq48⟩ | ⟨h1', hq24⟩) | hbo
    · rw [h0, region0 hA hc] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hf, hs⟩ := frame_byte hpre hS (lo := q.2.1) (hi := q.2.2) (by omega) ha1 ha2
      exact .inl ⟨hf, hs hq48⟩
    · rw [h1', region_get hc (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5] at ha1 ha2 hnw
      exact .inr (.inl ((inRange_nat hnw).mpr ⟨by omega, by omega⟩))
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      refine .inr (.inr ⟨hbo, ?_⟩)
      rcases hA.born q.1 hbo b sz hb' i hi with h | h
      · exact .inl h
      · exact .inr (by unfold Unm; rw [h]; rfl)
  have hsafe : ∀ a, InLim (c.envAt k g st.data) lim a → Safe σ1 a := by
    intro a ⟨q, hq, hrest⟩
    have hin : InLim (c.envAt k g st.data) [q] a := ⟨q, List.mem_singleton_self _, hrest⟩
    rcases hcase q (List.mem_append_right _ hq) a hin with ⟨hf, -⟩ | hr | ⟨hbo, -⟩
    · exact frm_safe hpre hS hrt hf
    · have hnw : NoWrap (reg m0 .rdi) 24 :=
        ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).1.1
      obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hnw hr
      exact res_safe hpre hrt hj
    · exact hborn q hq hbo a hin
  have hrt' : RtAt rt σ0 m0 σ1 st'.data :=
    hrt.frame hso (hm.kept_ro hA.wf) (fun a h => (hsafe a h).1) fun l hl i hi h => (hsafe _ h).2 l hl i hi rfl
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨rtPost_saved h3 fun _ h => h, hrt'.1, hrt'.2.1.1, h4.mono fun a h => ?_, fun a ha => ?_,
    hrt'.last⟩⟩
  · rcases h with h | h | h | h
    · obtain ⟨q, hq, hrest⟩ := h
      rcases hcase q hq a ⟨q, List.mem_singleton_self _, hrest⟩ with ⟨-, hs⟩ | hr | ⟨-, h | h⟩
      · exact .inr (.inl hs)
      · exact .inr (.inr (.inl hr))
      · exact (out_cases hpre h).elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr (.inr h))
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · exact (out_cases hpre h).elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
