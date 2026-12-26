module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Next

/-!
# `quicksort`: from the entry to the small sort

The entry (`entry_at`), then `c0` to `c2`, which place the stack argument, the closure `e` and the
captured `sizes`' pointer and length `c` (`Clo`), then the small sort's head `ss` when the slice has
at most `32` words (`small_head`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

/-- The closure's regions' bases: the GOT slot, the stack argument, `e`, `c`; `c` as ghost 42 too. -/
def Clo [Kraken.Labels] (m0 : MachineData) (e c : BitVec 64) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = rspOf m0 + 8#64 ∧ g 20 = e ∧ g 21 = c ∧ g 42 = c

/-- The small sort's facts: the closure's regions, `v` (ghost 22) holding `xs`, its length `n`
(ghost 23) at most `32`. -/
def PS [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Clo m0 e c g ∧ g 22 = reg m0 .rdi ∧ g 23 = reg m0 .rsi ∧ xs.length ≤ 32 ∧
    UsizesAt d.dmem (reg m0 .rdi) xs

theorem frameCut_entry : FrameCut entry := ⟨rfl, fun q hq => by cases hq⟩
theorem frameCut_c0 : FrameCut c0 := ⟨rfl, fun q hq => by simpa [c0] using hq⟩
theorem frameCut_c1 : FrameCut c1 := ⟨rfl, fun q hq => by simpa [c1] using hq⟩
theorem frameCut_c2 : FrameCut c2 := ⟨rfl, fun q hq => by simpa [c2] using hq⟩
theorem frameCut_ss : FrameCut ss := ⟨rfl, fun q hq => by simpa [ss] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The stack argument: 136 above the frame's base. -/
theorem frame136 (x : BitVec 64) : x - BitVec.ofNat 64 128 + BitVec.ofInt 64 136 = x + 8#64 := by
  rw [show BitVec.ofInt 64 136 = BitVec.ofNat 64 128 + 8#64 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 128 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_18 : g0 m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

/-- The GOT slot's region: read only, the function's own bytes. -/
theorem got_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} (h1 : 1 ∈ B.ro)
    (h1' : 1 ∉ B.born) : RegionOk σ S m0 B 1 (gotAddr "memcpy") 8 := by
  obtain ⟨hgot, -⟩ := pre_got hpre
  exact .inr (.inl ⟨h1, h1', by decide, (hgot.1 "memcpy" (List.mem_singleton_self _)).2.1,
    fun i hi => got_mine hpre (by simp [runtimeSyms]) hi⟩)

/-- A region of the function's own bytes from the precondition, read only. -/
theorem mine_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {r : Nat}
    {x : BitVec 64 × Nat} (hx : x ∈ rsMine sizes sp e c m0) (hn : 0 < x.2) (hr : r ∈ B.ro)
    (hr' : r ∉ B.born) : RegionOk σ S m0 B r x.1 x.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := pre_parts hpre
  exact .inr (.inl ⟨hr, hr', hn, (hreg x (by simp [hx])).1.1, fun i hi => mine_pre hpre hx hi⟩)

omit [Host] in
/-- The frame's region. -/
theorem frame_regionOk {B : Cut2} (h0 : 0 ∉ B.ro) (h0' : 0 ∉ B.born) :
    RegionOk σ S m0 B 0 (rspOf m0 - BitVec.ofNat 64 128) 136 :=
  .inl ⟨rfl, h0, h0', rfl, rfl⟩

/-- **The first five regions** of a cut whose regions start with `rs0`: the frame, the GOT slot,
the stack argument, `e`, `c`. -/
theorem rs0_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hrs : B.rs.take 5 = rs0) (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro)
    (hb : 0 ∉ B.born ∧ 1 ∉ B.born ∧ 2 ∉ B.born ∧ 3 ∉ B.born ∧ 4 ∉ B.born)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hc : Clo m0 e c g) {r : Nat} (hr : r < 5)
    {b : BitVec 64} {n : Nat} (hbr : (B.regions g)[r]? = some (b, n)) : RegionOk σ S m0 B r b n := by
  obtain ⟨e18, e19, e20, e21, -⟩ := hc
  have hget : (B.regions g)[r]? = (rs0[r]?).map fun p => (g p.1, p.2) := by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hrs]
  rw [hget] at hbr
  match r, hr, hbr with
  | 0, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e17]; exact frame_regionOk hro.1 hb.1
  | 1, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e18]; exact got_ok hpre hro.2.1 hb.2.1
  | 2, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e19]; exact mine_ok hpre (x := (rspOf m0 + 8#64, 8)) (by simp [rsMine]) (by simp)
      hro.2.2.1 hb.2.2.1
  | 3, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e20]; exact mine_ok hpre (x := (e, 8)) (by simp [rsMine]) (by simp) hro.2.2.2.1 hb.2.2.2.1
  | 4, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e21]; exact mine_ok hpre (x := (c, 16)) (by simp [rsMine]) (by simp) hro.2.2.2.2 hb.2.2.2.2

/-- **The regions of a cut with the regions `rs0` only.** -/
theorem rs0_regsOk (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hrs : B.rs = rs0) (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro ∧ 4 ∈ B.ro)
    (hb : B.born = []) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hc : Clo m0 e c g) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r _ _ _ _ _ _ hr => by rw [hb] at hr; cases hr⟩
  have hr : r < 5 := by
    rw [Cut.regions_get, hrs] at hbr
    by_contra h
    rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hbr
    cases hbr
  exact rs0_ok hpre (by rw [hrs]; rfl) hro (by simp [hb]) e17 hc hr hbr

/-- **At the entry.** -/
theorem entry_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) :
    At2 k m0 128 (Out σ S m0) (Hv m0) entry
      (Pq rt σ S m0 entry (fun g _ => g 18 = gotAddr "memcpy")) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hdf⟩ := pre_parts hpre
  obtain ⟨hgot, -⟩ := pre_got hpre
  have hreg : RegsOk σ S m0 entry (g0 m0) := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [g0_17]; exact frame_regionOk (by decide) (by decide)
    | 1, hbr =>
      have hbr' : (g0 m0 18, 8) = (b, n) := Option.some.inj hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
      rw [g0_18]; exact got_ok hpre (by decide) (by decide)
    | r + 2, hbr => cases hbr
  have hba : BornApart entry (g0 m0) := fun r _ _ _ _ _ _ hr => by cases hr
  have hfr := fresh_of hpre hS (p := 0) (d := m0) (Kept.toRel fun _ h => h) hreg hba
  have hwf : (entry.envAt k (g0 m0) m0).WFRo :=
    ⟨fun r b n hb => (hfr r (Nat.zero_le _) b n hb).2.1,
      fun r b n hb => (hfr r (Nat.zero_le _) b n hb).1,
      fun r r' b b' n n' hro hne hb hb' => (hfr r (Nat.zero_le _) b n hb).2.2.1 r' b' n' (Ne.symm hne)
        hb' (.inl hro)⟩
  exact At2.entry2 hwf
    (entryGot_words (rest := []) (syms := syms) (ret := 0)
      (fun _ hl _ hi => hgot.byte hl hi))
    (fun r b n hr i hi => (hfr r (Nat.zero_le _) b n hr).2.2.2.1 (by
      match r, hr with
      | 0, _ => decide
      | 1, _ => decide
      | r + 2, hr => cases hr) i hi)
    ⟨hdf, hpre.1.2.1, hreg, hba, g0_18⟩

/-! ## The closure's words -/

theorem base_of {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat}
    (h : B.rs[r]? = some (j, n)) : (B.envAt k g d).base r = g j := by
  refine Env.base_eq (n := n) ?_
  show (B.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

/-- The stack argument's word, `e`, from its region (2). -/
theorem load_e (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[2]? = some (19, 8)) (e19 : g 19 = rspOf m0 + 8#64)
    (hk : Keeps σ S m0 d.dmem) : (B.envAt k g d).load 2 0 8 = e := by
  have hu := stackArg_of hpre hk
  rw [show rspOf m0 + 8#64 = rspOf m0 + 8#64 + BitVec.ofNat 64 0 by simp, ← e19] at hu
  rw [Coarsen.load_usize (n := 8) (by show (B.regions g)[2]? = _; rw [Cut.regions_get, hr]; rfl) hu,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `e`'s word, `c`, from its region (3). -/
theorem load_c (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[3]? = some (20, 8)) (e20 : g 20 = e)
    (hk : Keeps σ S m0 d.dmem) : (B.envAt k g d).load 3 0 8 = c := by
  have hu := (clos_of hpre hk).1
  rw [show e = e + BitVec.ofNat 64 0 by simp, ← e20] at hu
  rw [Coarsen.load_usize (n := 8) (by show (B.regions g)[3]? = _; rw [Cut.regions_get, hr]; rfl) hu,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `c`'s first word, `sizes`' address, from its region (4). -/
theorem load_sp (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[4]? = some (21, 16)) (e21 : g 21 = c)
    (hk : Keeps σ S m0 d.dmem) : (B.envAt k g d).load 4 0 8 = sp := by
  have hu := (clos_of hpre hk).2.1
  rw [show c = c + BitVec.ofNat 64 0 by simp, ← e21] at hu
  rw [Coarsen.load_usize (n := 16) (by show (B.regions g)[4]? = _; rw [Cut.regions_get, hr]; rfl) hu,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `c`'s second word, `sizes`' length, from its region (4). -/
theorem load_slen (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[4]? = some (21, 16)) (e21 : g 21 = c)
    (hk : Keeps σ S m0 d.dmem) : (B.envAt k g d).load 4 8 8 = BitVec.ofNat 64 sizes.length := by
  have hu := (clos_of hpre hk).2.2.1
  rw [← e21] at hu
  exact Coarsen.load_usize (n := 16) (by show (B.regions g)[4]? = _; rw [Cut.regions_get, hr]; rfl) hu

/-- **The closure's aliases** at a cut whose regions start with `rs0`. -/
theorem clos2_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hrs : B.rs.take 5 = rs0) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (hc : Clo m0 e c g) (hk : Keeps σ S m0 d.dmem) :
    ∀ q ∈ clos2, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, e19, e20, e21, e42⟩ := hc
  have hr : ∀ r < 5, B.rs[r]? = rs0[r]? := fun r hr => by rw [← List.getElem?_take_of_lt hr, hrs]
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  intro q hq
  simp only [clos2, clos, stackA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show (B.envAt k g d).base 0 + BitVec.ofInt 64 136 = _
    rw [base_of (hr 0 (by decide)), base_of (hr 2 (by decide)), e17, e19, frame136]
    exact (BitVec.add_zero _).symm
  · show (B.envAt k g d).load 2 0 8 = _
    rw [load_e hpre (hr 2 (by decide)) e19 hk, base_of (hr 3 (by decide)), e20, z0, BitVec.add_zero]
  · show (B.envAt k g d).load 3 0 8 = _
    rw [load_c hpre (hr 3 (by decide)) e20 hk, base_of (hr 4 (by decide)), e21, z0, BitVec.add_zero]
  · show g 42 = _
    rw [base_of (hr 4 (by decide)), e21, e42, z0, BitVec.add_zero]

/-- **`v`'s and the scratch's bytes across a leaf** from a cut with no born region. -/
theorem vs_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut A)
    (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) {a : BitVec 64} (ha : VS m0 a) :
    st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h => by
    rw [writable, hb, List.map_nil] at h
    exact (VS.ok hpre ha).2.1 (dirty_frame hA hc h |>.ok hpre hS).1

/-- `v` holds `xs` after a leaf from a cut with no born region where it did. -/
theorem v_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut A)
    (hb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) (hv : UsizesAt st.data.dmem (reg m0 .rdi) xs) :
    UsizesAt st'.data.dmem (reg m0 .rdi) xs := by
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hnw := (v_region hpre).1.1
  unfold NoWrap at hnw
  refine StackOffsets.UsizesAt.of_eq hv fun i hi => vs_leaf hpre hS hA hc hb hm hw (.inl ?_)
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega), hn]
  omega

/-- The facts at `c0`: the GOT slot, the stack argument, `v` holding `xs`. -/
def P0 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = rspOf m0 + 8#64 ∧ UsizesAt d.dmem (reg m0 .rdi) xs

/-- The facts at `c1`: `c0`'s and `e`. -/
def P1 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P0 m0 xs g d ∧ g 20 = e

/-- The facts at `c2`: the closure's regions, `v` holding `xs`. -/
def P2 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Clo m0 e c g ∧ UsizesAt d.dmem (reg m0 .rdi) xs

/-- **From the entry to `c0`.** -/
theorem entry_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) c0 (Pq rt σ S m0 c0 (P0 m0 xs)) g st (rtRel σ.own))
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ.own)
  let E := entry.envAt k (g0 m0) m0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σC0 E, ?_⟩, trivial⟩
  obtain ⟨hww, -⟩ := ww_of_edgeOkF okEC0
  set g' := gOf σC0 E with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := g0_17 (m0 := m0)
  have e18 : g' 18 = gotAddr "memcpy" := g0_18 (m0 := m0)
  have e19 : g' 19 = rspOf m0 + 8#64 := by
    show E.base 0 + BitVec.ofInt 64 136 = _
    rw [Env.base_eq (show E.regions[0]? = some (g0 m0 17, 136) from rfl), g0_17, frame136]
  have hreg : RegsOk σ S m0 c0 g' := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact frame_regionOk (by decide) (by decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact got_ok hpre (by decide) (by decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e19]; exact mine_ok hpre (x := (rspOf m0 + 8#64, 8)) (by simp [rsMine]) (by simp)
        (by decide) (by decide)
    | r + 3, hbr => cases hbr
  refine next_at hpre hS hA frameCut_entry frameCut_c0 (by decide) hm hpc okEC0 hreg
    (fun r _ _ _ _ _ _ hr => by cases hr) (fun q hq => ?_) (fun q hq => by cases hq)
    ⟨e18, e19, v_leaf hpre hS hA frameCut_entry rfl hm hww (pre_parts hpre).2.1⟩
  simp only [c0, stackA, List.mem_singleton] at hq
  subst hq
  show (c0.envAt k g' st'.data).base 0 + BitVec.ofInt 64 136 =
    (c0.envAt k g' st'.data).base 2 + BitVec.ofInt 64 0
  rw [Env.base_eq (show (c0.envAt k g' st'.data).regions[0]? = some (g' 17, 136) from rfl),
    Env.base_eq (show (c0.envAt k g' st'.data).regions[2]? = some (g' 19, 8) from rfl), e17, e19,
    frame136, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **From `c0` to `c1`**: `e`, the stack argument's word. -/
theorem c0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) c0 (Pq rt σ S m0 c0 (P0 m0 xs)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) c1 (Pq rt σ S m0 c1 (P1 m0 xs e)) g st (rtRel σ.own)) st := by
  obtain ⟨-, -, -, -, e18, e19, hv⟩ := hA.p
  have e17 := base17 hA
  let E := c0.envAt k g st.data
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σC1 E, ?_⟩, trivial⟩
  obtain ⟨hww, -⟩ := ww_of_edgeOkF okC0C1
  have hk' := keeps_leaf hpre hS hA frameCut_c0 (fun r hr => by cases hr) hm hww
  set g' := gOf σC1 E with hg'
  have e20 : g' 20 = e := load_e hpre rfl e19 (keeps_at hpre hS hA frameCut_c0)
  have e17' : g' 17 = _ := e17
  have e18' : g' 18 = _ := e18
  have e19' : g' 19 = _ := e19
  have hreg : RegsOk σ S m0 c1 g' := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact e17' ▸ frame_regionOk (by decide) (by decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact e18' ▸ got_ok hpre (by decide) (by decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact e19' ▸ mine_ok hpre (x := (rspOf m0 + 8#64, 8)) (by simp [rsMine]) (by simp)
        (by decide) (by decide)
    | 3, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact e20 ▸ mine_ok hpre (x := (e, 8)) (by simp [rsMine]) (by simp) (by decide) (by decide)
    | r + 4, hbr => cases hbr
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  refine next_at hpre hS hA frameCut_c0 frameCut_c1 (by decide) hm hpc okC0C1 hreg
    (fun r _ _ _ _ _ _ hr => by cases hr) (fun q hq => ?_) (fun q hq => by cases hq)
    ⟨⟨e18, e19, v_leaf hpre hS hA frameCut_c0 rfl hm hww hv⟩, e20⟩
  simp only [c1, stackA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · show (c1.envAt k g' st'.data).base 0 + BitVec.ofInt 64 136 = g' 19 + BitVec.ofInt 64 0
    rw [base_of (B := c1) rfl, e17', e19', frame136]
    exact (BitVec.add_zero _).symm
  · show (c1.envAt k g' st'.data).load 2 0 8 = g' 20 + BitVec.ofInt 64 0
    rw [load_e hpre rfl e19' hk', e20, z0, BitVec.add_zero]

/-- **From `c1` to `c2`**: `c`, `e`'s word. -/
theorem c1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) c1 (Pq rt σ S m0 c1 (P1 m0 xs e)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) c2 (Pq rt σ S m0 c2 (P2 m0 xs e c)) g st (rtRel σ.own)) st := by
  obtain ⟨-, -, -, -, ⟨e18, e19, hv⟩, e20⟩ := hA.p
  have e17 := base17 hA
  let E := c1.envAt k g st.data
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σC2 E, ?_⟩, trivial⟩
  obtain ⟨hww, -⟩ := ww_of_edgeOkF okC1C2
  have hk' := keeps_leaf hpre hS hA frameCut_c1 (fun r hr => by cases hr) hm hww
  set g' := gOf σC2 E with hg'
  have e21 : g' 21 = c := load_c hpre rfl e20 (keeps_at hpre hS hA frameCut_c1)
  have hclo : Clo m0 e c g' := ⟨e18, e19, e20, e21, e21⟩
  have e17' : g' 17 = _ := e17
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := c2) (g := g') rfl (by decide) rfl e17' hclo
  exact next_at hpre hS hA frameCut_c1 frameCut_c2 (by decide) hm hpc okC1C2 hreg hba
    (clos2_al hpre rfl e17' hclo hk') (fun q hq => by cases hq)
    ⟨hclo, v_leaf hpre hS hA frameCut_c1 rfl hm hww hv⟩

/-- **From `c2` to the small sort**, for at most `32` words. -/
theorem c2_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    (hN : xs.length ≤ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) c2 (Pq rt σ S m0 c2 (P2 m0 xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PS m0 xs e c)) g st (rtRel σ.own)) st := by
  obtain ⟨-, -, -, -, hclo, hv⟩ := hA.p
  have e17 := base17 hA
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have e4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  let E := c2.envAt k g st.data
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => .done _ ⟨gOf σSs E, ?_⟩, trivial⟩
  · -- 33 words or more: not here
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits, BitVec.setWidth_eq] at h
    rw [show E.vars 4 = g 4 from rfl, e4] at h
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact absurd (by rw [hn]; exact Nat.lt_of_le_of_lt hN (by decide)) h
  obtain ⟨hww, -⟩ := ww_of_edgeOkF okC2Ss
  have hk' := keeps_leaf hpre hS hA frameCut_c2 (fun r hr => by cases hr) hm hww
  set g' := gOf σSs E with hg'
  obtain ⟨e18, e19, e20, e21, e42⟩ := hclo
  have hclo' : Clo m0 e c g' := ⟨e18, e19, e20, e21, e42⟩
  have e17' : g' 17 = _ := e17
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := ss) (g := g') rfl (by decide) rfl e17' hclo'
  exact next_at hpre hS hA frameCut_c2 frameCut_ss (by decide) hm hpc okC2Ss hreg hba
    (clos2_al hpre rfl e17' hclo' hk') (fun q hq => by cases hq)
    ⟨hclo', hA.fixed.regs .rdi, e4, hN, v_leaf hpre hS hA frameCut_c2 rfl hm hww hv⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
