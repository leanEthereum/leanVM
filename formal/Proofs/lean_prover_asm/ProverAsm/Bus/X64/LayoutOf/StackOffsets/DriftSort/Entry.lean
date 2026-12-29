module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Facts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.WalksR
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Entry

/-!
# `drift::sort`: from the entry to `c1`

The entry (`ScratchSort.entry_at`), then `c0` and `c1`, which place the closure `e` (R9) and the
captured `sizes`' pointer and length `c` (`Clo`). Every later cut has these four regions first
(`rs0_regsOk`) and reaches the closure by the aliases `clos` (`clos_al`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ScratchSort (Base VS Hv Mine Keeps BornApart RegionOk base_of)

set_option Elab.async false

@[expose] public section

/-- The closure's regions' bases: the GOT slot, `e` (the entry's R9), `c`. -/
def Clo [Kraken.Labels] (m0 : MachineData) (c : BitVec 64) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = reg m0 .r9 ∧ g 20 = c

theorem frameCut_c0 : FrameCut c0 := ⟨rfl, fun q hq => by simpa [c0] using hq⟩
theorem frameCut_c1 : FrameCut c1 := ⟨rfl, fun q hq => by simpa [c1] using hq⟩

/-- The facts at `c0`: the GOT slot, `e`, `v` holding `xs`. -/
def P0 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = reg m0 .r9 ∧ UsizesAt d.dmem (reg m0 .rdi) xs

/-- The facts at `c1`: the closure's regions, `v` holding `xs`. -/
def P1 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Clo m0 c g ∧ UsizesAt d.dmem (reg m0 .rdi) xs

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- `e`'s word, `c`, from its region (2). -/
theorem load_c (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[2]? = some (19, 8)) (e19 : g 19 = reg m0 .r9)
    (hk : Keeps σ S m0 d.dmem) : (B.envAt k g d).load 2 0 8 = c := by
  have hu := (clos_of hpre hk).1
  rw [show reg m0 .r9 = reg m0 .r9 + BitVec.ofNat 64 0 by simp, ← e19] at hu
  rw [Coarsen.load_usize (n := 8) (by show (B.regions g)[2]? = _; rw [Cut.regions_get, hr]; rfl) hu,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The first four regions** of a cut whose regions start with `rs0`: the frame, the GOT slot,
`e`, `c`. -/
theorem rs0_ok (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hrs : B.rs.take 4 = rs0) (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro)
    (hb : 0 ∉ B.born ∧ 1 ∉ B.born ∧ 2 ∉ B.born ∧ 3 ∉ B.born)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 816) (hc : Clo m0 c g) {r : Nat} (hr : r < 4)
    {b : BitVec 64} {n : Nat} (hbr : (B.regions g)[r]? = some (b, n)) :
    RegionOk 816 σ S m0 B r b n := by
  obtain ⟨e18, e19, e20⟩ := hc
  have hget : (B.regions g)[r]? = (rs0[r]?).map fun p => (g p.1, p.2) := by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hrs]
  rw [hget] at hbr
  match r, hr, hbr with
  | 0, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e17]; exact ScratchSort.frame_regionOk hro.1 hb.1
  | 1, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e18]; exact ScratchSort.got_ok (pre_base hpre) hro.2.1 hb.2.1
  | 2, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e19]; exact ScratchSort.mine_ok (pre_base hpre) (x := (reg m0 .r9, 8)) (by simp [rsMine]) (by simp)
      hro.2.2.1 hb.2.2.1
  | 3, _, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e20]; exact ScratchSort.mine_ok (pre_base hpre) (x := (c, 16)) (by simp [rsMine]) (by simp)
      hro.2.2.2 hb.2.2.2

/-- **The regions of a cut with the regions `rs0` only.** -/
theorem rs0_regsOk (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    (hrs : B.rs = rs0) (hro : 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro)
    (hb : B.born = []) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 816) (hc : Clo m0 c g) :
    RegsOk σ S m0 B g ∧ BornApart B g := by
  refine ⟨fun r b n hbr => ?_, fun r _ _ _ _ _ _ hr => by rw [hb] at hr; cases hr⟩
  have hr : r < 4 := by
    rw [Cut.regions_get, hrs] at hbr
    by_contra h
    rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hbr
    cases hbr
  exact rs0_ok hpre (by rw [hrs]; rfl) hro (by simp [hb]) e17 hc hr hbr

/-- **The closure's aliases** at a cut whose regions start with `rs0`. -/
theorem clos_al (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hrs : B.rs.take 4 = rs0) (hc : Clo m0 c g) (hk : Keeps σ S m0 d.dmem)
    (e9 : g 9 = reg m0 .r9) :
    ∀ q ∈ clos, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, e19, e20⟩ := hc
  have hr : ∀ r < 4, B.rs[r]? = rs0[r]? := fun r hr => by rw [← List.getElem?_take_of_lt hr, hrs]
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  intro q hq
  simp only [clos, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g 9 = _
    rw [base_of (hr 2 (by decide)), e19, e9, z0, BitVec.add_zero]
  · show (B.envAt k g d).load 2 0 8 = _
    rw [load_c hpre (hr 2 (by decide)) e19 hk, base_of (hr 3 (by decide)), e20, z0, BitVec.add_zero]
  · show g 20 = _
    rw [base_of (hr 3 (by decide)), z0, BitVec.add_zero]

/-- **From the entry to `c0`.** -/
theorem entry_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 816 (Out σ S m0) (Hv m0) c0 (Pq rt σ S m0 c0 (P0 m0 xs)) g st (rtRel σ.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hb := pre_base hpre
  have hA := (ScratchSort.entry_at (k := k) hb hS).toRel (rel := rtRel σ.own)
  let E := entry.envAt k (ScratchSort.g0 816 m0) m0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σC0 E, ?_⟩, trivial⟩
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okEC0
  set g' := gOf σC0 E with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 816 := ScratchSort.g0_17 (F := 816) (m0 := m0)
  have e18 : g' 18 = gotAddr "memcpy" := ScratchSort.g0_18 (F := 816) (m0 := m0)
  have e19 : g' 19 = reg m0 .r9 := ScratchSort.g0_reg (F := 816) (m0 := m0) .r9
  have hreg : RegsOk σ S m0 c0 g' := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact ScratchSort.frame_regionOk (by decide) (by decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact ScratchSort.got_ok hb (by decide) (by decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e19]; exact ScratchSort.mine_ok hb (x := (reg m0 .r9, 8)) (by simp [rsMine]) (by simp) (by decide) (by decide)
    | r + 3, hbr => cases hbr
  refine ScratchSort.next_at hb hS hA ⟨rfl, fun q hq => by simp [Cut2.entryGot, Cut2.entry] at hq⟩
    frameCut_c0 (by decide) hm hpc okEC0 hreg (fun r _ _ _ _ _ _ hr => by cases hr) (fun q hq => ?_)
    (fun q hq => by cases hq)
    ⟨e18, e19, ScratchSort.v_leaf hb hS hA ⟨rfl, fun q hq => by simp [Cut2.entryGot, Cut2.entry] at hq⟩
      rfl hm hww rfl hpre.2.1⟩
  simp only [c0, List.mem_singleton] at hq
  subst hq
  show g' 9 = (c0.envAt k g' st'.data).base 2 + BitVec.ofInt 64 0
  rw [base_of (B := c0) (r := 2) (j := 19) (n := 8) rfl, e19, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]
  exact ScratchSort.g0_reg (F := 816) (m0 := m0) .r9

/-- **From `c0` to `c1`**: `c`, `e`'s word. -/
theorem c0_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) c0 (Pq rt σ S m0 c0 (P0 m0 xs)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 816 (Out σ S m0) (Hv m0) c1 (Pq rt σ S m0 c1 (P1 m0 xs c)) g st (rtRel σ.own)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, e18, e19, hv⟩ := hA.p
  have e17 := ScratchSort.base17 hA
  have e9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  let E := c0.envAt k g st.data
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σC1 E, ?_⟩, trivial⟩
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okC0C1
  have hk' := ScratchSort.keeps_leaf hb hS hA frameCut_c0 (fun r hr => by cases hr) hm hww
  set g' := gOf σC1 E with hg'
  have e20 : g' 20 = c := load_c hpre rfl e19 (ScratchSort.keeps_at hb hS hA frameCut_c0)
  have hclo : Clo m0 c g' := ⟨e18, e19, e20⟩
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := c1) (g := g') rfl (by decide) rfl e17 hclo
  exact ScratchSort.next_at hb hS hA frameCut_c0 frameCut_c1 (by decide) hm hpc okC0C1 hreg hba
    (clos_al hpre rfl hclo hk' e9) (fun q hq => by cases hq)
    ⟨hclo, ScratchSort.v_leaf hb hS hA frameCut_c0 rfl hm hww rfl hv⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
