module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the allocations' null tests

After `malloc(8 · len)` (`kc1`) and `malloc(544)` (`er`): null stops at the allocator's error
handler; else the new block (`kc2`, `er2`: a new region, `fresh_new`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

sym_walk wKc1 := run code jt cuts kc1.i kc1.S
sym_walk wEr := run code jt cuts er.i er.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A block handed out since the entry, a new region** `6` of a cut whose first six are `rs0`:
data memory, not wrapping, apart from the frame, the GOT slots and `self`, each byte the runtime's or
not data memory at the entry. -/
theorem fresh_new (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {B : Cut2} (hc : Std0 B = true)
    (hlen : B.rs.length = 7) (h6 : 6 ∈ B.born) {gB : Nat → BitVec 64} {d : MachineData}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    {b : BitVec 64} {n : Nat} (hb : (B.regions gB)[6]? = some (b, n)) (hn : 0 < n)
    (hnew : ∀ i < n, (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))) (hnw : NoWrap b n) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  have hC := ctx hpre hS
  intro r hr b' n' hb'
  have hr6 : r = 6 := by have := regions_lt (B := B.toCut) hb'; omega
  subst hr6
  rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  -- each of the first six regions: data memory at the entry, none of the runtime's
  have hold : ∀ r2 b2 n2, r2 < 6 → (B.regions gB)[r2]? = some (b2, n2) → 0 < n2 ∧
      ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 i) := by
    intro r2 b2 n2 hr2 hb2
    rw [Cut.regions_get, rs_get hc hr2] at hb2
    have hmine : ∀ l ∈ syms, b2 = gotAddr l → n2 = 8 → 0 < n2 ∧ ∀ i < n2,
        (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 i) := by
      rintro l hl rfl rfl
      exact ⟨by decide, fun i hi => ⟨(got_mine hpre hl hi).1, (got_mine hpre hl hi).2.1⟩⟩
    match r2, hr2 with
    | 0, _ =>
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      refine ⟨by decide, fun i hi => ?_⟩
      rw [h17]
      obtain ⟨h1, h2, -⟩ := frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2
      exact ⟨h1, h2⟩
    | 1, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      exact hmine "malloc" (by simp [syms]) (hb2.1.symm.trans hgot.1) hb2.2.symm
    | 2, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      exact hmine "memcpy" (by simp [syms]) (hb2.1.symm.trans hgot.2.1) hb2.2.symm
    | 3, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      exact hmine "free" (by simp [syms]) (hb2.1.symm.trans hgot.2.2.1) hb2.2.symm
    | 4, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      exact hmine "memmove" (by simp [syms]) (hb2.1.symm.trans hgot.2.2.2) hb2.2.symm
    | 5, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      refine ⟨by decide, fun i hi => ?_⟩
      rw [h5]
      obtain ⟨h1, h2, -⟩ := hC.xs _ ⟨_, List.mem_cons_self, Clone.inRange_add hi⟩
      exact ⟨h1, h2⟩
  refine ⟨fun i hi => (hnew i hi).1, hnw, fun r2 b2 n2 hne hb2 _ => ?_, fun hnb => absurd h6 hnb,
    fun _ i hi => ?_⟩
  · have hr2 : r2 < 6 := by have := regions_lt (B := B.toCut) hb2; omega
    obtain ⟨hn2, he⟩ := hold r2 b2 n2 hr2 hb2
    exact apart_of_new hn (fun i hi => (hnew i hi).2) hn2 he
  · rcases (hnew i hi).2 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- `PKc` across a leaf that writes nothing, the ghosts kept. -/
theorem pkc_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) {b : Bool} (h39 : g' 39 ≠ 0)
    (hP : PKc rt σ0 m0 f g tf tg b g' st.data) : PKc rt σ0 m0 f g tf tg true g' st'.data := by
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨t, h, kk, kb, m, c, hG, h38, h29, h37, hm0, hcase⟩ := hP
  obtain ⟨-, h8, σ, n, hW, hSp⟩ := hcase.resolve_left fun h => h39 h.1
  exact ⟨t, h, kk, kb, m, c, hG, h38, h29, h37, hm0, .inr ⟨h39, h8, σ, n,
    world_leaf hpre hS hA hc hm (lim := []) hw rfl hW, fun x hx => (hSp x hx).kept hk⟩⟩

/-- **After `malloc(8 · len)`**: null stops at `handle_error`; else `kc2`. -/
theorem kc1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc1 (PKc rt σ0 m0 f g tf tg false) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc2 (PKc rt σ0 m0 f g tf tg true) g'' st'
          (rtRel σ0.own) ∧
        μ .kc2 g'' < μ .kc1 g') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKc1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h39 : g' 39 ≠ 0 := fun h0 => by have := (zero_test (.var 39) hcd.1).mpr h0; cases this
  exact .done _ (.inr ⟨_, next_as hA hm hpc (B := kc2) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (pkc_leaf hpre hS hA (by decide +kernel) hm (by decide +kernel) h39 hA.p), mu_rank rfl (by simp [Pos.Ok])
        (by decide)⟩)

/-- **After `malloc(544)` for an empty `self`**: null stops at `handle_alloc_error`; else `er2`, the
new leaf a region. -/
theorem er_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er (PEr rt σ0 m0 f g tf tg false) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er2 (PEr rt σ0 m0 f g tf tg true) g'' st'
          (rtRel σ0.own) ∧
        μ .er2 g'' < μ .er g') st := by
  have hc : Std0 er = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEr ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h39 : g' 39 ≠ 0 := fun h0 => by have := (zero_test (.var 39) hcd.1).mpr h0; cases this
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨t, h, kk, kb, m, c, xs, hG, hcase⟩ := hA.p
  obtain ⟨-, h16, σ, hW, hCl, hSp⟩ := hcase.resolve_left fun h => h39 h.1
  have hW' := world_leaf hpre hS hA hc hm (lim := []) (by decide +kernel) rfl hW
  have hSp' : Spare σ0 m0 σ ((g' 39, 544) :: xs) st'.data := fun x hx => (hSp x hx).kept hk
  have hnb := hSp' _ List.mem_cons_self
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hg : gOf [] (er.envAt k g' st.data) = g' := funext fun _ => rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := er2) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq) ?_, mu_rank rfl (by simp [Pos.Ok])
        (by decide)⟩)
  · rw [hg]
    exact fresh_new hpre hS (by decide +kernel) rfl (by decide) h17 h5 ⟨h18, h19, h20, h21⟩ rfl (by decide)
      (fun i hi => ⟨hnb.1 i hi, (hnb.2.2 i hi).1⟩) hnb.2.1
  · rw [hg]
    have hmem := mem_same hm hA.wf (by decide +kernel)
    have hCl' : Clone m xs g' st'.data := by unfold Clone; rw [hmem]; exact hCl
    exact ⟨t, h, kk, kb, m, c, xs, hG, .inr ⟨h39, h16, σ, hW', hCl', hSp'⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
