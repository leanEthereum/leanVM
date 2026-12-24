module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.GPowInit.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter

/-!
# `spec_from_iter`: the entry

The entry cut (`Cut2.entryGot`: the frame, the result, the iterator, `malloc`'s GOT slot) from `FromIterPre`
(`entry_at`), and its walk (`entry_step`): `n = 0` and a `None` first term, which the precondition excludes, else
`a`, with `s` a region.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 96 (gotLabs ["malloc"])

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 96 r

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24), (reg m0 .rsi, 32), (gotAddr "malloc", 8)] := by
  show [(g0 m0 17, 104), (g0 m0 5, 24), (g0 m0 4, 32), (g0 m0 18, 8)] = _
  rw [g0_17, g0_18, show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg,
    g0_reg]

/-- `malloc`'s GOT slot, as the loader's, apart from the result and the iterator. -/
theorem got_at (hpre : FromIterPre rt S σ0 x s ps n m0) :
    GotAt m0 S [(reg m0 .rdi, 24), (reg m0 .rsi, 32)] ["malloc"] := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := hpre
  refine (hrt.gotAt (by decide) fun r hr => ?_).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨⟨hnw, -⟩, -, hga⟩ := hall (reg m0 .rdi, 24) (by simp)
    exact ⟨hnw, Nat.zero_lt_succ _, hga⟩
  · obtain ⟨⟨hnw, -⟩, -, hga⟩ := hall (reg m0 .rsi, 32) (by simp)
    exact ⟨hnw, Nat.zero_lt_succ _, hga⟩

/-- Each region of the entry: not wrapping, data memory, not outer memory; pairwise apart. -/
theorem entry_facts (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) :
    let rs : List (BitVec 64 × Nat) :=
      [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24), (reg m0 .rsi, 32), (gotAddr "malloc", 8)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2,
      ¬Out σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧ rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  have hgot := got_at hpre
  have hit := it_mapped hpre
  have hitm : ∀ {i}, i < 32 → Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := fun hi => it_mine hpre hi
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩, hmap, -⟩ := hpre
  obtain ⟨⟨hnwr, hapr⟩, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  obtain ⟨⟨hnwi, hapi⟩, -⟩ := hall (reg m0 .rsi, 32) (by simp)
  have hri : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 32 := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
    exact hpw.1.1
  have hml : "malloc" ∈ ["malloc"] := List.mem_singleton_self _
  obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "malloc" hml
  have hgr := hareas (reg m0 .rdi, 24) (by simp)
  have hgi := hareas (reg m0 .rsi, 32) (by simp)
  unfold Apart at hapr hapi hapg hgr hgi hri
  unfold NoWrap at hnwr hnwi hnwg
  rw [hlo] at hapr hapi hapg
  dsimp only at hapr hapi hgr hgi hri
  have hfr : ∀ i < 104, (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 96 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hlo96]
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo96]; omega, fun i hi => ?_, fun i hi => ?_⟩,
      ⟨hnwr, hmap, fun i hi => (ProverAsm.Bus.X64.Coarsen.res_mine hB hi).not_out hB⟩,
      ⟨hnwi, hit, fun i hi => (hitm hi).not_out hB⟩,
      ⟨hnwg, GotAt.mapped hgot hml,
        fun i hi => (ProverAsm.Bus.X64.Coarsen.got_mine hB (by decide) hi).1.not_out hB⟩⟩
    · exact (ProverAsm.Bus.X64.Coarsen.frame_ok hB hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).1
    · exact (ProverAsm.Bus.X64.Coarsen.frame_ok hB hS (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)).2.2
  · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true]
    rw [hlo96]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, fun _ h => h.elim⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  rw [← entry_regions (k := k) (d := m0)] at h1 h2
  exact ProverAsm.Commit.X64.wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2.1) h2

/-- **At the entry.** -/
theorem entry_at (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) :
    At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hdf := hpre.2.1
  have hgs := hpre.1.2.2.2.2.1
  exact At2.entry2 (entry_wf hpre hS)
    (entryGot_words (rest := [(5, 24), (4, 32)]) (syms := ["malloc"]) (ret := 0)
      (fun l hl i hi => by
        rw [List.mem_singleton.mp hl]
        exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi))
    (fun r b n hr i hi => by
      obtain ⟨h1, -⟩ := entry_facts hpre hS
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      exact (h1 _ (List.mem_of_getElem? hr')).2.2 i hi) hdf

/-! ## The entry's walk -/

/-- The entry's edge to `a`: the address of `s`, `x`, `n`. -/
def σE : List (Nat × Sym) := [(19, .load 2 16 8), (20, .load 2 8 8), (21, .load 2 24 8)]

/-- The iterator's words, as the walk loads them. -/
theorem it_loads (hpre : FromIterPre rt S σ0 x s ps n m0) :
    (entry.envAt k (g0 m0) m0).load 2 0 4 = 1#64 ∧
      (entry.envAt k (g0 m0) m0).load 2 8 8 = W x ∧
      (entry.envAt k (g0 m0) m0).load 2 16 8 = ps ∧
      (entry.envAt k (g0 m0) m0).load 2 24 8 = BitVec.ofNat 64 n := by
  have hb2 : (entry.envAt k (g0 m0) m0).regions[2]? = some (reg m0 .rsi, 32) := by
    rw [entry_regions]; rfl
  have hbase := Env.base_eq hb2
  obtain ⟨-, -, -, -, h0, h8, h16, h24, -⟩ := hpre
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hby := ProverAsm.Bus.X64.bytes_of_usizeAt h0
    have hbs : BytesAt (entry.envAt k (g0 m0) m0).mem0 ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 0)
        ((List.range 4).map (byteOf (BitVec.ofNat 64 1))) := by
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      rw [hbase, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range]
      exact hby i (by omega)
    rw [Env.load_of_bytesAt (by simp) hbs]
    rfl
  · rw [ProverAsm.Bus.X64.Coarsen.load_usize hb2 (KsAt.usize h8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ProverAsm.Bus.X64.Coarsen.load_usize hb2 h16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact ProverAsm.Bus.X64.Coarsen.load_usize hb2 h24

/-- **From the entry to `a`**, `n` positive and the first term `Some`. -/
theorem entry_step (hp : Placed code k) (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) a (PA rt σ0 x ps n m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hB := hpre.base
  obtain ⟨hl0, hlx, hlp, hln⟩ := it_loads (k := k) hpre
  have hn0 : 0 < n := hpre.2.2.2.1
  have hn64 : n < 2 ^ 64 := (hpre.2.2.2.2.2.2.2.1).1
  have hrt0 := hpre.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = 0`: excluded
    exfalso
    have := hc.1
    simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.and64, hln,
      beq_iff_eq] at this
    have h' := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h'
    simp at h'
    omega
  · -- the first term `None`: excluded
    exfalso
    have := hc.1
    simp only [SBool.eval, Sym.eval, hl0] at this
    exact absurd this (by decide)
  · have hrt : RtAt rt σ0 m0 σ0 st'.data :=
      ProverAsm.Bus.X64.Coarsen.rtAt_leaf (lim := [(0, 0, 96)]) hB hS hA rfl rfl hm (by decide +kernel)
        (by decide +kernel) ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h⟩
    have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hgot := got_at hpre
    have hsm : ∀ {i}, i < 8 → Mine σ0 S m0 (ps + BitVec.ofNat 64 i) := fun hi => s_mine hpre hi
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩, -⟩ := hpre
    obtain ⟨⟨hnws, haps⟩, -⟩ := hall (ps, 8) (by simp)
    have hrs : Apart (reg m0 .rdi) 24 ps 8 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hpw
      exact hpw.1.2
    obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "malloc" (List.mem_singleton_self _)
    have hgr := hareas (reg m0 .rdi, 24) (by simp)
    have hregs : (a.regions (gOf σE (entry.envAt k (g0 m0) m0))) =
        [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24), (ps, 8), (gotAddr "malloc", 8)] := by
      show [(g0 m0 17, 104), (g0 m0 5, 24), ((entry.envAt k (g0 m0) m0).load 2 16 8, 8), (g0 m0 18, 8)] = _
      rw [g0_17, g0_18, hlp, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg]
    have hfr : Fresh2 m0 st'.data (Out σ0 S m0) a (gOf σE (entry.envAt k (g0 m0) m0)) 2 := by
      intro r hr b nn hb
      rw [hregs] at hb
      match r, hr, hb with
      | 2, _, hb =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (hsm hi).1, hnws, fun r2 b2 n2 hne hb2 hro => ?_,
          fun _ i hi => (hsm hi).not_out hB, fun h => by simp [a] at h⟩
        rw [hregs] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          exact apart_frame hB hS haps
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart at hrs ⊢; omega
        | 2, _ => exact absurd rfl hne
        | 3, _ => exact absurd hro (by simp [a])
        | r2 + 4, hb2 => simp at hb2
      | 3, _, hb =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (GotAt.mapped hgot (List.mem_singleton_self _) i hi), hnwg,
          fun r2 b2 n2 hne hb2 hro => ?_,
          fun _ i hi => (ProverAsm.Bus.X64.Coarsen.got_mine hB (by decide) hi).1.not_out hB,
          fun h => by simp [a] at h⟩
        rw [hregs] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          exact apart_frame hB hS hapg
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          exact hgr
        | 2, _ => exact absurd hro (by simp [a])
        | 3, _ => exact absurd rfl hne
        | r2 + 4, hb2 => simp at hb2
      | r + 4, _, hb => simp at hb
    refine .done _ ⟨_, hA.next (B := a) hm hpc (σ := σE) (p := 2) (lim := [(0, 0, 96)])
      (by decide +kernel) hfr (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hole_walk hm hA.wf rfl, hm.df.trans hA.p, hrt, hlp, hlx, ?_⟩⟩
    show ((entry.envAt k (g0 m0) m0).load 2 24 8).toNat = n
    rw [hln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
