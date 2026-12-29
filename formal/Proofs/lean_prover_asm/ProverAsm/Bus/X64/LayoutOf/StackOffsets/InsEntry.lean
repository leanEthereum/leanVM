module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsInv
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure04

/-!
# `insertion_sort_shift_left`: the entry

`entry_at`: the caller's state is at the entry cut. `entry_step`: the pushes, then the outer loop's
head at step `1`, the slice as it was (`xs`), its first word sorted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The edge from the entry to `h`: the slice's end, the step's pointers at `1`. -/
def σE : List (Nat × Sym) :=
  [(18, .bin .add .W64 (.var 5) (.bin .mul .W64 (.var 4) (.lit 8))),
    (19, .bin .add .W64 (.var 5) (.lit 8)), (20, .var 5), (21, .lit 0)]

/-- Where a run ends: the return with `SortPost`, or a stop `Stp`. -/
def Done [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SortPost rt S σ sizes xs m0 st.data) ∨
    Stp st

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 []

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdx, 16)] := by
  show [(g0 m0 17, 56), (g0 m0 3, 16)] = _
  rw [show (3 : Nat) = Reg64.rdx.idx from rfl, g0_reg, g0, entryG_low (by decide)]
  rfl

/-- **At the entry.** -/
theorem entry_at (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out S m0) (Hs m0 xs.length) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hrt, -, -, -, -, -, -, hdf, -⟩ := pre_parts hpre
  obtain ⟨hall, -, -, -⟩ := area_facts hpre
  obtain ⟨⟨hnwc, hapc⟩, -⟩ := hall (reg m0 .rdx, 16) (by simp)
  unfold NoWrap at hnwc
  unfold Apart at hapc
  simp only at hnwc hapc
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hapc
  have h48 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 48) (by omega)
  have hfr : ∀ i < 56, (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 48 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), h48]
  have hrs : ((Cut2.entry 48 [(3, 16)] [] [] 0 [1]).envAt k (entryG m0 48 []) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdx, 16)] := entry_regions
  refine At2.entry2 (ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_) hdf
  · rw [hrs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · unfold NoWrap; rw [h48]; omega
    · exact hnwc
  · rw [hrs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · intro i hi
      have := hrt.1.2.2 (S - 48 + i) (by omega)
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 + i) =
          rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, hfr i hi]
        omega
      rwa [he] at this
    · exact closure_mapped hpre
  · rw [hrs]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    unfold Apart; rw [h48]; omega
  · have hr' : ((Cut2.entry 48 [(3, 16)] [] [] 0 [1]).envAt k (entryG m0 48 []) m0).regions[r]? =
        some (b, n) := hr
    rw [hrs] at hr'
    unfold Out at hout
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hout
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      rw [hfr i hi] at hout; omega
    | 1, hr' =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      rw [toNat_add_ofNat _ _ (by omega)] at hout; omega

/-- **From the entry**: the outer loop's head at step `1`. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 48 (Out S m0) (Hs m0 xs.length) h (PH rt σ sizes xs m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hrt, hxs, hrsi, -, -, -, -, hdf, hn2⟩ := pre_parts hpre
  have hnw := slice_nw hpre
  unfold NoWrap at hnw
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wEntry.S0 [(0, 0, 48)] = true := by decide +kernel
  obtain ⟨hinv, hv⟩ := leaf_fr hpre hS hA rfl hm hw (by decide) hrt.2.1 rfl hxs
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi
  have e3 : g0 m0 3 = reg m0 .rdx := g0_reg .rdx
  have e4 : g0 m0 4 = reg m0 .rsi := g0_reg .rsi
  have e17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [g0, entryG_low (by decide)]; rfl
  have e20 : gOf σE (entry.envAt k (g0 m0) m0) 20 = reg m0 .rdi := e5
  refine .done _ ⟨_, hA.next (B := h) hm hpc (σ := σE) (p := 2) (lim := [(0, 0, 48)])
    (by decide +kernel)
    (fresh_ins hpre hS hk (show some (g0 m0 17, 56) = _ by rw [e17])
      (show some (g0 m0 3, 16) = _ by rw [e3]) rfl (fun r b n hr hb => ?_)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hA.p, hinv, ?_⟩, 1, xs, ⟨le_rfl, by omega, ?_, ?_, by show BitVec.ofNat 64 0 = _; rfl,
      List.Perm.refl _, ?_⟩, hv⟩⟩
  · have hr3 := regions_lt (B := h.toCut) hb
    have : r = 2 := by simp [h, rs0] at hr3; omega
    subst this
    have hb' : (some (gOf σE (entry.envAt k (g0 m0) m0) 20, 16) : Option (BitVec 64 × Nat)) =
      some (b, n) := hb
    rw [e20, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide, (reg m0 .rdi, 8 * xs.length), by simp [areas], 0, by omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := h.toCut) hb
    have h2 := regions_lt (B := h.toCut) hb2
    simp [h, rs0] at h1 h2
    omega
  · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (env := h.envAt k (gOf σE (entry.envAt k (g0 m0) m0)) st'.data)
        (b := gOf σE (entry.envAt k (g0 m0) m0) 20) (n := 16) rfl]
      show gOf σE (entry.envAt k (g0 m0) m0) 20 = gOf σE (entry.envAt k (g0 m0) m0) 20 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [Env.base_eq (env := h.envAt k (gOf σE (entry.envAt k (g0 m0) m0)) st'.data)
        (b := gOf σE (entry.envAt k (g0 m0) m0) 20) (n := 16) rfl]
      show BinOp.apply .add .W64 (g0 m0 5) (BitVec.ofNat 64 8) = g0 m0 5 + BitVec.ofInt 64 8
      rw [addW]; rfl
  · show BinOp.apply .add .W64 (g0 m0 5) (BinOp.apply .mul .W64 (g0 m0 4) (BitVec.ofNat 64 8)) = _
    rw [addW, mulW, e5, e4]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    omega
  · show BinOp.apply .add .W64 (g0 m0 5) (BitVec.ofNat 64 8) = _
    rw [addW, e5]
  · show g0 m0 5 = _
    rw [e5]; simp
  · exact pairwise_take_one xs

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
