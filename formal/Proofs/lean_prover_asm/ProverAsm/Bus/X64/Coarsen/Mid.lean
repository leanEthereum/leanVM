module

public import ProverAsm.Bus.X64.Coarsen.Loop1
public import ProverAsm.Bus.X64.Coarsen.Vec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Coarsen.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`: the first run stored

After `malloc` (`pm_step`): a null block ends at `raw_vec::handle_error`, a stop entry; else the
block is the born region of `blk`. There (`blk_step`) the run is stored in it and the `Vec` of
capacity 4 and length 1 set up on the stack, at the second loop's head.
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

sym_walk wBlk := run code (jumpTable code) cuts blk.i blk.S

/-- The edge from `blk` to `h2`: the `Vec`'s pointer, length and capacity. -/
def σB : List (Nat × Sym) := [(25, .ptr 2 0), (26, .lit 1), (27, .lit 4)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- **The frame and the result** (regions 0 and 1 of a cut): data memory at the entry, not the
runtime's. -/
theorem fr_ent (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hrs0 : c.rs[0]? = some (17, 104))
    (hrs1 : c.rs[1]? = some (5, 24)) {r : Nat} {b : BitVec 64} {n : Nat} (hr : r < 2)
    (h : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  match r, hr with
  | 0, _ =>
    rw [Cut.regions_get, hrs0] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [base17 hA]
    refine ⟨by decide, fun i hi => ?_⟩
    have hfr : (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 96 + i := by
      rw [toNat_add_ofNat _ _ (by omega), h96]
    obtain ⟨hm, ho, -⟩ := frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
    exact ⟨hm, ho⟩
  | 1, _ =>
    rw [Cut.regions_get, hrs1] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    rw [h5]
    exact ⟨by decide, fun i hi => ⟨(res_mine hpre hi).1, (res_mine hpre hi).2.1⟩⟩

/-- **A block the function allocated, as a born region**: `B`'s only new region, after regions 0
and 1. -/
theorem fresh_blk (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st) {B : Cut2} {g' : Nat → BitVec 64}
    (hB0 : (B.regions g')[0]? = (c.regions g)[0]?) (hB1 : (B.regions g')[1]? = (c.regions g)[1]?)
    (hrs0 : c.rs[0]? = some (17, 104)) (hrs1 : c.rs[1]? = some (5, 24))
    (hlen : B.rs.length = 3) (hborn : 2 ∈ B.born) {σ : RtState} {d : MachineData} {b : BitVec 64}
    {n : Nat} (hn : 0 < n) (hb : (B.regions g')[2]? = some (b, n)) (hnb : NewBlk σ0 m0 σ d b n) :
    Fresh2 m0 d (Out σ0 S m0) B g' 2 := by
  refine fresh2_new hlen hborn hb hnb.1 hnb.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 2 := by
      have := regions_lt (B := B.toCut) hb2
      omega
    have hb2' : (c.regions g)[r2]? = some (b2, n2) := by
      match r2, hr2 with
      | 0, _ => rw [← hB0]; exact hb2
      | 1, _ => rw [← hB1]; exact hb2
    obtain ⟨hn2, he⟩ := fr_ent hpre hS hA hrs0 hrs1 hr2 hb2'
    exact apart_newBlk hn (fun i hi => (hnb.2.2 i hi).1) hn2 he
  · rcases (hnb.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **After `malloc`**: a null block ends at `handle_error`; a block is `blk`'s born region. -/
theorem pm_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ones m0 st' ∨
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) blk (PBlk rt σ0 m0 ones) g' st' ∧
        jOf m0 g' = jOf m0 g) st := by
  obtain ⟨hdf, hpos, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have hc1 : (BinOp.apply .and .W64 (g 22) (g 22) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars] using this
    have h0 : g 22 ≠ 0#64 := by simpa [and64] using hc1
    obtain ⟨-, hl, hnb, h16⟩ := hcase.resolve_left fun h => h0 h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := blk) hm hpc (σ := []) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_blk (B := blk) (g' := g) hpre hS hA rfl rfl rfl rfl rfl (by decide) (by decide) rfl hnb')
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, hpos, σ1,
        rtAt_leaf (lim := []) hpre hS hA rfl rfl hm (by decide +kernel) (by decide +kernel) hrt,
        h0, hl, hnb', h16⟩, rfl⟩)

/-- **The first run stored**: the `Vec` of capacity 4 and length 1, at the second loop's head. -/
theorem blk_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) blk (PBlk rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h2 (PH2 rt σ0 m0 ones) g' st' ∧
        jOf m0 g' = jOf m0 g) st := by
  obtain ⟨hdf, ⟨j, hj, hpos, hout⟩, σ1, hrt, h0, hl, hnb, h16⟩ := hA.p
  have hS0 := (stack_facts hpre).1
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  have hb2 : (blk.envAt k g st.data).regions[2]? = some (g 22, 64) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnb' := hnb.kept hk
  have e25 : gOf σB (blk.envAt k g st.data) 25 = g 22 := by
    show (blk.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb2]; exact BitVec.add_zero _
  have e26 : gOf σB (blk.envAt k g st.data) 26 = BitVec.ofNat 64 1 := rfl
  have e27 : gOf σB (blk.envAt k g st.data) 27 = BitVec.ofNat 64 4 := rfl
  have hrt' : RtAt rt σ0 m0 σ1 st'.data := by
    refine hrt.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 96), (2, 0, 64)]) (by decide +kernel))
<<<<<<< HEAD
      hk (fun a ha => ?_) fun l hl i' hi' ha => ?_
    swap
    · have hg := (got_mine hpre hl hi').1
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hb' : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [base17 hA, h96] at h1 h2
        exact hg.2.2 (frame_stack hpre hS (by simp only at h1; omega) (by simp only at h2; omega))
      · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨i, hi, he⟩ := addr_of_range (b := g 22) (n := 64) (by simp only at h1; omega)
          (by simp only at h2; omega)
        rw [he] at hg
        exact (hnb.2.2 i hi).1.elim hg.2.1 hg.not_unm
||||||| merged common ancestors
      fun a ha => ?_
=======
      hk (fun a ha => ?_) fun l hl' i hi ha => ?_
    rotate_left
    · -- no GOT slot byte in the frame or the new block
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hb' : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [base17 hA, h96] at h1 h2
        have hS1 := (stack_facts hpre).2
        refine (pre_rt hpre).2.2.2.2.2 l hl' i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        simp only at h1 h2
        omega
      · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine hrt.2.2.1.2.1 (g 22, 64) (by rw [hl]; exact List.mem_cons_self) l hl' i hi ?_
        rw [inRange_iff hnb.2.1]
        simp only at h1 h2
        omega
>>>>>>> cody/prover-fv/a-merkle-int
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hb' : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [base17 hA, h96] at h1 h2
      exact frame_not_own hpre hS hrt (by simp only at h1; omega) (by simp only at h2; omega)
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 22) (a := a) (n := 64) (by simp only at h1; omega)
        (by simp only at h2; omega)
      exact (hnb.2.2 i hi).2
  have w23 := usize_leaf (off := 0) (v := .var 23) hm hb2 (by decide) (by decide +kernel)
  have w24 := usize_leaf (off := 8) (v := .var 24) hm hb2 (by decide) (by decide +kernel)
  refine .done _ ⟨_, hA.next (B := h2) hm hpc (σ := σB) (p := 2) (lim := [(0, 0, 96), (2, 0, 64)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => cov_blk (σ := σB) (ex := []) (B := h2) (r := 2) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)
      hb2 (Hb := Hp σ0 m0 (gOf σB (blk.envAt k g st.data))) (fun i hi => (hnb.2.2 i hi).1) h) .inr)
    ⟨(df_leaf hm).trans hdf, j, hj, hpos, σ1, hrt', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [e25, e27]; exact hl
  · rw [e25, e27]; exact hnb'
  · rw [e25, show outOf ones j = [((g 23).toNat, (g 24).toNat)] from hout]
    exact ⟨by have := hnb'.2.1; unfold NoWrap at this ⊢; simp only [List.length_singleton]; omega, fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      exact ⟨w23, w24⟩⟩
  · rw [e26, show outOf ones j = [((g 23).toNat, (g 24).toNat)] from hout]; rfl
  · rw [e26, e27]; decide
  · rw [e27]; decide
  · rw [e25]; exact h0
  · rw [e25]; omega
  · rw [e27]; decide

end

end

end ProverAsm.Bus.X64.Coarsen
