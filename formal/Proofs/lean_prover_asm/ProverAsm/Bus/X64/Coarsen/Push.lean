module

public import ProverAsm.Bus.X64.Coarsen.Loop2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Coarsen.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`: the push

After `do_reserve_and_handle` (`rv_step`), the `Vec`'s new capacity and block and the slot after its
runs (`t`); there (`t_step`) the run is stored in the slot and the length is one more, back at the
second loop's head.
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

sym_walk wT := run code (jumpTable code) cuts t.i t.S

/-- The edge from `rv` to `t`: the `Vec`'s pointer and capacity, the slot. -/
def σV : List (Nat × Sym) :=
  [(25, .var 31), (27, .var 30), (32, .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 26) (.lit 4)))]

/-- The edge from `t` to `h2`: the length one more. -/
def σU : List (Nat × Sym) := [(26, .bin .add .W64 (.var 26) (.lit 1))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- **After `do_reserve_and_handle`**: the slot after the runs, in the new block. -/
theorem rv_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) rv (PRv rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 m0 ones) g' st' ∧ jOf m0 g' = jOf m0 g) st := by
  obtain ⟨hdf, j, hj, hpos, hv, hlt, hout⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRv ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hv' := hv.frame hpre (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
    (fun _ _ _ _ h => (not_inLim_nil h).elim) fun a ha => (not_inLim_nil ha).elim
  obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv'
  have e32 : gOf σV (rv.envAt k g st.data) 32 = g 31 + BitVec.ofNat 64 (16 * (g 26).toNat) := by
    show BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 26) (BitVec.ofNat 64 4)) = _
    rw [add64, shl4, shl4_eq]
  have hslot := hnb.sub (o := 16 * (g 26).toNat) (n' := 16) (by omega) (by decide)
  rw [← e32] at hslot
  refine .done _ ⟨_, hA.next (B := t) hm hpc (σ := σV) (p := 2) (lim := []) (by decide +kernel)
    (fresh_blk (B := t) (g' := gOf σV (rv.envAt k g st.data)) hpre hS hA rfl rfl rfl rfl rfl
      (by decide) (by decide) rfl hslot)
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨(df_leaf hm).trans hdf, j, hj, hpos, ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩, hlt, hout,
      e32⟩, rfl⟩
  simp only [t, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 26) (BitVec.ofNat 64 4)) =
    (t.envAt k (gOf σV (rv.envAt k g st.data)) st'.data).base 2 + BitVec.ofInt 64 0
  rw [Env.base_eq (env := t.envAt k (gOf σV (rv.envAt k g st.data)) st'.data)
    (b := gOf σV (rv.envAt k g st.data) 32) (n := 16) rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

/-- **The push**: the run stored in the slot, the length one more, at the second loop's head. -/
theorem t_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h2 (PH2 rt σ0 m0 ones) g' st' ∧ jOf m0 g' = jOf m0 g) st := by
  obtain ⟨hdf, j, hj, hpos, hv, hlt, hout, h32⟩ := hA.p
  obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv
  have hS0 := (stack_facts hpre).1
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  have hb2 : (t.envAt k g st.data).regions[2]? = some (g 32, 16) := rfl
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  have hslot := hnb.sub (o := 16 * (g 26).toNat) (n' := 16) (by omega) (by decide)
  rw [← h32] at hslot
  -- a byte the leaf writes is the frame's or the slot's
  have hw : ∀ {a : BitVec 64}, InLim (t.envAt k g st.data) [(0, 0, 96), (2, 0, 16)] a →
      ((rspOf m0).toNat - 96 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
        ∃ i < 16, a = g 32 + BitVec.ofNat 64 i := fun {a} ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hb' : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [base17 hA, h96] at h1 h2
      exact .inl ⟨by simp only at h1; omega, by simp only at h2; omega⟩
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (addr_of_range (by simp only at h1; omega) (by simp only at h2; omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 96), (2, 0, 16)]) (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAt rt σ0 m0 σ st'.data := hrt.frame hso hk (fun a ha => by
    rcases hw ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
    · exact frame_not_own hpre hS hrt h1 (by omega)
<<<<<<< HEAD
    · exact (hslot.2.2 i hi).2) fun l hl i hi ha => by
    have hg := (got_mine hpre hl hi).1
    rcases hw ha with ⟨h1, h2⟩ | ⟨i', hi', he⟩
    · exact hg.2.2 (frame_stack hpre hS h1 (by omega))
    · rw [he] at hg
      exact (hslot.2.2 i' hi').1.elim hg.2.1 hg.not_unm
||||||| merged common ancestors
    · exact (hslot.2.2 i hi).2
=======
    · exact (hslot.2.2 i hi).2) fun l hl' i hi ha => by
    rcases hw ha with ⟨h1, h2⟩ | ⟨i', hi', he⟩
    · have hS1 := (stack_facts hpre).2
      refine (pre_rt hpre).2.2.2.2.2 l hl' i hi ?_
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · refine hrt.2.2.1.2.1 (g 25, 16 * (g 27).toNat) (by rw [hl]; exact List.mem_cons_self) l hl' i hi ?_
      rw [he, h32, inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by omega)]
      omega
>>>>>>> cody/prover-fv/a-merkle-int
  have w28 := usize_leaf (off := 0) (v := .var 28) hm hb2 (by decide) (by decide +kernel)
  have w29 := usize_leaf (off := 8) (v := .var 29) hm hb2 (by decide) (by decide +kernel)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h32, ← hlen] at w28
  rw [h32, ← hlen] at w29
  have h26 : (g 26 + BitVec.ofNat 64 1).toNat = (g 26).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e26 : gOf σU (t.envAt k g st.data) 26 = g 26 + BitVec.ofNat 64 1 := by
    show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1) = _
    rw [add64]
  refine .done _ ⟨_, hA.next (B := h2) hm hpc (σ := σU) (p := 2) (lim := [(0, 0, 96), (2, 0, 16)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => cov_blk (σ := σU) (ex := []) (B := h2) (r := 2) (fun _ _ => rfl)
      (by decide +kernel) (by decide +kernel) hb2 (Hb := Hp σ0 m0 (gOf σU (t.envAt k g st.data)))
      (fun i hi => (hslot.2.2 i hi).1) h) .inr)
    ⟨(df_leaf hm).trans hdf, j + 1, hj, hpos, σ, hrt', hl, hnb.kept hk, ?_, ?_, ?_, hcap, h0, h8⟩, rfl⟩
  · show RangesAt st'.data.dmem (g 25) (outOf ones (j + 1))
    rw [hout]
    refine RangesAt.push (RangesAt.move hr hr.1 fun i hi => hso _ fun ha => ?_)
      (by unfold NoWrap; omega) w28 w29
    rcases hw ha with ⟨h1, h2⟩ | ⟨i', hi', he⟩
    · obtain ⟨hm', ho, -⟩ := frame_ok hpre hS h1 (by omega)
      rcases (hnb.2.2 i (by omega)).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    · rw [h32, addr_add] at he
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
  · show (outOf ones (j + 1)).length = (gOf σU (t.envAt k g st.data) 26).toNat
    rw [hout, e26, h26, List.length_append, hlen]; rfl
  · show (gOf σU (t.envAt k g st.data) 26).toNat ≤ (g 27).toNat
    rw [e26, h26]; omega

end

end

end ProverAsm.Bus.X64.Coarsen
