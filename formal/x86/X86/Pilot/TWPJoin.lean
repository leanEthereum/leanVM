module

public import X86.Pilot.TWPEntry
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: `malloc`'s return to the join

`w38` passes the null trap (`malloc` returned a block) and stores the capacity `blocks` (`step38`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **From `malloc`'s return to the join.** -/
theorem step38 {D k : Nat} {X : Ix} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {st : MachineState}
    (hA : A38 D k X m st) : Eventually stepX (A45 D k X m) st := by
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 352)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E T8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w38_ok with c_sp c_k c_sy c_ww c_rg
  refine walk_then hp w38 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  · -- The null trap: excluded.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact hA.rax h1
  have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m + BitVec.ofNat 64 24) (32 - 24)) :=
    hm1.sameOutside_range hwf c_ww (r := 0) (sz := 352) (lo := 24) (hi := 32) rfl (b0n.mono (by decide))
      (by decide)
  have b32 : NoWrap (B0 m + BitVec.ofNat 64 24) 8 := b0n.shift (by decide) (by decide)
  have hg8 : Apart (B0 m + BitVec.ofNat 64 24) 8 base size := by
    have := b0g
    have := b0n
    unfold Apart NoWrap at *
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hww fun i hi hx => not_inRange_of_apart hg8.symm base_nw b32 hi hx
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrax : reg st1.data .rax = reg st.data .rax := keepR hm1 c_k (by simp)
  have hown := hA.own
  have hfK : ∀ q, InRange (B0 m + BitVec.ofNat 64 24) (32 - 24) q → InRange (K D X m) (Z D X) q := fun q hq => by
    refine inK h ((inRange_iff (b0n.mono (by decide))).mpr ?_)
    have := inN b32 hq
    rw [toNat_add_ofNat _ _ (by have := b0n; unfold NoWrap at this; omega)] at this
    omega
  have hcf1 : CallFrame m (B0 m) (wsA m) st1.data :=
    hA.cf.walk hm1 hwf c_ww (r := 0) (sz := 352) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact absurd rfl hne
  have hW24 := wAt (o := 24) (s := .reg .rbp)
    (words_walk hm1 hwf (r := 0) (sz := 352) (by rw [c_rg]; rfl) rfl c_sy) (by simp)
  refine ⟨hpc1, (hm1.regs .rsp _ c_sp).trans (eval_ptr rfl 8), fun _ => ?_, fun p hp => (hlv p).trans (hA.lv p hp),
    (keepR hm1 c_k (by simp)).trans hA.rbp, (keepR hm1 c_k (by simp)).trans hA.r12,
    (keepR hm1 c_k (by simp)).trans hA.r13, (keepR hm1 c_k (by simp)).trans hA.rbx,
    (keepR hm1 c_k (by simp)).trans hA.r15, ⟨fun w hw => ?_, hcf1.df, hcf1.kept⟩,
    (hA.f.trans hww).mono fun q hq => ?_⟩
  · rw [hrax]
    exact ⟨hA.rax, ⟨hown.1, hown.2.1, hown.2.2.1.of_kept hk1, hown.2.2.2⟩, (hlv _).trans hA.lvp⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hW24.trans hA.rbp
    · exact hcf1.words w hw
  · rcases hq with hq | hq
    · exact hq
    · exact .inl (hfK q hq)

end

end

end X86.Pilot.TWP
