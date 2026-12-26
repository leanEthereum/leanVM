module

public import ProverAsm.Bus.X64.Coarsen.Mid
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Coarsen.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`: the second loop's head

The `Vec` across writes to the function's own bytes (`VecInv.frame`); the head (`h2_step`): the
return with the `Vec` when no run is left, else the run.
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen

set_option Elab.async false

@[expose] public section

sym_walk wH2 := run code (jumpTable code) cuts h2.i h2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- A byte the function writes: the result's, or its stack's. -/
def Wr (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) 24 a ∨ scratchRet m0 S a

theorem Wr.ok (hB : Base rt S σ0 m0) {a : BitVec 64} (h : Wr S m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  h.elim (fun h => ⟨(res_mine' hB h).1, (res_mine' hB h).2.1⟩) (stack_ok hB)

/-- No byte the function writes is a GOT slot's. -/
theorem Wr.not_got (hB : Base rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬Wr S m0 (gotAddr l + BitVec.ofNat 64 i) := fun h =>
  h.elim (got_mine hB hl hi).2 (got_mine hB hl hi).1.2.2

/-- **The runtime and a block it handed out across writes to the function's own bytes**: the block's bytes
unchanged. -/
theorem rtBlk_frame (hB : Base rt S σ0 m0) {σ : RtState} {d d' : MachineData} {b : BitVec 64} {nb : Nat}
    (hrt : RtAt rt σ0 m0 σ d) (hnb : NewBlk σ0 m0 σ d b nb) {R : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Wr S m0 a) :
    RtAt rt σ0 m0 σ d' ∧ NewBlk σ0 m0 σ d' b nb ∧
      ∀ i < nb, d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i) := by
  have hno : ∀ a, R a → ¬σ.own a := fun a ha ho => by
    obtain ⟨hm, hn⟩ := (hR a ha).ok hB
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  refine ⟨hrt.frame hso hk hno fun l hl i hi h => Wr.not_got hB hl hi (hR _ h), hnb.kept hk,
    fun i hi => hso _ fun ha => ?_⟩
  obtain ⟨hm, hn⟩ := (hR _ ha).ok hB
  rcases (hnb.2.2 i hi).1 with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **The `Vec` across writes to the function's own bytes.** -/
theorem VecInv.frame (hB : Base rt S σ0 m0) {j cp pp : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (hv : VecInv rt σ0 m0 ones j cp pp g d) {R : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → Wr S m0 a) : VecInv rt σ0 m0 ones j cp pp g d' := by
  obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv
  obtain ⟨hrt', hnb', he⟩ := rtBlk_frame hB hrt hnb hso hk hR
  exact ⟨σ, hrt', hl, hnb', RangesAt.move hr hr.1 fun i hi => he i (by rw [hlen] at hi; omega),
    hlen, hle, hcap, h0, h8⟩

/-- A byte of the frame's or the result's range is the function's. -/
theorem wr_of_fr (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 104))
    (hrs1 : c.rs[1]? = some (5, 24)) {lim : List (Nat × Nat × Nat)} (hl : FrRes lim = true)
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) lim a) : Wr S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  rcases inLim_fr hB hS hA hrs0 hrs1 hl h with h | h
  · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
    exact .inr (frame_stack hB hS (by omega) (by omega))
  · exact .inl h

/-- **The runs left**: the next run's address is the end's only after the last run. -/
theorem pos_eq (hpre : CoarsenPre rt S σ0 ones m0) {j : Nat} (hj : j ≤ ones.length)
    (h : reg m0 .rsi + BitVec.ofNat 64 (16 * j) = reg m0 .rsi + BitVec.ofNat 64 (16 * ones.length)) :
    j = ones.length := by
  have hn := len16 hpre
  have h' := congrArg BitVec.toNat (add_left_cancel h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn] at h'
  omega

/-- **The second loop's head**: the return with the `Vec` when no run is left, else the run. -/
theorem h2_step (hp : Placed code k) (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h2 (PH2 rt σ0 m0 ones) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ones m0 st' ∨
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 ones) g st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, j, hj, hpos, hv⟩ := hA.p
  have hk' : ∀ {st' : MachineState} {Sy : SState}, Match (h2.envAt k g st.data) Sy st'.data →
      Kept st.data.dmem st'.data.dmem := fun hm => hm.kept_ro hA.wf
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run left: the `Vec`
    have heq : g 20 = g 19 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars] using this
    rw [hpos.1, hpos.2] at heq
    have hjn := pos_eq hpre hj heq
    subst hjn
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
    have hv' := hv.frame hpre.base (hm.sameOutside_within hA.wf (lim := [(1, 0, 24)]) (by decide +kernel))
      (hk' hm) fun a ha => wr_of_fr hpre.base hS hA rfl rfl (by decide) ha
    obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv'
    have hb1 : (h2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
      show some (g 5, 24) = _; rw [h5]
    have w0 := usize_leaf (off := 0) (v := .var 27) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .var 25) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .var 26) hm hb1 (by decide) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    have hout : outOf ones ones.length = ProverAsm.Model.Gkr.coarsen ones 1 := by
      simp only [outOf, List.take_length]
    refine .done _ (.inl (.inl ⟨e1, e2, post_of_rt hpre hS (σ := σ) (p := g 25) (cap := (g 27).toNat)
      (len := (g 26).toNat) e3 ((df_leaf hm).trans hdf)
      (exit_frame hpre.base hS hA rfl rfl (by decide +kernel) e4) hrt
      (fun b hb => by rw [hl]; exact List.mem_cons_of_mem _ hb) w0 w8 w16
      (by rw [← hlen, hout]) hle (by omega) h0 h8.1 (hout ▸ hr)
      (owned_of_newBlk hpre.base hnb (by rw [hl]; exact List.mem_cons_self))
      (live_of_newBlk hpre.base (by have := h8.2; omega) hnb hl)⟩))
  · -- a run left
    have hne : g 20 ≠ g 19 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars] using this
    have hjn : j < ones.length := by
      refine Nat.lt_of_le_of_ne hj fun he => hne ?_
      rw [hpos.1, hpos.2, he]
    obtain ⟨hnw, hapf, hapr, hmine⟩ := run_facts hpre hS hjn
    have hk := hk' hm
    have h17 := base17 hA
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inr (hA.next (B := l2) hm hpc (σ := []) (p := 2) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, j, hjn, hpos,
        hv.frame hpre.base (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
          fun a ha => (not_inLim_nil ha).elim⟩))
    intro r hr b n hb
    have hr2 : r = 2 := by
      have := regions_lt (B := l2.toCut) hb
      have : l2.rs.length = 3 := rfl
      omega
    subst hr2
    have hb' : (b, n) = (g 20, 16) := by
      have : (some (g 20, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      exact (Option.some.inj this).symm
    simp only [Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hpos.2]
    refine ⟨fun i hi => hk _ ((mine_kept hpre.base hS hA (by decide +kernel) (hmine i hi)) ▸ (hmine i hi).1),
      hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => (hmine i hi).not_out hpre.base,
      fun h => by simp [l2] at h⟩
    match r2, hb2 with
    | 0, hb2 =>
      have : (some (g 17, 104) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [h17]; exact hapf
    | 1, hb2 =>
      have : (some (g 5, 24) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [h5]; exact hapr
    | 2, _ => exact absurd rfl hne

end

end

end ProverAsm.Bus.X64.Coarsen
