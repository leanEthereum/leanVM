module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampEntry
public import ProverX64V3Clmul.Runtime.Common

/-!
# `AtInstance::value`'s trampoline: the prologue and `__tls_get_addr` (x86-64)

- `PR`: from `__tls_get_addr`'s return on, the kept ghosts, the module's block (ghost `26`), the
  direction flag and the runtime (`RtNow`, no block of the claim's);
- `PR.step`: an edge whose writes are in the frame and the accumulator keeps it;
- `edgeE`: the prologue, from the entry to `c12`;
- `edge12`: `__tls_get_addr` (through its procedure linkage table entry), from `c12` to `c14`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1 (code)

@[expose] public section

/-- From `__tls_get_addr`'s return on: the kept ghosts, the module's block, the direction flag, the
runtime with no block of the claim's. -/
def PR [Host] (x : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  VG x g ∧ g 26 = x.tb + BitVec.ofNat 64 x.dtp ∧ d.df = false ∧
    RtNow x.rt x.M.T x.tbs x.off x.lines x.σ x.m0 [] d.dmem

end

public section

variable [Host]

omit [Host] in
/-- The workers' scratches survive a write off them. -/
theorem tls_frame {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} (h : TlsScratch σ T tbs off lines d)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ∀ i < T, ¬ InScratch (scratchCell (tbs i) off) (lines i) p) :
    TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ hw ↦ hW _ hw i hi (Or.inl (by
    rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    simp only [scratchCellBytes] at hj ⊢
    omega)), (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2⟩

omit [Host] in
/-- A byte in a range `(0, lo, hi)` of a leaf's writes, `hi ≤ n`, of an environment whose region
`r` is `(b, sz)`, is one of `n` bytes from `b`. -/
theorem inLim_one {env : Env} {lim : List (Nat × Nat × Nat)} {a b : BitVec 64} {r sz n : Nat}
    (hr : env.regions[r]? = some (b, sz)) (hq : ∀ q ∈ lim, q.1 = r ∧ q.2.2 ≤ n)
    (h : ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + p.2.2) : InRange b n a := by
  obtain ⟨p, hp, b', sz', hb', h1, h2⟩ := h
  obtain ⟨rfl, hn⟩ := hq p hp
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

omit [Host] in
theorem writes_of_edgeOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
theorem lookup_none' {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h (a, v) List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- A ghost an edge does not give keeps its value. -/
theorem gOf_keep' {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_none' h, Option.getD_none, Sym.eval]

/-- A ghost an edge gives: its value in the source's environment. -/
theorem gOf_given' {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : σ.lookup j = some v)
    {env : Env} : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

/-- Ghosts from `35` on, the kept ones are kept. -/
theorem vG_gOf {x : Cx} {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (35 ≤ q.1)) = true)
    {env : Env} (hv : VG x env.vars) : VG x (gOf σ env) := fun j h1 h2 h3 ↦ by
  rw [gOf_keep' fun q hq h ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega]
  exact hv j h1 h2 h3

namespace Cx

variable {x : Cx} (hx : x.Ok)
include hx

/-- A byte of the frame or the accumulator is off the runtime and was data memory. -/
theorem fs_off {p : BitVec 64} (hp : InRange x.fb 88 p ∨ InRange x.slot 56 p) :
    ¬ x.σ.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ x.M.T x.tbs x.off x.lines p := by
  have hoff : OffRt x.σ x.M.T x.tbs x.off x.lines p :=
    hp.elim (fun h ↦ hx.off p (.inr (frame_scratch' hx h))) fun h ↦ hx.off p (.inl (slot_J hx h))
  refine ⟨hoff.1, fun hu ↦ ?_, hoff⟩
  obtain ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ := hp.imp ProverAsm.Witness.X64.Tramp.eq_add_of_inRange
    ProverAsm.Witness.X64.Tramp.eq_add_of_inRange
  · have := (regs10_ok hx).1.1 j hj
    unfold Unm at hu; simp_all
  · have := (regs10_ok hx).2.2.2.2.2.2.2.2.2.1.1 j hj
    unfold Unm at hu; simp_all

omit [Host] hx in
/-- A byte of `lim`'s ranges, in the frame or the accumulator, is in one of them. -/
theorem inLim_fs {env : Env} (h0 : env.regions[0]? = some (x.fb, 88))
    (h9 : env.regions[9]? = some (x.slot, 56)) {lim : List (Nat × Nat × Nat)}
    (hq : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 88) ∨ (q.1 = 9 ∧ q.2.2 ≤ 56)) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + p.2.2) : InRange x.fb 88 a ∨ InRange x.slot 56 a := by
  obtain ⟨p, hp, h'⟩ := h
  rcases hq p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (inLim_one h0 (lim := [p]) (fun q hq' ↦ by
      rw [List.mem_singleton] at hq'; subst hq'; exact ⟨h1, h2⟩) ⟨p, List.mem_singleton_self _, h'⟩)
  · exact .inr (inLim_one h9 (lim := [p]) (fun q hq' ↦ by
      rw [List.mem_singleton] at hq'; subst hq'; exact ⟨h1, h2⟩) ⟨p, List.mem_singleton_self _, h'⟩)

/-- **`PR` across an edge** whose writes are in the frame and the accumulator, from `35` on. -/
theorem PR.step {g : Nat → BitVec 64} {d d' : MachineData} {env : Env} (henv : env.vars = g)
    (hP : PR x g d) (h0 : env.regions[0]? = some (x.fb, 88))
    (h9 : env.regions[9]? = some (x.slot, 56)) (hk : Kept d.dmem d'.dmem)
    {lim : List (Nat × Nat × Nat)}
    (hq : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 88) ∨ (q.1 = 9 ∧ q.2.2 ≤ 56))
    (hs : SameOutside d.dmem d'.dmem fun a ↦ ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) (hdf : d'.df = d.df)
    {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (35 ≤ q.1)) = true) :
    PR x (gOf σ env) d' := by
  obtain ⟨hv, h26, hdf0, hrt⟩ := hP
  subst henv
  refine ⟨vG_gOf hσ hv, ?_, hdf.trans hdf0, hrt.frame hk hs fun a h ↦
    fs_off hx (inLim_fs (x := x) h0 h9 hq h)⟩
  rw [gOf_keep' fun q hq h ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega]
  exact h26

end Cx

/-! ## The prologue and `__tls_get_addr` -/

omit [Host] in
/-- A smaller stack of the same RSP is in a larger one. -/
theorem scratchRet_mono {m : MachineData} {a S : Nat} (hst : StackOk m S) (h : a ≤ S) {p : BitVec 64}
    (hp : scratchRet m a p) : scratchRet m S p := by
  have h1 := hst.1
  have h2 := hst.2.1
  unfold scratchRet InRange at *
  bv_omega

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

/-- **The prologue**: from the entry to `__tls_get_addr`'s call (`c12`). -/
theorem edgeE (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH entry (PE x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k x.m0 80 x.Out NoH c12 (PE x) g st') st := by
  obtain ⟨hv, hva, hdf, hso⟩ := hA.p
  have hreg : (entry.envAt k g st.data).regions = x.regs10 := regions_rs10 hx rfl hA.fixed hv
  refine At2.walk hp hA wE ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hB := hA.nextF (H' := NoH) (P' := PE x) (B := c12) hm hpc ok_wE.1
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wE.2 (h.elim id False.elim))) ?_
  · exact hB
  · simp only [c12, List.mem_singleton] at hq
    subst hq
    exact slotA_eval hv (by
      rw [show (c12.envAt k (gOf [] (entry.envAt k g st.data)) st'.data).regions = x.regs10 from
        regions_rs10 hx rfl hA.fixed hv]; rfl)
  · refine ⟨hv, hva, hm.df.trans hdf, (hso.trans (hm.sameOutside_within hA.wf
      (writes_of_edgeOkF ok_wE.1))).mono fun a h ↦ h.elim id fun h ↦
        inLim_one (r := 0) (n := 80) (by rw [hreg]; rfl) (fun q hq ↦ ?_) h⟩
    simp only [limF, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, le_refl _⟩

/-- **`__tls_get_addr`**, through its procedure linkage table entry: from `c12` to `c14`, RAX the
module's block `tb + dtp`, the runtime kept. -/
theorem edge12 (hp : Placed code k) (htls : TlsGetAddrSpec x.rt x.S' x.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c12 (PE x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 80 x.Out NoH c14 (fun g d ↦ PR x g d ∧ VA x g) g' st') st := by
  obtain ⟨hv, hva, hdf, hso⟩ := hA.p
  have hreg : (c12.envAt k g st.data).regions = x.regs10 := regions_rs10 hx rfl hA.fixed hv
  have hS := hx.hS
  have hst := hx.st
  refine At2.walk hp hA w12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hok, hcov, hrdi, hrsp, hwr⟩ := ok_w12
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 : SameOutside x.m0.dmem st1.data.dmem x.Fr :=
    (hso.trans (hm.sameOutside_within hA.wf hwr)).mono fun a h ↦ h.elim id fun h ↦
      inLim_one (r := 0) (n := 80) (by rw [hreg]; rfl) (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) h
  have hfrJ : ∀ p, x.Fr p → ¬ VJc x.E x.M x.cell p := fun p h ↦
    hx.J p (frame_scratch' hx (by unfold Fr InRange at h; unfold InRange; omega))
  have hrsp1 : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 80 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (c12.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (show (c12.envAt k g st.data).regions[0]? = some (x.fb, 88) by rw [hreg]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = addrOf workerIdTlsIndex := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    rfl
  -- The runtime's precondition at the call.
  have hpre0 : RtPre x.rt (x.S' + 80) x.σ x.m0 :=
    ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst (by omega), hx.rtAt.1, hx.rtAt.2.1,
      fun p h ↦ (hx.off p (.inr (scratchRet_mono hst (by omega) h))).1, hx.rtAt.2.2,
      fun l hl i hi h ↦ (hx.off _ (.inr (scratchRet_mono hst (by omega) h))).2.1 l hl i hi
        (by simp [InRange])⟩
  have hpre1 : RtPre x.rt x.S' x.σ st1.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push hpre0 hrsp1 hk1 hso1
  have htlsJ : ∀ i < 16, VJc x.E x.M x.cell (addrOf workerIdTlsIndex + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (inRange_of_lt _ hi))))))))))
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt x.σ
  -- The call's scratch stack is outer memory, below the frame on the claim's stack.
  have hlow' : ∀ p, scratch st1.data x.S' p →
      InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - 80) p := fun p h ↦ by
    unfold scratch at h
    unfold InRange at h ⊢
    rw [hrsp1] at h
    have h1 := hst.1
    have h2 := hst.2.1
    bv_omega
  have hlowR : ∀ p, InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - 80) p →
      scratchRet x.m0 x.S p := fun p h ↦ by
    unfold scratchRet InRange at *
    omega
  have hlow : ∀ p, scratch st1.data x.S' p → x.Out p := fun p h ↦ .inr (hlow' p h)
  refine (At2.call hA hm hpc hspec ⟨hpre1, by rw [hrdi1]; exact fun i hi ↦ hk1 _ (hx.inv.tls.1 i hi),
      by rw [hrdi1]; exact hx.inv.noWrap.2.2.2.2.2.2.2.1, hdf1⟩ rfl
      (σ := []) (res := [(.rax, 26)]) (resM := []) (p := 10) (lim := [(0, 0, 8)]) (clim := [])
      (cp := []) (H' := NoH) (P' := fun g d ↦ PR x g d ∧ VA x g)
      (Rc := fun a ↦ x.σ.own a ∨ scratch st1.data x.S' a ∨ (st1.data.dmem.get? a).isNone)
      hok fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hlive, hrax⟩, hdf2⟩ := hq
  have hsv := hpost.1
  have hso2 := hpost.2.2.2.1
  -- The ghosts after the call: RAX in `26`, the others kept.
  have hg : ∀ j, j ≠ 26 → gC [] [(.rax, 26)] [] (c12.envAt k g st.data) st2.data j = g j :=
    fun j hj ↦ by simp [gC, beq_false_of_ne (Ne.symm hj), sv, Sym.eval]; rfl
  have hg26 : gC [] [(.rax, 26)] [] (c12.envAt k g st.data) st2.data 26 = reg st2.data .rax := by
    simp [gC]
  have htlsW : wordOf st1.data.dmem (reg st1.data .rdi + 8#64) 8 = x.dtp := by
    rw [hrdi1, ← hx.inv.tls.2.2]
    refine wordOf_congr fun i hi ↦ hso1 _ fun h ↦ hfrJ _ h ?_
    rw [add_add]
    exact htlsJ _ (by omega)
  have h26 : gC [] [(.rax, 26)] [] (c12.envAt k g st.data) st2.data 26 =
      x.tb + BitVec.ofNat 64 x.dtp := by rw [hg26, hrax, htlsW]
  have hv' : VG x (gC [] [(.rax, 26)] [] (c12.envAt k g st.data) st2.data) :=
    fun j h1 h2 h3 ↦ (hg j h3).trans (hv j h1 h2 h3)
  have hfix' := hA.fixed.of_low fun j hj ↦ hg j (by omega)
  have hreg' : (c14.envAt k (gC [] [(.rax, 26)] [] (c12.envAt k g st.data) st2.data)
      st2.data).regions = x.regs10 := regions_rs10 hx rfl hfix' hv'
  refine ⟨⟨hso2.mono fun a h ↦ .inr (.inl (h.elim .inl fun h ↦ h.elim (.inr ∘ .inl)
      fun h ↦ h.elim False.elim (.inr ∘ .inr))), fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_, hsv.2,
      hsv.1⟩, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), fun q hq ↦ ?_,
    (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _) hcov
      (h.elim id False.elim)), ⟨hv', h26, hdf2, ?_⟩, fun j hj ↦ (hg j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)).trans (hva j hj)⟩
  · -- The callee's footprint: the runtime's, its stack, or no data memory at the call.
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (hlow a h)
    · refine .inr ?_
      unfold Unm
      cases h0 : x.m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk1 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  · -- The regions are none of it.
    rw [hreg] at hb
    rcases h with h | h | h
    · exact regs10_out hx hb hi (.inl h)
    · exact regs10_out hx hb hi (hlow _ h)
    · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n (by rw [hreg]; exact hb) i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · simp only [c14, loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact cellA_eval hx h26 (by rw [hreg']; rfl)
    · exact slotA_eval hv' (by rw [hreg']; rfl)
  · -- The runtime after the call, with no block of the claim's.
    have htls1 : TlsScratch x.σ x.M.T x.tbs x.off x.lines st1.data.dmem :=
      tls_frame hx.tls hk1 hso1 fun p h i hi ↦
        (hx.off p (.inr (frame_scratch' hx (by unfold Fr InRange at h; unfold InRange; omega)))).2.2 i hi
    exact RtNow.of_rtPost hx.tls htls1 (fun p h ↦ .inl h) hk1 hpost (fun _ h ↦ h.elim)
      (fun i hi p hp h ↦ (hx.off p (.inr (hlowR p (hlow' p h)))).2.2 i hi (.inl hp))
      (by rw [hlive]; rfl) fun b hb ↦ by cases hb

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
