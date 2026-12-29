module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.StepE

/-!
# `median3_rec`: the second and third calls, and back to the median's block

`k1_step`, `k2_step`: the calls on the runs at `b` and at `c`, each to the cut after it, its result
a word of `xs`. `k3_step`: the three results are `md`'s `a`, `b`, `c`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at `k2`: the calls', the first two results words of `xs`. -/
def PK2 [Kraken.Labels] (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PK rt σ m0 g d ∧ Elem v len (g 25) ∧ Elem v len (g 29)

/-- The facts at `k3`: the direction flag clear, the runtime's invariant, the three results words
of `xs`. -/
def PK3 [Kraken.Labels] (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Elem v len (g 25) ∧ Elem v len (g 29) ∧ Elem v len (g 30)

theorem frameCut_k1 : FrameCut k1 := ⟨rfl, fun q hq => by simpa [k1] using hq⟩
theorem frameCut_k2 : FrameCut k2 := ⟨rfl, fun q hq => by simpa [k2] using hq⟩
theorem frameCut_k3 : FrameCut k3 := ⟨rfl, fun q hq => by simpa [k3] using hq⟩

section
variable [Host] {rt : Runtime} {S S' N : Nat} {σ : RtState} {sizes xs : List Nat}
  {v c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A later call's precondition**: from a cut with the frame and the closure, RBP, R12, R13 the
run's length and offsets, the run's start in ghost `j`. -/
theorem kcall_pre (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH A P g st (rtRel σ.own)) (hc : FrameCut A) (hrs : A.rs = rs0)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, 64)] = true)
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem)
    (h26 : g 26 = BitVec.ofNat 64 (q8v m0)) (h27 : g 27 = BitVec.ofNat 64 (32 * q8v m0))
    (h28 : g 28 = BitVec.ofNat 64 (56 * q8v m0)) (hn8 : 8 ≤ (reg m0 .rcx).toNat)
    (hN : (reg m0 .rcx).toNat < 8 * N) {j : Nat} (hrun : RunAt v xs.length (reg m0 .rcx).toNat (g j))
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var j) ∧
      Sy.reg .rsi = some (.bin .add .W64 (.var j) (.var 27)) ∧
      Sy.reg .rdx = some (.bin .add .W64 (.var j) (.var 28)) ∧
      Sy.reg .rcx = some (.var 26) ∧ Sy.reg .r8 = some (.ptr 1 0)) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 ∧
      (Median3Pre rt S' σ sizes xs v c sp st1.data ∧ (reg st1.data .rcx).toNat < N) := by
  have hS : 64 ≤ S := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hregs
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkeep := keeps_leaf hpre hS hA hc hm hw
  have hinv1 := inv_leaf hpre hS hA hc.1 hm hw hinv
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 72) := by
    show (A.regions g)[0]? = _; rw [Cut.regions_get, hrs]; rfl
  have hb1 : (A.envAt k g st.data).regions[1]? = some (g 8, 8) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have e8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) r1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, z0, BitVec.add_zero, e17]
  have hqd : q8v m0 = (reg m0 .rcx).toNat / 8 := rfl
  have hrdi : reg st1.data .rdi = g j := hm.regs .rdi (.var j) r2
  have hrsi : reg st1.data .rsi = g j + BitVec.ofNat 64 (8 * (4 * q8v m0)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r3]
    show BinOp.apply .add .W64 (g j) (g 27) = _
    rw [add64, h27, show 32 * q8v m0 = 8 * (4 * q8v m0) by omega]
  have hrdx : reg st1.data .rdx = g j + BitVec.ofNat 64 (8 * (7 * q8v m0)) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r4]
    show BinOp.apply .add .W64 (g j) (g 28) = _
    rw [add64, h28, show 56 * q8v m0 = 8 * (7 * q8v m0) by omega]
  have hqn : (reg st1.data .rcx).toNat = q8v m0 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ r5]
    show (g 26).toNat = _
    rw [h26, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (reg m0 .rcx).isLt)]
  have hr8 : reg st1.data .r8 = reg m0 .r8 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 (.ptr 1 0) r6]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1, z0, BitVec.add_zero, e8]
  refine ⟨hrsp, callee_pre hpre hS' hrsp (hA.kept.trans hk1) hkeep hinv1
    ((Coarsen.df_leaf hm).trans hdf) (by rw [hqn]; omega) ?_ hr8, by rw [hqn]; omega⟩
  rw [hqn]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [hrdi]; exact hrun.mono (by omega)
  · rw [hrsi]; exact hrun.shift (by omega)
  · rw [hrdx]; exact hrun.shift (by omega)

/-- **The second call**, on the runs at `b`. -/
theorem k1_step (hp : Placed code k) (hrec : Median3LtS Stp rt S' N) (hS' : S' + 64 ≤ S)
    (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hN : (reg m0 .rcx).toNat < 8 * N)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH k1 (PK1 rt σ v xs.length m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 64 (Out σ S m0) NoH k2 (PK2 rt σ v xs.length m0) g' st' (rtRel σ.own)) ∨ Stp st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hinv, hn8, h26, h27, h28⟩, e25⟩ := hA.p
  obtain ⟨-, -, -, -, hruns, -⟩ := pre_parts hpre
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hrsp, hPc⟩ := kcall_pre hpre hS' hA frameCut_k1 rfl hm wwK1 hdf hinv h26 h27 h28 hn8 hN
    (j := 4) (by rw [h4]; exact hruns _ (by simp)) regsK1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine Eventually.mono (At2.callS (Stp := Stp) hA hm hpc (hrec σ sizes xs v c sp) hPc rfl
    (σ := σK2) (res := [(.rax, 29)]) (resM := []) (p := 2) (lim := [(0, 0, 64)]) (clim := [])
    (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data S' a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    okK1K2 ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hpost, ⟨i, hi, hrax⟩, hdf2⟩
  exact ⟨call_eff hpre hS hS' hA rfl hk1 hrsp hpost, (fun c hc => by cases hc),
    fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 29)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) False.elim),
    ⟨hdf2, hpost.2.1, hn8, h26, h27, h28⟩, e25, ⟨i, by omega, hrax⟩⟩

/-- **The third call**, on the runs at `c`. -/
theorem k2_step (hp : Placed code k) (hrec : Median3LtS Stp rt S' N) (hS' : S' + 64 ≤ S)
    (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hN : (reg m0 .rcx).toNat < 8 * N)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH k2 (PK2 rt σ v xs.length m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 64 (Out σ S m0) NoH k3 (PK3 rt σ v xs.length) g' st' (rtRel σ.own)) ∨ Stp st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hinv, hn8, h26, h27, h28⟩, e25, e29⟩ := hA.p
  obtain ⟨-, -, -, -, hruns, -⟩ := pre_parts hpre
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hrsp, hPc⟩ := kcall_pre hpre hS' hA frameCut_k2 rfl hm wwK2 hdf hinv h26 h27 h28 hn8 hN
    (j := 3) (by rw [h3]; exact hruns _ (by simp)) regsK2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine Eventually.mono (At2.callS (Stp := Stp) hA hm hpc (hrec σ sizes xs v c sp) hPc rfl
    (σ := σK3) (res := [(.rax, 30)]) (resM := []) (p := 2) (lim := [(0, 0, 64)]) (clim := [])
    (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data S' a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    okK2K3 ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hpost, ⟨i, hi, hrax⟩, hdf2⟩
  exact ⟨call_eff hpre hS hS' hA rfl hk1 hrsp hpost, (fun c hc => by cases hc),
    fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 30)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) False.elim),
    hdf2, hpost.2.1, e25, e29, ⟨i, by omega, hrax⟩⟩

/-- **Back to the median's block**: the three results are `a`, `b`, `c`. -/
theorem k3_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3Pre rt S σ sizes xs v c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH k3 (PK3 rt σ v xs.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ c v xs.length) g' st' (rtRel σ.own)) st := by
  obtain ⟨hdf, hinv, e25, e29, e30⟩ := hA.p
  have e8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK3 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact .done _ ⟨_, md_at hpre hS hA hm hpc okK3Md
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
      (h.elim id False.elim)))
    (keeps_leaf hpre hS hA frameCut_k3 hm wwK3) (by show g 17 = _; rw [← hA.fixed.base]; simp) e8
    ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA rfl hm wwK3 hinv,
      load_clos hpre (r := 1) (by show some (g 8, 8) = _; rw [e8]) (keeps_at hpre hS hA frameCut_k3),
      e25, e29, e30⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
