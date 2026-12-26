module

public import ProverAsm.Bus.X64.Sort.Median3B.Call

/-!
# `median3_rec<&LeafBlock>`: the entry and the calls

`e_step`: below 8 to the median's block `md`, `a`, `b`, `c` its three words; from 8 the first call, on the runs of
`n / 8` at `a`, `a + 4 (n / 8)`, `a + 7 (n / 8)`, to `k1`. `k1_step`, `k2_step`: the calls on the runs at `b` and at
`c`. `k3_step`: the three results are `md`'s `a`, `b`, `c`.
-/

namespace ProverAsm.Bus.X64.Sort.Median3B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure0

set_option Elab.async false

@[expose] public section

/-- The facts at `md`: the direction flag clear, the runtime's invariant, `a`, `b`, `c` words of the slice. -/
def PMd (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Elem v len (g 19) ∧ Elem v len (g 20) ∧ Elem v len (g 21)

/-- The run's length `n / 8` of the calls. -/
abbrev q8v (m0 : MachineData) : Nat := (reg m0 .rcx).toNat / 8

/-- The facts at the calls: the direction flag clear, the runtime's invariant, `n ≥ 8`, the run's length and offsets
`n / 8`, `32 (n / 8)`, `56 (n / 8)`. -/
def PK (rt : Runtime) (σ : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ 8 ≤ (reg m0 .rcx).toNat ∧ g 26 = BitVec.ofNat 64 (q8v m0) ∧
    g 27 = BitVec.ofNat 64 (32 * q8v m0) ∧ g 28 = BitVec.ofNat 64 (56 * q8v m0)

/-- The facts at `k1`: the first result a word of the slice. -/
def PK1 (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PK rt σ m0 g d ∧ Elem v len (g 25)

/-- The facts at `k2`: the first two results words of the slice. -/
def PK2 (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PK rt σ m0 g d ∧ Elem v len (g 25) ∧ Elem v len (g 29)

/-- The facts at `k3`: the three results words of the slice. -/
def PK3 (rt : Runtime) (σ : RtState) (v : BitVec 64) (len : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Elem v len (g 25) ∧ Elem v len (g 29) ∧ Elem v len (g 30)

/-! ## The code's arithmetic -/

theorem shr3 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt),
    show (BitVec.setWidth 8 3#64).toNat &&& 63 = 3 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shl5 (q : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, Nat.mod_mul_mod, Nat.mul_comm]

theorem mul56 (q : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (56 * q) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

/-- A run's start moved by `8 j` words: a run of `n'` words when `j + n' ≤ n`. -/
theorem RunAt.shift {v p : BitVec 64} {len n n' j : Nat} (h : RunAt v len n p) (hj : j + n' ≤ n) :
    RunAt v len n' (p + BitVec.ofNat 64 (8 * j)) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i + j, by omega, ?_⟩
  rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem RunAt.mono {v p : BitVec 64} {len n n' : Nat} (h : RunAt v len n p) (hn : n' ≤ n) : RunAt v len n' p := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩

theorem frameCut_entry : FrameCut entry := ⟨rfl, fun q hq => by cases hq⟩
theorem frameCut_k1 : FrameCut k1 := ⟨rfl, fun q hq => by simpa [k1] using hq⟩
theorem frameCut_k2 : FrameCut k2 := ⟨rfl, fun q hq => by simpa [k2] using hq⟩
theorem frameCut_k3 : FrameCut k3 := ⟨rfl, fun q hq => by simpa [k3] using hq⟩
theorem frameCut_md : FrameCut md := ⟨rfl, fun q hq => by simpa [md] using hq⟩
theorem frameCut_ms : FrameCut ms := ⟨rfl, fun q hq => by simpa [ms] using hq⟩

section
variable [Host] {rt : Runtime} {S S' N : Nat} {σ : RtState} {v : BitVec 64} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {k : Nat}

/-- **New regions of the function's own bytes**: from `p` on, read only, not wrapping; the one region that is not
read only the frame; none born. -/
theorem fresh_mine (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    {d : MachineData} (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) (hborn : B.born = [])
    (hel : ∀ r, p ≤ r → ∀ bb n, (B.regions g')[r]? = some (bb, n) →
      r ∈ B.ro ∧ 0 < n ∧ NoWrap bb n ∧ ∀ i < n, Mine σ S m0 (bb + BitVec.ofNat 64 i))
    (hnro : ∀ r b2 n2, (B.regions g')[r]? = some (b2, n2) → r ∉ B.ro →
      (b2, n2) = (rspOf m0 - BitVec.ofNat 64 64, 72)) :
    Fresh2 m0 d (Out σ S m0) B g' p := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro r hr bb n hb
  obtain ⟨hro, hn, hnw, hmine⟩ := hel r hr bb n hb
  refine ⟨fun i hi => hk.getRt (hmine i hi).2.1 (hmine i hi).1, hnw, fun r2 b2 n2 hne hb2 hro' => ?_,
    fun _ i hi => (hmine i hi).not_out hpre, fun h => by rw [hborn] at h; cases h⟩
  have hro2 : r2 ∉ B.ro := hro'.resolve_left (not_not.mpr hro)
  have he := hnro r2 b2 n2 hb2 hro2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by decide) hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  rw [rsp_sub (by omega)] at h3 h4
  exact (hmine i hi).2.2 (frame_ok hpre hS h3 (by omega)).1

/-- **Into the median's block** from a leaf whose memory keeps the function's own bytes: `a`, `b`, `c` are new
read-only regions. -/
theorem md_at (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} {σ' : List (Nat × Sym)} (hA : At2 k m0 64 (Out σ S m0) NoH A P g st (rtRel σ.own))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + md.i))
    (hok : edgeOkF 18 σ' A md 1 Sy [(0, 0, 64)] = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ [(0, 0, 64)]) a ∨ NoH g a →
      InLim (md.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) md.dirty a ∨
        NoH (gOf σ' (A.envAt k g st.data)) a)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 64)
    (hP : PMd rt σ v ps.length (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ v ps.length) (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) := by
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  set g' := gOf σ' (A.envAt k g st.data) with hg'
  obtain ⟨-, -, e19, e20, e21⟩ := id hP
  refine hA.nextF (B := md) hm hpc (k0 := 18) (σ := σ') (p := 1) (lim := [(0, 0, 64)]) hok ?_
    (fun q hq => by cases hq) (fun q hq => by cases hq) hcov hP
  refine fresh_mine hpre hS hk rfl (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
  · rw [Cut.regions_get] at hbb
    match r, hr, hbb with
    | 1, _, hbb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
      exact ⟨by decide, by decide, (elem_mine hpre e19).1, (elem_mine hpre e19).2⟩
    | 2, _, hbb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
      exact ⟨by decide, by decide, (elem_mine hpre e20).1, (elem_mine hpre e20).2⟩
    | 3, _, hbb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
      exact ⟨by decide, by decide, (elem_mine hpre e21).1, (elem_mine hpre e21).2⟩
    | r + 4, _, hbb => cases hbb
  · rw [Cut.regions_get] at hb2
    match r, hb2, hro with
    | 0, hb2, _ => rw [← Option.some.inj hb2]; exact congrArg (·, 72) e17
    | 1, _, hro => exact absurd (by decide) hro
    | 2, _, hro => exact absurd (by decide) hro
    | 3, _, hro => exact absurd (by decide) hro
    | r + 4, hb2, _ => cases hb2

/-- **From the entry**: below 8 to `md`; from 8 the first call, to `k1`. -/
theorem e_step (hp : Placed code k) (hrec : Median3BSpecLt rt S' N) (hS' : S' + 64 ≤ S)
    (hpre : Median3BPre rt S σ v ps key m0) (hN : (reg m0 .rcx).toNat < 8 * N) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ v ps.length) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 64 (Out σ S m0) NoH k1 (PK1 rt σ v ps.length m0) g st (rtRel σ.own)) ∨ AtStop st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 64 ≤ S := by omega
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ.own)
  obtain ⟨-, -, -, hn1, hrun, -, -⟩ := id hpre
  have h5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := g0_reg .rsi
  have h3 : g0 m0 3 = reg m0 .rdx := g0_reg .rdx
  have h2 : g0 m0 2 = reg m0 .rcx := g0_reg .rcx
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  let E := entry.envAt k (g0 m0) m0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below 8: the median of `a`, `b`, `c`
    have el : ∀ p ∈ [reg m0 .rdi, reg m0 .rsi, reg m0 .rdx], Elem v ps.length p :=
      fun p hp => (hrun p hp).mono hn1
    refine .done _ (.inl ⟨_, md_at hpre hS hA hm hpc okEMd
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim)))
      g0_17
      ⟨(Coarsen.df_leaf hm).trans hA.p.1, inv_leaf hpre hS hA rfl hm wwE0 hA.p.2,
        by show Elem v ps.length (g0 m0 5); rw [h5]; exact el _ (by simp),
        by show Elem v ps.length (g0 m0 4); rw [h4]; exact el _ (by simp),
        by show Elem v ps.length (g0 m0 3); rw [h3]; exact el _ (by simp)⟩⟩)
  · -- from 8: the first call
    have hn8 : 8 ≤ (reg m0 .rcx).toNat := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits, BitVec.setWidth_eq] at h
      rw [← h2]
      simpa [BitVec.ult] using h
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    obtain ⟨r1, r2, r3, r4, r5⟩ := regsE1
    have hkeep := keeps_leaf hpre hS hA frameCut_entry hm wwE1
    have hinv := inv_leaf hpre hS hA rfl hm wwE1 hA.p.2
    have hb0 : E.regions[0]? = some (g0 m0 17, 72) := rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) r1]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, z0, BitVec.add_zero]; exact g0_17
    have hq : BinOp.apply .shr .W64 (g0 m0 2) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (q8v m0) := by
      rw [shr3, h2]
    have hrdi : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) r2).trans h5
    have hrsi : reg st1.data .rsi = reg m0 .rdi + BitVec.ofNat 64 (8 * (4 * q8v m0)) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi
        (.bin .add .W64 (.var 5) (.bin .shl .W64 q8 (.lit 5))) r3]
      show BinOp.apply .add .W64 (g0 m0 5)
        (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g0 m0 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5)) = _
      rw [hq, shl5, Coarsen.add64, h5, show 32 * q8v m0 = 8 * (4 * q8v m0) by omega]
    have hrdx : reg st1.data .rdx = reg m0 .rdi + BitVec.ofNat 64 (8 * (7 * q8v m0)) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx
        (.bin .add .W64 (.var 5) (.bin .mul .W64 q8 (.lit 56))) r4]
      show BinOp.apply .add .W64 (g0 m0 5)
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (g0 m0 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 56)) = _
      rw [hq, mul56, Coarsen.add64, h5, show 56 * q8v m0 = 8 * (7 * q8v m0) by omega]
    have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (q8v m0) := (hm.regs .rcx q8 r5).trans hq
    have hqd : q8v m0 = (reg m0 .rcx).toNat / 8 := rfl
    have hqn : (reg st1.data .rcx).toNat = q8v m0 := by
      rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (reg m0 .rcx).isLt)]
    have hPc : Median3BPre rt S' σ v ps key st1.data ∧ (reg st1.data .rcx).toNat < N := by
      refine ⟨callee_pre hpre hS' hrsp (hA.kept.trans hk1) hkeep hinv
        ((Coarsen.df_leaf hm).trans hA.p.1) (by rw [hqn]; omega) ?_, by rw [hqn]; omega⟩
      rw [hqn]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have ha := hrun _ (by simp : reg m0 .rdi ∈ [reg m0 .rdi, reg m0 .rsi, reg m0 .rdx])
      rcases hp with rfl | rfl | rfl
      · rw [hrdi]; exact ha.mono (by omega)
      · rw [hrsi]; exact ha.shift (by omega)
      · rw [hrdx]; exact ha.shift (by omega)
    refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hrec σ v ps key) hPc rfl
      (σ := σK1) (res := [(.rax, 25)]) (resM := []) (p := 1) (lim := [(0, 0, 64)]) (clim := [])
      (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data S' a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      okEK1 ?_) fun st2 h => .inr (h.imp (fun h => ⟨_, h⟩) id)
    intro st2 ⟨hpost, hrax, hdf2⟩
    refine ⟨call_eff hpre hS hS' hA rfl hk1 hrsp hpost, (fun c hc => by cases hc),
      fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 25)] [])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) False.elim),
      ⟨hdf2, hpost.2.1, hn8, hq, ?_, ?_⟩, hrax⟩
    · show BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g0 m0 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 5) = _
      rw [hq, shl5]
    · show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (g0 m0 2) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 56) = _
      rw [hq, mul56]

/-- **A later call's precondition**: from a cut with the frame, R13, R15, R12 the run's length and offsets, the run's
start in ghost `j`. -/
theorem kcall_pre (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH A P g st (rtRel σ.own)) (hc : FrameCut A) (hrs : A.rs = rs0)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, 64)] = true)
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem)
    (h26 : g 26 = BitVec.ofNat 64 (q8v m0)) (h27 : g 27 = BitVec.ofNat 64 (32 * q8v m0))
    (h28 : g 28 = BitVec.ofNat 64 (56 * q8v m0)) (hn8 : 8 ≤ (reg m0 .rcx).toNat)
    (hN : (reg m0 .rcx).toNat < 8 * N) {j : Nat} (hrun : RunAt v ps.length (reg m0 .rcx).toNat (g j))
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var j) ∧
      Sy.reg .rsi = some (.bin .add .W64 (.var j) (.var 27)) ∧
      Sy.reg .rdx = some (.bin .add .W64 (.var j) (.var 28)) ∧ Sy.reg .rcx = some (.var 26)) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 ∧
      (Median3BPre rt S' σ v ps key st1.data ∧ (reg st1.data .rcx).toNat < N) := by
  have hS : 64 ≤ S := by omega
  obtain ⟨r1, r2, r3, r4, r5⟩ := hregs
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkeep := keeps_leaf hpre hS hA hc hm hw
  have hinv1 := inv_leaf hpre hS hA hc.1 hm hw hinv
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 72) := by
    show (A.regions g)[0]? = _; rw [Cut.regions_get, hrs]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) r1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, z0, BitVec.add_zero, e17]
  have hqd : q8v m0 = (reg m0 .rcx).toNat / 8 := rfl
  have hrdi : reg st1.data .rdi = g j := hm.regs .rdi (.var j) r2
  have hrsi : reg st1.data .rsi = g j + BitVec.ofNat 64 (8 * (4 * q8v m0)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r3]
    show BinOp.apply .add .W64 (g j) (g 27) = _
    rw [Coarsen.add64, h27, show 32 * q8v m0 = 8 * (4 * q8v m0) by omega]
  have hrdx : reg st1.data .rdx = g j + BitVec.ofNat 64 (8 * (7 * q8v m0)) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r4]
    show BinOp.apply .add .W64 (g j) (g 28) = _
    rw [Coarsen.add64, h28, show 56 * q8v m0 = 8 * (7 * q8v m0) by omega]
  have hqn : (reg st1.data .rcx).toNat = q8v m0 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ r5]
    show (g 26).toNat = _
    rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (reg m0 .rcx).isLt)]
  refine ⟨hrsp, callee_pre hpre hS' hrsp (hA.kept.trans hk1) hkeep hinv1
    ((Coarsen.df_leaf hm).trans hdf) (by rw [hqn]; omega) ?_, by rw [hqn]; omega⟩
  rw [hqn]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [hrdi]; exact hrun.mono (by omega)
  · rw [hrsi]; exact hrun.shift (by omega)
  · rw [hrdx]; exact hrun.shift (by omega)

/-- **The second call**, on the runs at `b`. -/
theorem k1_step (hp : Placed code k) (hrec : Median3BSpecLt rt S' N) (hS' : S' + 64 ≤ S)
    (hpre : Median3BPre rt S σ v ps key m0) (hN : (reg m0 .rcx).toNat < 8 * N) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH k1 (PK1 rt σ v ps.length m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 64 (Out σ S m0) NoH k2 (PK2 rt σ v ps.length m0) g' st' (rtRel σ.own)) ∨ AtStop st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hinv, hn8, h26, h27, h28⟩, e25⟩ := hA.p
  have hruns := hpre.2.2.2.2.1
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hrsp, hPc⟩ := kcall_pre hpre hS' hA frameCut_k1 rfl hm wwK1 hdf hinv h26 h27 h28 hn8 hN
    (j := 4) (by rw [h4]; exact hruns _ (by simp)) regsK1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hrec σ v ps key) hPc rfl
    (σ := σK2) (res := [(.rax, 29)]) (resM := []) (p := 1) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data S' a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    okK1K2 ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hpost, hrax, hdf2⟩
  exact ⟨call_eff hpre hS hS' hA rfl hk1 hrsp hpost, (fun c hc => by cases hc),
    fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 29)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) False.elim),
    ⟨hdf2, hpost.2.1, hn8, h26, h27, h28⟩, e25, hrax⟩

/-- **The third call**, on the runs at `c`. -/
theorem k2_step (hp : Placed code k) (hrec : Median3BSpecLt rt S' N) (hS' : S' + 64 ≤ S)
    (hpre : Median3BPre rt S σ v ps key m0) (hN : (reg m0 .rcx).toNat < 8 * N) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH k2 (PK2 rt σ v ps.length m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 64 (Out σ S m0) NoH k3 (PK3 rt σ v ps.length) g' st' (rtRel σ.own)) ∨ AtStop st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hinv, hn8, h26, h27, h28⟩, e25, e29⟩ := hA.p
  have hruns := hpre.2.2.2.2.1
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hrsp, hPc⟩ := kcall_pre hpre hS' hA frameCut_k2 rfl hm wwK2 hdf hinv h26 h27 h28 hn8 hN
    (j := 3) (by rw [h3]; exact hruns _ (by simp)) regsK2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hrec σ v ps key) hPc rfl
    (σ := σK3) (res := [(.rax, 30)]) (resM := []) (p := 1) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data S' a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    okK2K3 ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hpost, hrax, hdf2⟩
  exact ⟨call_eff hpre hS hS' hA rfl hk1 hrsp hpost, (fun c hc => by cases hc),
    fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 30)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) False.elim),
    hdf2, hpost.2.1, e25, e29, hrax⟩

/-- **Back to the median's block**: the three results are `a`, `b`, `c`. -/
theorem k3_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3BPre rt S σ v ps key m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH k3 (PK3 rt σ v ps.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ v ps.length) g' st' (rtRel σ.own)) st := by
  obtain ⟨hdf, hinv, e25, e29, e30⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK3 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact .done _ ⟨_, md_at hpre hS hA hm hpc okK3Md
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim)))
    (by show g 17 = _; rw [← hA.fixed.base]; simp)
    ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA rfl hm wwK3 hinv, e25, e29, e30⟩⟩

end

end

end ProverAsm.Bus.X64.Sort.Median3B
