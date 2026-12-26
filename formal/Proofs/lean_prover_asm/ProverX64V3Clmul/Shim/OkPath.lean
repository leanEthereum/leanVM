module

public import ProverX64V3Clmul.Shim.Dispatch
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the proof's bytes

`cpu::prove`'s result a proof: its length written to the output; longer than the buffer, its
buffer given back and the status `3` (`afterFree105`); else (`fits`) its bytes copied to the buffer
by `memcpy` (`memcpy_call`), its buffer given back, the first drop loop with the status `0`.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- At `.LBB32_28`: the proof's length written, within the buffer's capacity. -/
def QFits [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ bs.length ≤ c.cap ∧ PF C c x r dp rb rb bs.length 0 g d

/-- Past `memcpy`: the proof's bytes in the buffer. -/
def QCopied [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input)
    (r : Run) (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ bs.length ≤ c.cap ∧ PF C c x r dp rb rb bs.length 0 g d ∧
    BytesAt d.dmem c.buf bs

/-- Past the proof's buffer's `free`, the proof longer than the buffer's capacity. -/
def QLong [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ c.cap < bs.length ∧ PF C c x r dp rb [] bs.length 0 g d

/-- A word's 8 bytes read as `wordOf` does. -/
theorem natAt_wordOf {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat}
    (h : NatAt R d a 8 v) : wordOf d a 8 = v :=
  (wordAt_of_digits h.1 fun i hi ↦ (h.2.1 i (by simpa [leBytes] using hi)).trans (by
    simp only [leBytes, List.getElem_map, List.getElem_range, Option.some.injEq]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat']
    omega)).2

/-- `a ≤ b` as the walk tests it. -/
theorem le_cond [Kraken.Labels] (env : Env) (a b : Sym) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
      decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  show (CmpOp.apply .ult .W64 _ _ || CmpOp.apply .eq .W64 _ _) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : (a.eval env).toNat < (b.eval env).toNat
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : a.eval env = b.eval env
    · simp [h']
    · have : ¬ (a.eval env).toNat ≤ (b.eval env).toNat := fun hle ↦
        h' (BitVec.eq_of_toNat_eq (by omega))
      simp [h, h', this]

/-- The buffer's capacity is a word. -/
theorem he_cap_lt [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop} (he : EntryHyp c x R) :
    c.cap < 2 ^ 64 := by
  have := (he.output.2.2.1.2 1 (by simp)).1
  simpa using this

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The output's capacity word** at a cut past `start`. -/
theorem out_cap (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) :
    (Sym.load 2 8 8).eval (A.envAt c.k g s.data) = BitVec.ofNat 64 c.cap := by
  have hb2 : (A.envAt c.k g s.data).base 2 = c.outp := Env.base_eq (base2 hA2 hA.fixed s.data _)
  have hw : WordAt (fun _ ↦ True) c.m0.dmem (at' c.outp 8) c.cap := he.output.2.2.1.2 1 (by simp)
  show (A.envAt c.k g s.data).load 2 8 8 = _
  rw [load8, hb2]
  congr 1
  rw [← natAt_wordOf hw]
  exact wordOf_congr fun i hi ↦ by
    show s.data.dmem.get? _ = _
    rw [addr_add, outp_kept he hA0 hA2 hdirty hA (by omega)]

/-- **The output's buffer word** at a cut past `start`. -/
theorem out_buf (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) :
    (Sym.load 2 0 8).eval (A.envAt c.k g s.data) = c.buf := by
  have hb2 : (A.envAt c.k g s.data).base 2 = c.outp := Env.base_eq (base2 hA2 hA.fixed s.data _)
  have hw : WordAt (fun _ ↦ True) c.m0.dmem (at' c.outp 0) c.buf.toNat :=
    he.output.2.2.1.2 0 (by simp)
  show (A.envAt c.k g s.data).load 2 0 8 = _
  rw [load8, hb2]
  have : wordOf s.data.dmem (c.outp + BitVec.ofNat 64 0) 8 = c.buf.toNat := by
    rw [← natAt_wordOf hw]
    exact wordOf_congr fun i hi ↦ by
      rw [addr_add, outp_kept he hA0 hA2 hdirty hA (by omega)]
  show BitVec.ofNat 64 (wordOf s.data.dmem _ 8) = _
  rw [this]
  simp

/-- A proof's words: its length, capacity, buffer and blocks. -/
theorem ok_res {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {bs : List UInt8}
    (hres : r.cpu C x = .ok bs) :
    resF g 3 = bs.length ∧ bs.length ≤ resF g 1 ∧ resF g 1 < 2 ^ 63 ∧
      BytesAt dp (BitVec.ofNat 64 (resF g 2)) bs ∧ rb = vecBlock 1 (resF g 1) (resF g 2) := by
  have h := hp.res
  rw [hres] at h
  exact h.2

/-- The proof's length's ghost (73). -/
theorem g73_eq {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {bs : List UInt8}
    (hres : r.cpu C x = .ok bs) : g 73 = BitVec.ofNat 64 bs.length := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← (ok_res hp hres).1]
  simp [resF, Nat.mod_eq_of_lt (g 73).isLt]

/-- **Past the proof's buffer's `free`**, the proof longer than the buffer: the status `3`. -/
theorem long_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterFree105 (QLong C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨bs, hres, hlt, hp⟩ := hA.p
  have hW := hp.W_ok hres
  simp only [hlt, ↓reduceIte] at hW
  exact At2.walk H.hp hA wAfterFree105 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ PF.toL2 H rfl hA hp (by rw [hW]) (by rw [hW]) (by rw [hW]) hm hpc
      (σ := [(29, .lit 3)]) (lim := []) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) (fun j hj ↦ gOf_notin _ (by simpa using fun h ↦ hj h.symm))
      (by rw [hW]; rfl), trivial⟩

/-- **The proof's length written**: within the buffer to `fits`; else its buffer given back, the
status `3`. -/
theorem okPath_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    (KF : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH fits (QFits C c x r dp rb) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH okPath (QOk C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, bs, hres⟩ := hA.p
  obtain ⟨h3, hle1, -, -, hrb⟩ := ok_res hp hres
  have h73 := g73_eq hp hres
  have hlen : bs.length < 2 ^ 64 := by rw [← h3]; exact (g 73).isLt
  have hcap := out_cap H.he rfl rfl rfl hA
  have hcapLt : c.cap < 2 ^ 64 := by
    have := he_cap_lt H.he
    exact this
  have hcond : (SBool.or (.cmp .ult .W64 (.var 73) (.load 2 8 8))
      (.cmp .eq .W64 (.var 73) (.load 2 8 8))).eval (okPath.envAt c.k g s.data) =
      decide (bs.length ≤ c.cap) := by
    rw [le_cond, hcap, eval_var, h73, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hcapLt]
  have hW := hp.W_ok hres
  refine At2.walk H.hp hA wOkPath ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Within the buffer.
    have hle : bs.length ≤ c.cap := by
      have := hc.1
      beta_reduce at this
      rw [hcond] at this
      simpa using this
    have hk : Keeps g (gOf [(66, .var 73)] (okPath.envAt c.k g s.data)) := fun j _ _ _ _ h66 _ ↦
      gOf_notin _ (by simpa using fun h ↦ h66 h.symm)
    exact KF _ _ (PF.next H.he (B := fits) rfl rfl rfl hA hp hm hpc (σ := [(66, .var 73)])
      (lim := [(2, 16, 24)]) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) hk h73 ((gOf_notin _ (by simp)).trans hp.gw.fpc) ⟨hlen, by decide⟩
      (fun q hq ↦ by simpa [fits, mk] using hq) (fun _ h ↦ by cases h)
      (P' := QFits C c x r dp rb) fun hp' ↦ ⟨bs, hres, hle, hp'⟩)
  · -- Longer, no buffer.
    have hlt : c.cap < bs.length := by
      have := hc.2.1
      beta_reduce at this
      rw [hcond] at this
      simpa using this
    have h1 : resF g 1 = 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 1) rfl] at this
      simpa using this
    simp only [hlt, ↓reduceIte] at hW
    have hp' := hp.repend (pend' := []) (by rw [hrb, h1]; rfl)
    refine PF.toL2' H rfl hA hp' (by rw [hW]) hm hpc (σ := [(66, .var 73), (29, .lit 3)])
      (lim := [(2, 16, 24)]) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) (hp.gw.mono (fun j hj ↦ gOf_notin _ (by simp; omega))
        (by rw [hW]; exact h73) (by rw [hW]; exact (gOf_notin _ (by simp)).trans hp.gw.fpc)
        (by rw [hW]; exact ⟨hlen, (by decide : (0 : Nat) < 2 ^ 64)⟩)) (by rw [hW]; rfl)
  · -- Longer: its buffer given back.
    have hlt : c.cap < bs.length := by
      have := hc.2.1
      beta_reduce at this
      rw [hcond] at this
      simpa using this
    have h1 : resF g 1 ≠ 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 1) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := [(BitVec.ofNat 64 (resF g 2), 1 * resF g 1)])
      (by rw [hrb]; simp [vecBlock, h1])
    have hk : Keeps g (gOf [(66, .var 73)] (okPath.envAt c.k g s.data)) := fun j _ _ _ _ h66 _ ↦
      gOf_notin _ (by simpa using fun h ↦ h66 h.symm)
    refine (PF.free H.he H.hfree (B := afterFree105) (P' := QLong C c x r dp rb) rfl rfl rfl rfl
      rfl hA hp' hm hpc rfl (lim := [(0, 0, 8), (2, 16, 24)]) (by heavy_decide) (by rfl)
      (by heavy_decide) ?_ (sg := [(66, .var 73)]) (by heavy_decide) (by heavy_decide) hk h73
      ((gOf_notin _ (by simp)).trans hp.gw.fpc) ⟨hlen, by decide⟩ (fun _ h ↦ by cases h) rfl
      fun _ hp2 ↦ ⟨bs, hres, hlt, hp2⟩).bind fun _ h ↦ long_final H h
    refine (hm.regs .rdi (.var 72) (by heavy_decide)).trans ?_
    simp [resF, eval_var]

end

end

end ProverX64V3Clmul.Shim
