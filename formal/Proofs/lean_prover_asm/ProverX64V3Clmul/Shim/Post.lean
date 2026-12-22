module

public import ProverX64V3Clmul.Shim.Loop2
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: past `cpu::prove`, the facts

- `Run.cpu`: `cpu::prove`'s result on the run's program; `Run.W_eq`: the entry's writes are then
  `proveWrites` of it;
- `GW`: the ghosts every cut past `start` knows (the witness's `Vec`, the program's bytes, the
  output's `length` and `fault_pc` words);
- `PF`: the facts past `cpu::prove`: the result's words (ghosts `70` to `82`) and its blocks `rb` in
  the memory `dp` right after the call, the blocks still to give back `pend` before the witness's
  and the program's;
- `to_entry`: a leaf at a drop loop's entry, the result's blocks given back.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- `cpu::prove`'s result on the run's program. -/
def Run.cpu (C : Callees (EntryTypes Trace Block)) (x : Input) (r : Run) :
    Except (ProveError (EntryTypes Trace Block)) (List UInt8) :=
  proveBytes C x.prog x.input r.program r.program.decoded.witness x.rho

/-- The result's words from the ghosts `70` on. -/
def resF (g : Nat → BitVec 64) (k : Nat) : Nat := (g (70 + k)).toNat

/-- **The entry's writes past a rate below `2^32`**: `proveWrites` of `cpu::prove`'s result. -/
theorem Run.W_eq {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input} {r : Run}
    (h : x.rho < 2 ^ 32) :
    r.W C c x = ProverAsm.Model.Shim.proveWrites (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) c.buf.toNat c.cap (r.cpu C x) := by
  simp only [Run.W, entryWrites, Run.cpu]
  simp only [show ¬ 2 ^ 32 ≤ x.rho by omega, ↓reduceIte]

/-- **The ghosts every cut past `start` knows**: the witness's `Vec` (21, 24, 25), the program's
bytes (100 to 126), the output's `length` and `fault_pc` (66, 67) as `L` and `F`. -/
structure GW (r : Run) (L F : Nat) (g : Nat → BitVec 64) : Prop where
  wptr : g 21 = BitVec.ofNat 64 r.wptr
  wlen : g 24 = BitVec.ofNat 64 r.wlen
  wcap : g 25 = BitVec.ofNat 64 r.wcap
  prog : ∀ i < 216, r.pbytes.getD i 0 = byteOf (g (100 + i / 8)) (i % 8)
  len : g 66 = BitVec.ofNat 64 L
  fpc : g 67 = BitVec.ofNat 64 F
  lt : L < 2 ^ 64 ∧ F < 2 ^ 64

/-- `GW` under ghosts that keep the ones it reads. -/
theorem GW.mono {r : Run} {L F : Nat} {g g' : Nat → BitVec 64} (h : GW r L F g)
    (hg : ∀ j, (j = 21 ∨ j = 24 ∨ j = 25 ∨ (100 ≤ j ∧ j < 127)) → g' j = g j)
    {L' F' : Nat} (hL : g' 66 = BitVec.ofNat 64 L') (hF : g' 67 = BitVec.ofNat 64 F')
    (hlt : L' < 2 ^ 64 ∧ F' < 2 ^ 64) : GW r L' F' g' where
  wptr := (hg 21 (by omega)).trans h.wptr
  wlen := (hg 24 (by omega)).trans h.wlen
  wcap := (hg 25 (by omega)).trans h.wcap
  prog i hi := by rw [hg _ (.inr (.inr (.inr ⟨by omega, by omega⟩)))]; exact h.prog i hi
  len := hL
  fpc := hF
  lt := hlt

/-- The blocks to give back, as in `dh'` where it agrees with `dh` on them. -/
theorem Rt.dh [Kraken.Labels] {c : Ctx} {todo : List HeapBlock} {dh dh' d : DataMem} (h : Rt c todo dh d)
    (ha : ∀ b ∈ todo, ∀ i < b.2, dh.get? (b.1 + BitVec.ofNat 64 i) = dh'.get? (b.1 + BitVec.ofNat 64 i)) :
    Rt c todo dh' d :=
  let ⟨σ, hn, ht⟩ := h
  ⟨σ, hn, ht.1, fun b hb ↦ let ⟨h1, h2, h3⟩ := ht.2 b hb; ⟨h1, h2, fun i hi ↦ (h3 i hi).trans (ha b hb i hi)⟩⟩

/-- **The facts past `cpu::prove`**: the runtime with the blocks `pend` then the witness's and the
program's to give back, in `dp` (the memory right after the call, which agrees with `start`'s on the
witness's and the program's blocks); the rate below `2^32`, the buffer checked; the result's words
(ghosts `70` on) and blocks `rb` in `dp`. -/
structure PF [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb pend : List HeapBlock) (L F : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  rt : Rt c (pend ++ (r.elems 0 ++ r.wb ++ r.bl)) dp d.dmem
  df : d.df = false
  gw : GW r L F g
  agree : ∀ b ∈ r.elems 0 ++ r.wb ++ r.bl, ∀ i < b.2,
    dp.get? (b.1 + BitVec.ofNat 64 i) = r.dh.get? (b.1 + BitVec.ofNat 64 i)
  rate : x.rho < 2 ^ 32
  buf : ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0)
  outp : g 22 = c.outp
  res : ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
    (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (resF g) dp (r.cpu C x) rb

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- The result's words under ghosts that keep `70` to `82`. -/
theorem resF_congr {g g' : Nat → BitVec 64} (hg : ∀ j, 70 ≤ j → j < 83 → g' j = g j) :
    ∀ k < 13, resF g' k = resF g k := fun k hk ↦ by
  simp only [resF]
  rw [hg _ (by omega) (by omega)]

/-- **At a drop loop's entry**: a leaf of a cut past `start` at the loop's entry, the blocks of the
witness and the program left to give back, as in `dp`, which agrees with `start`'s memory on them;
the status (`29`, the second loop's) the entry's, the buffer's bytes the entry's. -/
theorem to_entry (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {L : LoopIdx}
    {st : Bool} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) {dp : DataMem}
    (hrt : Rt c (r.elems 0 ++ r.wb ++ r.bl) dp s.data.dmem)
    (hag : ∀ b ∈ r.elems 0 ++ r.wb ++ r.bl, ∀ i < b.2,
      dp.get? (b.1 + BitVec.ofNat 64 i) = r.dh.get? (b.1 + BitVec.ofNat 64 i))
    (hdf : s.data.df = false) (hgw : GW r (r.W C c x).length (r.W C c x).faultPc g)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lEntry L st).i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A (lEntry L st) 6 S lim = true)
    (hlim : limOk A lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A (lEntry L st)) = true)
    (hσ : ∀ j, j ≠ 29 → gOf σ (A.envAt c.k g s.data) j = g j)
    (hst : if st then (gOf σ (A.envAt c.k g s.data) 29).toNat % 2 ^ 32 = (r.W C c x).status
      else (r.W C c x).status = 0)
    (hbytes : ∀ bs, (r.W C c x).bytes = some bs → bs.length ≤ c.cap ∧ BytesAt s.data.dmem c.buf bs) :
    At2 c.k c.m0 frameSize c.Out NoH (lEntry L st) (PEntry C c x r st)
      (gOf σ (A.envAt c.k g s.data)) s1 := by
  have hgw' := hgw.mono (g' := gOf σ (A.envAt c.k g s.data)) (fun j hj ↦ hσ j (by omega))
    ((hσ 66 (by omega)).trans hgw.len) ((hσ 67 (by omega)).trans hgw.fpc) hgw.lt
  refine next_edge he hrs hA (Rt.dh hrt hag) hdf hm hpc hok hlim hcv
    (fresh2_none (by simp [lEntry, mk, baseRs])) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf' hb ↦
      ⟨hrt', hdf', hgw'.wptr, hgw'.wlen, hgw'.wcap, hgw'.prog, hgw'.len, hgw'.fpc, hgw'.lt, hst,
        fun bs h ↦ let ⟨hl, hb'⟩ := hbytes bs h; ⟨hl, hb bs hl hb'⟩⟩

/-- The output's alias (`outA`) of a cut past `start`, the output's address in ghost `22`. -/
theorem alias_outA {B : Cut2} (hB2 : B.rs[2]? = some (Reg64.rsi.idx, 32)) {g : Nat → BitVec 64}
    (h22 : g 22 = c.outp) (hrsi : g Reg64.rsi.idx = c.outp) {k : Nat} {d : MachineData} :
    (Sym.var 22).eval (B.envAt k g d) = (B.envAt k g d).base 2 + BitVec.ofInt 64 (0 : Int) := by
  rw [show (B.envAt k g d).base 2 = g Reg64.rsi.idx from base_of hB2, hrsi]
  exact h22.trans (by simp)

/-- The ghosts an edge past `cpu::prove` keeps. -/
def Keeps (g g' : Nat → BitVec 64) : Prop :=
  ∀ j, j ≠ 29 → j ≠ 47 → j ≠ 48 → j ≠ 49 → j ≠ 66 → j ≠ 67 → g' j = g j

theorem PF.mono {dp : DataMem} {rb pend pend' : List HeapBlock} {L F L' F' : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PF C c x r dp rb pend L F g d)
    (hrt : Rt c (pend' ++ (r.elems 0 ++ r.wb ++ r.bl)) dp d'.dmem) (hdf : d'.df = false)
    (hk : Keeps g g') (hL : g' 66 = BitVec.ofNat 64 L') (hF : g' 67 = BitVec.ofNat 64 F')
    (hlt : L' < 2 ^ 64 ∧ F' < 2 ^ 64) : PF C c x r dp rb pend' L' F' g' d' where
  rt := hrt
  df := hdf
  gw := h.gw.mono (fun j hj ↦ hk j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hL hF hlt
  agree := h.agree
  rate := h.rate
  buf := h.buf
  outp := (hk 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h.outp
  res := by
    have he : resF g' = resF g := funext fun k ↦ by
      simp only [resF]
      by_cases hk' : 70 + k ∈ [29, 47, 48, 49, 66, 67]
      · simp at hk'; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
        rw [hk _ hk'.1 hk'.2.1 hk'.2.2.1 hk'.2.2.2.1 hk'.2.2.2.2.1 hk'.2.2.2.2.2]
    rw [he]
    exact h.res

/-- **An edge between cuts past `cpu::prove`**: `PF` across a leaf at `B`, under `σ` keeping the
ghosts `PF` reads, `B`'s aliases the output's. -/
theorem PF.next (he : EntryHyp c x R) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hB : B.rs.length = 6) (hB2 : B.rs[2]? = some (Reg64.rsi.idx, 32))
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) {dp : DataMem} {rb pend : List HeapBlock}
    {L F : Nat} (hp : PF C c x r dp rb pend L F g s.data) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) (hpc : s1.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 6 S lim = true)
    (hlim : limOk A lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hσ : Keeps g (gOf σ (A.envAt c.k g s.data))) {L' F' : Nat}
    (hL : gOf σ (A.envAt c.k g s.data) 66 = BitVec.ofNat 64 L')
    (hF : gOf σ (A.envAt c.k g s.data) 67 = BitVec.ofNat 64 F') (hlt : L' < 2 ^ 64 ∧ F' < 2 ^ 64)
    (hal : ∀ q ∈ B.aliases, q = outA)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g s.data)) s1.data)).toNat < q.2)
    (hP : PF C c x r dp rb pend L' F' (gOf σ (A.envAt c.k g s.data)) s1.data →
      P' (gOf σ (A.envAt c.k g s.data)) s1.data) :
    At2 c.k c.m0 frameSize c.Out NoH B P' (gOf σ (A.envAt c.k g s.data)) s1 := by
  have hrsi : gOf σ (A.envAt c.k g s.data) Reg64.rsi.idx = c.outp :=
    (hσ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hA.fixed.regs .rsi)
  refine next_edge he hrs hA hp.rt hp.df hm hpc hok hlim hcv (fresh2_none (by omega))
    (fun q hq ↦ by
      rw [hal q hq]
      exact alias_outA hB2 ((hσ 22 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans hp.outp) hrsi) hbd fun hrt hdf _ ↦ hP (hp.mono hrt hdf hσ hL hF hlt)

/-- **`free` of a result's block past `cpu::prove`**: the first of `pend`, its address in RDI. -/
theorem PF.free (he : EntryHyp c x R) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx) (hA6 : A.rs.length = 6)
    (hB : B.rs.length = 6) (hB2 : B.rs[2]? = some (Reg64.rsi.idx, 32))
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) {dp : DataMem} {rb : List HeapBlock}
    {b : HeapBlock} {pend : List HeapBlock} {L F : Nat}
    (hp : PF C c x r dp rb (b :: pend) L F g s.data) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call "free" i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : reg s1.data .rdi = b.1) {sg : List (Nat × Sym)}
    (hok : callOk2 sg [] [] A B A.rs.length S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered sg (exOf [] []) A B) = true)
    (hσ : Keeps g (gOf sg (A.envAt c.k g s.data))) {L' F' : Nat}
    (hL : gOf sg (A.envAt c.k g s.data) 66 = BitVec.ofNat 64 L')
    (hF : gOf sg (A.envAt c.k g s.data) 67 = BitVec.ofNat 64 F') (hlt : L' < 2 ^ 64 ∧ F' < 2 ^ 64)
    (hal : ∀ q ∈ B.aliases, q = outA) (hbd : B.bounds = [])
    (hP : ∀ s2 : MachineState, PF C c x r dp rb pend L' F' (gOf sg (A.envAt c.k g s.data)) s2.data →
      P' (gOf sg (A.envAt c.k g s.data)) s2.data) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ At2 c.k c.m0 frameSize c.Out NoH B P' (gOf sg (A.envAt c.k g s.data)) s2) s1 := by
  have hrsi : gOf sg (A.envAt c.k g s.data) Reg64.rsi.idx = c.outp :=
    (hσ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hA.fixed.regs .rsi)
  refine free_call he hfree hrs hlab hA hp.rt hp.df hm hpc hi hw hlim hrsp List.mem_cons_self hrdi
    hok hcv (fun r' bb n h6 hr ↦ absurd (regions_lt hr) (by omega)) (by omega)
    (fun d q hq ↦ by
      rw [hal q hq]
      exact alias_outA hB2 ((hσ 22 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans hp.outp) hrsi)
    (fun d q hq ↦ by rw [hbd] at hq; cases hq) fun s2 hrt hdf _ ↦ ?_
  rw [List.cons_append, List.erase_cons_head] at hrt
  exact hP s2 (hp.mono hrt hdf hσ hL hF hlt)

end

end

end ProverX64V3Clmul.Shim
