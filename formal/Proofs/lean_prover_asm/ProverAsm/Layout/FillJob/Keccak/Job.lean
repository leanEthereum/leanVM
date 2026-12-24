module

public import ProverAsm.Layout.FillJob.Keccak.Task
public import ProverAsm.Heavy

/-!
# `KECCAK`'s fill's trampoline meets the pool's contract

`keccak_jobSpec`: `FillCtx::runs::<137, KeccakTable::fill::{closure#0}>::{closure#2}` meets
`JobSpec` on every job of the fill (`fillJob .keccak`), with the fill's invariant, bytes, effect,
`FillSame` and `TABLES`' buffers as the job's heap, under the block closure's contract
(`KeccakBlockSpec`) and `memcpy`'s, both with `Sb` bytes of stack, `Sb + 51600 ≤ S`.

The claim (`keccak_claim`): from the entry, the claim's tasks (`claim_step`), each a padding copy,
the block's piece and the column loop, then the return (`c2567_exit`) with the claim's rows the
effect's and memory changed only on the claim's stack, in the outer memory (`Ctx.Out`) and where
there was no data memory. `fill_claimPost` turns that into `ClaimPost`.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the return leaves**: the callee-saved registers, the direction flag clear, the runtime,
the claim's tasks done, memory changed only on the claim's stack, in the outer memory and where
there was no data memory. -/
def KPost (x : Ctx) (m' : MachineData) : Prop :=
  Saved x.m0 m' ∧ m'.df = false ∧ (∃ σ, RtCur x σ m'.dmem) ∧ Done x x.cl.stop m'.dmem ∧
    SameOutside x.m0.dmem m'.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out q ∨ Unm x.m0 q)

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte between the claim's stack's bottom and RSP at the entry is on its scratch. -/
theorem Ok.scratchOf (hx : Ok x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat) :
    scratch x.m0 x.S p := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratch, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte of the outer stack is on the claim's scratch. -/
theorem Ok.lowScratch (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    scratch x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [InRange] at h
  rw [e, BitVec.toNat_sub] at h
  have := p.isLt
  exact hx.scratchOf (by omega) (by omega)

/-- **The return**: from the epilogue, the trampoline returns with `KPost`. -/
theorem c2567_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2567 (P2567 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ KPost x st'.data) st := by
  obtain ⟨f20, ⟨σ, hc⟩, hdone, hdf⟩ := hA.p
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2567 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) chk_2567
  have hso := hm.sameOutside_within hA.wf (lim := []) (by
    have := chk_2567; simp only [exitOk, Bool.and_eq_true] at this; exact this.2)
  have hk := hm.kept_ro hA.wf
  have hfr := hx.fr_toNat
  have hft := hx.frTop
  let env := c2567.envAt k g st.data
  have b0 : env.regions[0]? = some (x.rsp0 - 48#64, 56) := by
    show (c2567.regions g)[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 56) = _
    rw [h17]
  have b4 : env.regions[4]? = some (x.fr - 8#64, 51496) := by
    show (c2567.regions g)[4]? = _
    rw [Cut.regions_get]
    show some (g 20, 51496) = _
    rw [show g 20 = x.fr - 8#64 from f20]
  have dirtyS : ∀ q, InLim env (c2567.dirty ++ []) q → scratch x.m0 x.S q := by
    intro q ⟨r, hr, b, sz, hb, hq1, hq2⟩
    simp only [c2567, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hlo := hx.lo_toNat
    rcases hr with rfl | rfl
    · rw [b0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have e := (hx.pushByte (i := 0) (by decide)).1
      rw [BitVec.add_zero] at e
      simp only at hq1 hq2
      rw [e] at hq1 hq2
      refine hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only [Ctx.rsp0] at *; omega)
    · rw [b4] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have e := hx.frOff (o := 0) (by decide)
      rw [BitVec.add_zero] at e
      simp only at hq1 hq2
      rw [e] at hq1 hq2
      refine hx.scratchOf (by simp only [Ctx.rsp0] at *; omega) (by simp only [Ctx.rsp0] at *; omega)
  refine .done _ ⟨h1, h2, h3, hm.df.trans hdf, ⟨σ, hc.frame hx hk hso fun a h ↦ (noLim a h).elim⟩,
    done_frame hx hdone hso (fun a h ↦ (noLim a h).elim), h4.mono ?_⟩
  rintro q (h | h | h | h)
  · exact .inl (dirtyS q h)
  · exact h.elim
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- What a claim reaches: the return with `KPost`, or a stop entry. -/
def ClaimEnd (x : Ctx) (st' : MachineState) : Prop :=
  (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ KPost x st'.data) ∨ AtStop st'

/-- **The claim's tasks**, from the loop's head to the return. -/
theorem claim_step (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockSpec x.rt x.Sb)
    (hmc : MemcpySpec x.Sb) :
    ∀ n (g : Nat → BitVec 64) (st : MachineState), At2 k x.m0 48 x.Out NoH head (Ph x) g st →
      x.cl.stop - (g 26).toNat ≤ n → Eventually (step1 Host.exe) (ClaimEnd x) st
  | n, g, st, hA, hn => by
    have ht := hA.p.2.1
    refine (task_step hp hx hspec hmc hA).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, e1⟩ | hstop
    · refine (c52_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e2⟩ | ⟨g2, hA2⟩
      · cases n with
        | zero => have := ht.2.1; omega
        | succ n => exact claim_step hp hx hspec hmc n g2 st2 hA2 (by rw [e2, e1]; omega)
      · exact (c2567_exit hp hx hA2).mono fun _ h ↦ .inl h
    · exact .done _ (.inr hstop)

/-- **`KECCAK`'s trampoline on a claim**: from its entry, the return with `KPost`, or a stop
entry. -/
theorem keccak_claim (hp : Placed code k) (hx : Ok x) (hspec : KeccakBlockSpec x.rt x.Sb)
    (hmc : MemcpySpec x.Sb) : Eventually (step1 Host.exe) (ClaimEnd x) ⟨x.m0, Host.addrOf k⟩ :=
  (to_c10 hp hx).bind fun _ ⟨_, hA1⟩ ↦ (c10_step hp hx hA1).bind fun _ ⟨g2, hA2⟩ ↦
    claim_step hp hx hspec hmc _ g2 _ hA2 le_rfl

/-- A byte of a window of the height off the claim's rows is no byte the claim changes. -/
theorem Ok.winKept (hx : Ok x) {p : BitVec 64} (hw : InRegions (fillColRegions .keccak x.a) p)
    (hn : ¬ fillW .keccak x.a x.cl p) : ¬ (scratch x.m0 x.S p ∨ x.Out p ∨ Unm x.m0 p) := by
  have hJ := hx.col_J hw
  have hoff := hx.offRt p (.inl hJ)
  have scr : ∀ q, scratch x.m0 x.S q → scratchRet x.m0 x.S q := fun q h ↦ by
    simp only [scratch, scratchRet, InRange] at h ⊢; omega
  rintro (h | (h | h | ⟨i, hi, h⟩ | h | h) | h)
  · exact hx.noJ p (scr p h) hJ
  · exact hx.noJ p (hx.outLow h) hJ
  · exact hoff.1 h
  · exact hoff.2.2 i hi (.inr h)
  · exact hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hw (.inr (.inr h))
  · exact hn h
  · have := hx.jMapped hJ
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

end

section
variable [Host] {k : Nat}

/-- **`KECCAK`'s fill's trampoline meets the pool's contract**, under the block closure's and
`memcpy`'s contracts with `Sb` bytes of stack, `Sb + 51600 ≤ S`, and the memory the runtime could hand out
at the claim's start among `Fresh` (`hfr`). -/
theorem keccak_jobSpec (hp : Placed code k) {rt : Runtime} {S Sb off : Nat} {cell : BitVec 64}
    (hspec : KeccakBlockSpec rt Sb) (hmc : MemcpySpec Sb) (hS : Sb + 51600 ≤ S) (T : Nat)
    (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem)
    (Ready : Claim → DataMem → Prop)
    -- ← FillJobSpec RtFreshAt (union-8 JOIN): `RtFreshAt Fresh σ T lines m.dmem` unfolded, the pre's at the claim
    (hfr : ∀ σ lines (m : MachineData), ∀ q, RtMem σ T lines m.dmem q → Fresh q)
    -- TEMPORARY (decision 11): discharged by FillJobHK. `keccak_claim` with the hole left alone (`HoleKept`).
    (hHole : ∀ x : Ctx, Ok x → KeccakBlockSpec x.rt x.Sb → MemcpySpec x.Sb →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
        KPost x st.data ∧ HoleKept x.m0 st.data) ∨ AtStop st) ⟨x.m0, Host.addrOf k⟩) :
    JobSpec rt S T tbs off (fillJob .keccak y.data vt a.height) cell (FillInv .keccak y a Fresh d0)
      (FillJ .keccak y a) Ready (fillEff .keccak a) (FillSame .keccak y a Fresh d0) gPowBlocks := by
  rintro cl hcl σ lines m ⟨hpre, hheap, hrt, hts, hoff⟩
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hnoJ, -, hinv, -, hdf⟩ := hpre
  let x : Ctx := ⟨m, rt, S, Sb, T, tbs, off, σ, lines, cl, y, a, Fresh, d0⟩
  have hx : Ok x :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stopLe := hcl.2.1, stack := hst, align := hal,
      big := hS, noJ := hnoJ, inv := hinv, rtAt := hrt, tls := hts, heap := hheap, offRt := hoff, df := hdf }
  have hentry : (fillJob .keccak y.data vt a.height).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine (hHole x hx hspec hmc).mono fun st' h ↦ h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, ⟨hsv, hdf', ⟨σ', hc⟩, hdone, hso⟩, hhk⟩ := h
  refine ⟨hpc, hsp, σ', lines, ?_, hc.rtStep, hc.heap⟩
  refine fill_claimPost hinv hx.layout hc.tables (fun b hb i hi ↦ ⟨(hc.apart b hb i hi).1, (hc.apart b hb i hi).2.1⟩)
    hc.built hc.kept (fun b hb ↦ ?_) (fun p ⟨kk, hk⟩ ↦ ?_) (fun p hw hn ↦ hso p (hx.winKept hw hn))
    (fun p hK hR ↦ hso p ?_) hsv hdf' hhk
  · by_cases h0 : gPowBlocks m.dmem = []
    · exact .inr fun i hi ↦ hfr σ lines m _ (hc.freshB h0 b hb i hi)
    · exact .inl (hc.built h0 ▸ hb)
  · rw [hdone kk p hk, fillEff_eq, get?_wordsEff_of hx.layout.noWrap hx.layout.apart cl m.dmem hk]
  · rintro (h | (h | h | ⟨i, hi, h⟩ | h | h) | h)
    · exact hR (.inl h)
    · exact hR (.inl (hx.lowScratch h))
    all_goals refine hR (.inr ⟨?_, fun hn ↦ hK (.inr (.inl (hc.newLive p hn)))⟩)
    · exact .inl h
    · exact .inr (.inr ⟨i, hi, h⟩)
    · exact (hK (.inl h)).elim
    · exact (hK (.inr (.inr (fillW_windows h)))).elim
    · exact .inr (.inl h)

end

#guard_axioms keccak_jobSpec
#guard_axioms keccak_claim

end

end ProverAsm.Contract.Layout.FillJobKeccak
