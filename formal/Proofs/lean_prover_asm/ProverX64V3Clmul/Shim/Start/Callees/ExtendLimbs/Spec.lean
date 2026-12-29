module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Four
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts
public import ProverAsm.Heavy

/-!
# `Vec<F192>::extend_trusted` meets `StartK.ExtendLimbsSpec`

From the entry (`Entry`) to `one`, `four` or `fin`; `four`'s loop (`four_loop`) to `one` or `fin`;
`one` (`one_step`) to `two`'s loop (`two_loop`) or `fin`; from `fin` the return (`fin_exit`): the
length `len + n`, the `Vec`'s capacity and pointer kept, the triples' bytes after the `len`
elements, memory changed in the `Vec` and the destination, the hole left alone.
`do_reserve_and_handle`'s call is dead (`entry_step`).
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Bus.X64.LayoutTables.Extend (nS gt_test eqv_test slotS)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

/-- Two memories that agree on a word's bytes agree on the word. -/
theorem wordOf_eq {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a 8 = wordOf d a 8 := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.mp hi)]

/-- `RtPost` for a larger gift. -/
theorem rtPost_mono [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState}
    {G G' : BitVec 64 → Prop} {m m' : MachineData} (hG : ∀ p, G p → G' p)
    (h : RtPost rt S σ σ' G m m') : RtPost rt S σ σ' G' m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4.mono fun p hp ↦ hp.imp_right fun hp ↦ hp.imp_right fun hp ↦
    hp.imp_left (hG p), fun p hp ↦ (h5 p hp).imp_right fun hp ↦ hp.imp_right (hG p), h6⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- `extend_trusted`'s postcondition, as `StartK.ExtendLimbsSpec` states it. -/
def Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (vs : List UInt8)
    (m m' : MachineData) : Prop :=
  let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
  let len := fieldOf m.dmem v 2
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
      InRange (ptr + BitVec.ofNat 64 (24 * len)) vs.length p) m m' ∧ NoGift σ σ' m ∧
    σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
    fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + vs.length / 24 ∧
    BytesAt m'.dmem (ptr + BitVec.ofNat 64 (24 * len)) vs ∧ HoleKept m m'

/-- The goal from every cut: the return with the postcondition. -/
abbrev Goal (rt : Runtime) (S : Nat) (σ : RtState) (vs : List UInt8) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post rt S σ vs m0 st.data

/-- **From `fin`**: the length stored, the return. -/
theorem fin_exit (F : Facts rt S σ vs m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) g st) :
    Eventually (step1 Host.exe) (Goal rt S σ vs m0) st := by
  obtain ⟨⟨hdf, hrt, hh, hby⟩, h24⟩ := hA.p
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hlen : lenN m0 + nOf vs < 2 ^ 64 := by have := F.room; have := F.cap; omega
  have hreg : fin.regions g = frameRs 48 [(.rdi, 24)] m0 := by
    show [(g 17, 56), (g 5, 24)] = _
    rw [hA.fixed.base_eq, show g 5 = vecA m0 from hA.fixed.regs .rdi]
    rfl
  have hrt' : RtAt rt σ m0 (olds m0 vs.length) σ st.data :=
    ⟨hrt.1, hrt.2.1, hrt.2.2.1, fun a h ↦ (hrt.2.2.2 a h).imp_right fun h ↦
      h.imp_right fun ⟨_, h, _⟩ ↦ by cases h⟩
  have hd : ∀ a, InLim (fin.envAt k g st.data) fin.dirty a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a := fun a h ↦
    cov_of (w := 0) F (by show (fin.regions g)[0]? = _; rw [hreg]; rfl)
      (fun b n hb ↦ by
        have : (fin.regions g)[3]? = some (b, n) := hb
        rw [hreg] at this
        cases this) (by decide) h
  refine At2.walk hp hA wFin ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hok := finExitOk
  obtain ⟨h1, h2, h3, -, hpost, -, -⟩ := exit_rt (wr := [1]) F.fpre F.oldOk (by have := F.hS; omega)
    hA hreg hm hpc hok (by decide) (by decide) hdf hrt'
  have hwl : writesWithin wFin.S0 [(1, 16, 24)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hb1 : (fin.envAt k g st.data).regions[1]? = some (vecA m0, 24) := by
    show (fin.regions g)[1]? = _
    rw [hreg]; rfl
  have hob := F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  dsimp only at hob
  have hnV : NoWrap (vecA m0) 24 := hob.2.1
  -- the `Vec`'s first 16 bytes, as at the entry
  have hx1 := finW1
  have hvb : ∀ i < 16, st'.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hm.mem 1 _ 24 hb1 i (by omega)]
    unfold memByte
    rw [hx1 i hi]
    exact vec_at F hA hd (by omega)
  -- the length
  have hxl := finWl
  have hw := wordAt_leaf hm hb1 (off := 16) (by decide) hxl
  -- the destination's bytes, kept by the return
  have hR : ∀ a, InLim (fin.envAt k g st.data) [(1, 16, 24)] a → InRange (frm m0) 48 a ∨
      InRange (vecA m0) 24 a ∨ InRange (dstB m0 + BitVec.ofNat 64 (24 * nOf vs))
        (vs.length - 24 * nOf vs) a := by
    rintro a ⟨q, hq, b, sz, hb, hlo, hhi⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnV
    refine .inr (.inl ?_)
    rw [inRange_iff hnV]
    simp only at hlo hhi
    omega
  refine ⟨h1, h2, hm.df.trans hdf, σ, rtPost_mono (fun p hp ↦ ?_) hpost, fun p hp ↦ .inl hp, rfl,
    ?_, ?_, ?_, ?_, hh.trans (hole_step rfl hm hA.wf)⟩
  · rcases hp with hp | hp
    · exact .inl (wrIn_one.mp hp)
    · exact .inr (Facts.inOlds.mp hp)
  · exact wordOf_eq fun i hi ↦ by rw [addr_add]; exact hvb (8 * 0 + i) (by omega)
  · exact wordOf_eq fun i hi ↦ by rw [addr_add]; exact hvb (8 * 1 + i) (by omega)
  · show wordOf _ (_ + BitVec.ofNat 64 16) 8 = _
    rw [hw.2]
    show (g 24).toNat = _
    rw [h24, toNat_ofNat_lt hlen]
  · have hall : 24 * nOf vs = vs.length := by omega
    intro i hi
    show st'.data.dmem.get? (dstB m0 + _) = _
    rw [prefix_kept F hso (by omega) hR (by omega)]
    exact (hby i (by rw [hall, List.take_length]; exact hi)).trans (by rw [List.getElem_take])

/-- **From `one`**: `two`'s loop or `fin`, then the return. -/
theorem from_one (F : Facts rt S σ vs m0) (hp : Placed code k) {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) g st) :
    Eventually (step1 Host.exe) (Goal rt S σ vs m0) st := by
  refine Eventually.bind (one_step F hp hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨i0, g1, hA1⟩ | ⟨g1, hA1⟩
  · exact Eventually.bind (two_loop F hp _ 0 g1 st1 rfl hA1) fun st2 ⟨g2, hA2⟩ ↦ fin_exit F hp hA2
  · exact fin_exit F hp hA1

/-- **`Vec<F192>::extend_trusted` meets `StartK.ExtendLimbsSpec`**: `do_reserve_and_handle`'s call is
dead, `n ≤ cap - len`. -/
theorem extendLimbs_spec (hp : Placed code k) (hS : 48 ≤ S) : StartK.ExtendLimbsSpec rt S := by
  intro σ vs m0 hpre
  have F := facts (rt := rt) (σ := σ) (vs := vs) hpre hS
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) (by decide +kernel)]
  have hA := entry_at (k := k) 108 [] F.fpre F.oldOk (by omega)
  have hlt := F.n_lt
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  have hne : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (envE k m0) = b → b = false →
      vs.length ≠ 0 := fun h hb h0 ↦ by
    have := (eqv_test _ _ h).mpr (by
      show (envE k m0).vars 4 = (envE k m0).vars 3
      rw [envE_rsi, envE_rdx, rdx_eq F, h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    rw [hb] at this
    cases this
  refine At2.walk hp hA wEntry ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `do_reserve_and_handle`: dead, `n ≤ cap - len`
    exfalso
    have hle : lenN m0 ≤ capN m0 := by have := F.room; omega
    have h := (gt_test _ _ hc.1).mp rfl
    have e1 : (Sym.bin .sub .W64 (.load 1 0 8) (.load 1 16 8)).eval (envE k m0) =
        BitVec.ofNat 64 (capN m0 - lenN m0) := by
      show BinOp.apply .sub .W64 ((envE k m0).load 1 (8 * 0) 8) ((envE k m0).load 1 (8 * 2) 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [envE_load, envE_load, ofNat_sub' hle]
    rw [e1, nS_val F, toNat_ofNat_lt (x := capN m0 - lenN m0)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (wordOf_lt _ _)), toNat_ofNat_lt (x := nOf vs) (by omega)] at h
    exact dead_call_arith h F.room
  · -- no triples
    obtain ⟨g1, hA1⟩ := entry_fin F hA hm hpc entryFinOk
      (nil_of_eq F ((eqv_test _ _ hc.1).mp rfl))
    exact fin_exit F hp hA1
  · -- fewer than eight
    obtain ⟨g1, hA1⟩ := entry_one F hA hm hpc entryOneOk (hne hc.2.1 rfl)
    exact from_one F hp hA1
  · -- eight or more, the ranges apart
    have h8 : 192 ≤ vs.length := by
      have := (ult_test _ 192 (by decide) hc.2.1).not.mp Bool.false_ne_true
      rw [sub_eval F, toNat_ofNat_lt (by omega)] at this
      omega
    obtain ⟨R, g1, hA1⟩ := entry_four F hA hm hpc entryFourOk h8
    refine Eventually.bind (four_loop F hp _ 0 g1 st1 rfl hA1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hA2⟩ | ⟨g2, hA2⟩
    · exact from_one F hp hA2
    · exact fin_exit F hp hA2
  · -- eight or more, the ranges overlapping (they do not): by one
    obtain ⟨g1, hA1⟩ := entry_one F hA hm hpc entryOneOk' (hne hc.2.2.1 rfl)
    exact from_one F hp hA1

/-- **The contract of `Shim/Start/Callees.lean`**, the field `extend` of its `StartCallees`. -/
theorem extendLimbs_spec_start (hp : Placed code k) (hS : 48 ≤ S) : Start.ExtendLimbsSpec rt S :=
  (extendLimbs_spec hp hS).start

end

#guard_axioms extendLimbs_spec
#guard_axioms extendLimbs_spec_start

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
