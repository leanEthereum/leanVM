module

public import ProverAsm.Layout.TableFill.Cols
public import ProverAsm.Layout.TableFill.Fresh
public import ProverAsm.Layout.FillJob.Admissible
public import ProverX64V3Clmul.Runtime.DispKit.Join

/-!
# `Table::fill`: `drain`'s contract on a fill's job, in the dispatch kit's shape

`FillVal`: what a fill's job leaves, the dispatch kit's `Val`: each window of the height its column of the model's
`TableKind.fill`, `TABLES` in place with its buffers live, a newly built `TABLES`' buffers of the memory the runtime
could hand out at the call (`RtMem`).

`fill_drain`: under the pool's contract for linearizable jobs (`DrainSpecLinearizable`) and the fills' trampolines'
(`FillJobSpec`), `drain` on a fill's job, entered with the job's invariant (`FillInv`, its `Fresh` the memory the
runtime could hand out there) and `drain`'s other premises (`FillDrainPre`), meets the kit's `DispPost` with
`FillVal`, the output's bytes `Bf` holding the windows of the height and, `TABLES` not built at the call, its 56
bytes.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a fill's job leaves**, from the call `m` (the runtime at `σ`, the scratches holding `lines`) to its
return `m'` (`σ'`): each window of the height its column; `TABLES` in place, its buffers live; `TABLES` not built at
the call, its buffers of the memory the runtime could hand out there. -/
def FillVal (kind : TableKind) (a : FillArgs) (T : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (σ' : RtState) (_ : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∀ i (h : i < a.windows.length), a.windows[i].2 ≠ 0 →
      KsAt m'.dmem a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList) ∧
    GPowTablesMem (· ∈ σ'.live) m'.dmem ∧
    (¬ TablesBuilt m.dmem → ∀ b ∈ gPowBlocks m'.dmem, ∀ i < b.2, RtMem σ T lines m.dmem (b.1 + BitVec.ofNat 64 i))

/-- **`drain`'s premises on a fill's job** at its entry `m`, `S` bytes of stack for the claims: the job's invariant
from `m` (its `Fresh` the memory the runtime could hand out at `m`); the job's heap in place and off `drain`'s stack;
the runtime and the scratches; the job's bytes and the stack off the runtime's state, the stack apart from the job's
bytes; the windows of the height apart from `TABLES`' 56 bytes and `WORKER_ID`'s word; `TABLES` aligned; the job's
bytes, `TABLES`' buffers and the memory the runtime could hand out apart from the pool's counter; the output's bytes
`Bf` holding the windows of the height and, `TABLES` not built, `TABLES`' 56 bytes. -/
def FillDrainPre (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64)
    (kind : TableKind) (y : FillEnv) (a : FillArgs) (Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  FillInv kind y a (RtMem σ T lines m.dmem) m.dmem m.dmem ∧ HeapPre (S + drainFrame) σ T tbs off lines gPowBlocks m ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, FillJ kind y a p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m (S + drainFrame) p → ¬ FillJ kind y a p) ∧
    RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)] ∧
    (∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i)) ∧
    (addrOf gPowTablesLabel).toNat % 8 = 0 ∧
    (∀ p, FillJ kind y a p ∨ InRegions (gPowBlocks m.dmem) p ∨ RtMem σ T lines m.dmem p →
      ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p) ∧
    ∀ p, InRegions (fillColRegions kind a) p ∨ (¬ TablesBuilt m.dmem ∧ InRange (addrOf gPowTablesLabel) 56 p) → Bf p

end

section
variable [Kraken.Labels] {kind : TableKind} {a : FillArgs}

omit [Kraken.Labels] in
/-- **The claims leave every byte off the windows of the height.** -/
theorem runClaims_get?_not (hl : FillLayout kind a) :
    ∀ (π : List Claim) (d : DataMem) {p : BitVec 64}, ¬ InRegions (fillColRegions kind a) p →
      (runClaims (fillEff kind a) π d).get? p = d.get? p
  | [], _, _, _ => rfl
  | c :: π, d, p, hp => by
    rw [runClaims, runClaims_get?_not hl π _ hp]
    exact fillEff_get?_not hl c d fun hw ↦ hp (fillW_windows hw)

/-- A byte off the runtime's state and mapped is none the runtime could change. -/
theorem not_rtMem {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} {p : BitVec 64} (h : OffRt σ T tbs off lines p) (hm : (d.get? p).isSome) :
    ¬ RtMem σ T lines d p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact h.1 h1
  · exact not_isNone_of_isSome hm h1
  · exact h.2.2 i hi (.inr h1)

end

end

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop}

/-- **The claims keep a memory of the dispatch one.** -/
theorem fillRel_runClaims (hl : FillLayout kind a)
    (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)]) {d0 : DataMem} :
    ∀ (π : List Claim) {d : DataMem}, FillRel kind y a Fresh d0 d → FillRel kind y a Fresh d0 (runClaims (fillEff kind a) π d)
  | [], _, h => h
  | c :: π, _, h => fillRel_runClaims hl hT56 π (fillRel_eff hl hT56 h c)

/-- A byte of the windows of the height is one of the job's bytes. -/
theorem fillJ_of_win {d0 d : DataMem} (hinv : FillInv kind y a Fresh d0 d) {p : BitVec 64}
    (hp : InRegions (fillColRegions kind a) p) : FillJ kind y a p := by
  obtain ⟨i, hi, hne, o, ho, rfl⟩ := FillTramp.inRegions_fillColRegions hp
  have hh : a.windows[i].2 = a.height :=
    (hinv.2.2.2.2.1 _ (List.getElem_mem hi)).resolve_left hne
  refine .inl ⟨(a.windows[i].1, 8 * a.windows[i].2), ?_, ?_⟩
  · simp only [FillArgs.regions, List.mem_map, List.mem_filter]
    exact ⟨a.windows[i], ⟨List.getElem_mem hi, by simpa using hne⟩, rfl⟩
  · rw [hh]
    show (_ - _ : BitVec 64).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ho

end

section
variable [Host] {kind : TableKind} {y : FillEnv} {a : FillArgs}

/-- **`drain` on a fill's job**, in the kit's `DispPost` shape with `FillVal`. -/
theorem fill_drain {rt : Runtime} {S off : Nat} {cell : BitVec 64} (hdrain : DrainSpecLinearizable rt S cell off)
    (hjob : FillJobSpec rt S off cell) {v : TableVtable} (hk : (v, kind) ∈ tableKinds)
    {T : Nat} {tbs : Nat → BitVec 64} {vt : BitVec 64} {w0 : Nat}
    {Bf : BitVec 64 → Prop} {σ : RtState} {lines : Nat → BitVec 64 × Nat} :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (fillJob kind y.data vt a.height) cell 0 w0 m ∧
        FillDrainPre rt S T tbs off cell kind y a Bf σ lines m)
      (fun m m' ↦ DispPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ T tbs
        off lines (FillVal kind a T) m m') := by
  intro m ⟨hdp, hinv, hheap, hrt, htls, hoff, hnj, hT56, hcell, hal, hcnt, hBf⟩
  have hl : FillLayout kind a := FillLayout.of_columnsOut hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨B, P, W, R, L, Loc, steps, l0, Pre, hu, hjs, hhr, hcf, hif, hrs, his, hrsm, hff, hL, hlin, hpre⟩ :=
    fillJob_admissible hjob hk T tbs y vt a (RtMem σ T lines m.dmem) m.dmem hl hT56 hcell hal
  refine (hdrain T _ 0 w0 _ _ B P W R L Loc steps l0 Pre _ _ _ _ σ tbs lines gPowBlocks hu hjs hhr hcf hif hrs his
    hrsm hff hL hlin m ⟨hdp, hpre _, hinv, allReady_true _ _ _ _, hheap, hrt, htls, hoff, hnj⟩).mono ?_
  rintro st (⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh⟩, hsv, hdf⟩ | hstop)
  swap
  · exact .inr hstop
  -- what the frame of `drain`'s post leaves
  have hstk : ∀ q, scratch m (S + drainFrame) q → ¬ RtMem σ T lines m.dmem q := fun q hq ↦ by
    have hr : scratchRet m (S + drainFrame) q := Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hr
    exact not_rtMem (hoff _ (.inr hr)) (hdp.1.2.2 j hj)
  have e1 : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q →
      (¬ RtMem σ T lines m.dmem q ∨ NewLive σ σ' T lines lines' q) → st.data.dmem.get? q = d.get? q :=
    fun q h1 h2 h3 ↦ hso q (by
      rintro (h | h | h | ⟨h, h'⟩)
      · exact h1 h
      · exact h2 h
      · exact h
      · exact h3.elim (· h) h')
  -- a byte of the job's, mapped: kept from `d`
  have eJ : ∀ q, FillJ kind y a q → (m.dmem.get? q).isSome → st.data.dmem.get? q = d.get? q := fun q hq hm ↦
    e1 q (fun h ↦ hnj q (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) hq) (hcnt q (.inl hq))
      (.inl (not_rtMem (hoff q (.inl hq)) hm))
  have hrelD : FillRel kind y a (RtMem σ T lines m.dmem) m.dmem d := by
    rcases hs with rfl | ⟨r1, -, -⟩
    · exact fillRel_runClaims hl hT56 π hinv.2.2.2.2.2.2.2.2.1
    · exact r1
  have hwin : ∀ q, InRegions (fillColRegions kind a) q → d.get? q = (runClaims (fillEff kind a) π m.dmem).get? q := by
    intro q hq
    rcases hs with rfl | ⟨-, -, hw⟩
    · rfl
    · exact hw q hq
  have T56J : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → FillJ kind y a q := fun q h ↦ .inr (.inr (.inr h))
  have T56m : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → (m.dmem.get? q).isSome := fun q h ↦
    hinv.2.2.2.2.2.2.2.2.2.2.1 q (.inr (.inr h))
  have hbs : gPowBlocks st.data.dmem = gPowBlocks d :=
    gPowBlocks_agree fun p hp ↦ eJ p (T56J p hp) (T56m p hp)
  -- a byte of `TABLES`' buffers in `d`: kept from `d`
  have eB : ∀ q, InRegions (gPowBlocks d) q → st.data.dmem.get? q = d.get? q := by
    intro q hq
    by_cases hb : TablesBuilt m.dmem
    · have hbm : gPowBlocks d = gPowBlocks m.dmem := gPowBlocks_agree fun p hp ↦
        hrelD.2.2.1 hb p fun hw ↦ hT56 p hw ⟨_, List.mem_singleton_self _, hp⟩
      rw [hbm] at hq
      obtain ⟨b, hb', hin⟩ := hq
      have hoffB := hheap.1 b hb'
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      have hm := (hrt.2.1.2.2 b hoffB.1).1 j hj
      exact e1 _ (fun h ↦ hheap.2 b hb' _ hin (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
        (hcnt _ (.inr (.inl ⟨b, hb', hin⟩))) (.inl (not_rtMem (hoffB.2 _ hin) hm))
    · obtain ⟨b, hb', hin⟩ := hq
      have hb2 : b ∈ gPowBlocks st.data.dmem := hbs ▸ hb'
      have hfr : ∀ i < b.2, RtMem σ T lines m.dmem (b.1 + BitVec.ofNat 64 i) := hrelD.2.2.2 hb b hb'
      have hrq : RtMem σ T lines m.dmem q := by
        obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hfr j hj
      refine e1 q (fun h ↦ hstk q h hrq) (hcnt q (.inr (.inr hrq))) (.inr ⟨b, (hjh b hb2).1,
        not_live_or_line_of_rtMem hrt.2.1 htls hfr, fun i hi he ↦ ?_, hin⟩)
      exact (hjh b hb2).2 q hin |>.2.2 i hi (.inr (he ▸ hin))
  refine .inl ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ ?_, ?_, ?_, ?_⟩
  · -- outside the stack, the counter, the output and the runtime's memory: `m`'s
    have hw : ¬ InRegions (fillColRegions kind a) q := fun h ↦ hq (.inr (.inr (.inl (hBf q (.inl h)))))
    rw [e1 q (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr (.inl h))) (.inl fun h ↦ hq (.inr (.inr (.inr h))))]
    rcases hs with rfl | ⟨r1, -, -⟩
    · exact runClaims_get?_not hl π m.dmem hw
    · by_cases hb : TablesBuilt m.dmem
      · exact r1.2.2.1 hb q hw
      · refine r1.2.1 q (fun h ↦ hq (.inr (.inr (.inl (hBf q (.inr ⟨hb, h⟩)))))) (fun hg ↦ ?_) hw
        obtain ⟨b, hb', hin⟩ := hg
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hq (.inr (.inr (.inr (r1.2.2.2 hb b hb' i hi))))
  · -- the windows
    intro i hi hne
    refine ksAt_of_run hl ht hp m.dmem hi hne fun o ho ↦ ?_
    have hq := FillTramp.fillColRegions_of hi hne ho hl
    rw [eJ _ (fillJ_of_win hinv hq) (hinv.windows_mapped hq), hwin _ hq]
  · -- `TABLES`
    refine (gPowTablesMem_agree hrelD.1 fun p hp ↦ hp.elim (fun h ↦ eJ p (T56J p h) (T56m p h)) (eB p)).of_blocks
      fun b hb ↦ (hjh b hb).1
  · intro hb b hb' i hi
    rw [hbs] at hb'
    exact hrelD.2.2.2 hb b hb' i hi

end

end ProverAsm.Layout.TableFill
