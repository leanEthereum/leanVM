module

public import ProverAsm.Layout.X64.Build.RunD
public import ProverAsm.Layout.X64.Build.S4Fills
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.X64.Build.S2Post

/-!
# The tables' loop (S4): the buffers across it

`Bufs4`: the model's buffers and windows in memory, as S2's `S2Bufs` states them, along S4 (the blocks handed out
along the fragment, the blocks it may give back `tk`). They stay so across a step that keeps the blocks handed out
and the bytes of each (`Bufs4.keep`), so across S4's walks, which write only the frame and `IN_TASK` (`lim4`):
`fresh_lim4`, `Bufs4.walk`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Buf Win Bufs)
open LeanVM.Parameters (K)

@[expose] public section

section
variable [Kraken.Labels]

/-- **S4's buffers** at `σ` in `d`: the model's buffers `b` and windows `wins` at the addresses `ba`, each nonempty
buffer a block handed out along the fragment (`FreshB`, the blocks given back `tk`), each window within its buffer,
the windows' block (ghost 173) and the buffers pairwise apart, the windows (`WinsAt`) and the written slots
(`BufsAt`). -/
def Bufs4 (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData) (b : Bufs)
    (wins : Array Win) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  ∃ ba : BufAddrs, (∀ x ∈ ba.blocks b, 0 < x.2 → FreshB σs T sc tk σ m0 x d) ∧
    (∀ c (h : c < wins.size), wins[c].off + wins[c].len ≤ b.len wins[c].buf) ∧
    ((g 173, 16 * nCols) :: ba.blocks b).Pairwise BlockApart ∧ WinsAt d.dmem (g 173) ba wins ∧ BufsAt d.dmem ba b

omit [Kraken.Labels] in
/-- **Table `t`'s fill keeps the buffers' lengths** and the numbers of output and input words. -/
theorem fillTable_sizes (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    (∀ buf, (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).len buf = b.len buf) ∧
      (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).words.size = b.words.size ∧
      (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).inputs.size = b.inputs.size :=
  ProverAsm.Model.Witness.Columns.fold_inv (fun _ a ↦ (∀ buf, a.len buf = b.len buf) ∧
      a.words.size = b.words.size ∧ a.inputs.size = b.inputs.size) _ _ b ⟨fun _ ↦ rfl, rfl, rfl⟩
    fun i _ a ha ↦ by
      have hs : (ProverAsm.Model.Witness.Columns.fillColumn wins fill t i a).words.size = a.words.size ∧
          (ProverAsm.Model.Witness.Columns.fillColumn wins fill t i a).inputs.size = a.inputs.size := by
        unfold ProverAsm.Model.Witness.Columns.fillColumn
        exact (ProverAsm.Model.Witness.Columns.Bufs.Stage.writeRun
          (T := fun _ p ↦ (fill t i).getD (p - (ProverAsm.Model.Witness.Columns.tableWin wins t i).off) 0) a
          fun j _ _ ↦ by simp).sizes
      exact ⟨fun buf ↦ (Bufs.len_writeRun _ _ _ _ buf).trans (ha.1 buf), hs.1.trans ha.2.1, hs.2.trans ha.2.2⟩

omit [Kraken.Labels] in
/-- Table `t`'s fill keeps the buffers' blocks. -/
theorem blocks_fillTable (ba : BufAddrs) (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    ba.blocks (ProverAsm.Model.Witness.Columns.fillTable wins fill t b) = ba.blocks b := by
  obtain ⟨hl, hw, hi⟩ := fillTable_sizes b wins fill t
  have hq : (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).q.size = b.q.size := hl .stack
  have hw' : ∀ w, ((ProverAsm.Model.Witness.Columns.fillTable wins fill t b).words.getD w #[]).size =
      (b.words.getD w #[]).size := fun w ↦ hl (.word w)
  have hi' : ∀ v, ((ProverAsm.Model.Witness.Columns.fillTable wins fill t b).inputs.getD v #[]).size =
      (b.inputs.getD v #[]).size := fun v ↦ hl (.input v)
  simp only [BufAddrs.blocks, hq, hw, hi, hw', hi']

omit [Kraken.Labels] in
/-- The fills of tables `0` to `t - 1` keep the buffers' blocks and lengths. -/
theorem blocks_fillsTo (ba : BufAddrs) (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    ba.blocks (fillsTo b wins fill t) = ba.blocks b ∧ ∀ buf, (fillsTo b wins fill t).len buf = b.len buf := by
  induction t with
  | zero => simp [fillsTo]
  | succ t ih =>
    rw [fillsTo_succ, blocks_fillTable]
    exact ⟨ih.1, fun buf ↦ ((fillTable_sizes _ wins fill t).1 buf).trans (ih.2 buf)⟩

omit [Kraken.Labels] in
theorem lt_size_of_getElem? {α : Type} {a : Array α} {j : Nat} {v : α} (h : a[j]? = some v) : j < a.size := by
  by_contra hc
  rw [Array.getElem?_eq_none (by omega)] at h
  cases h

omit [Kraken.Labels] in
/-- An output or input word's buffer with a slot is one of `blocks`. -/
theorem lt_size_of_getD {a : Array (Array (Option K))} {w j : Nat} {v : Option K}
    (h : (a.getD w #[])[j]? = some v) : w < a.size ∧ j < (a.getD w #[]).size := by
  refine ⟨?_, lt_size_of_getElem? h⟩
  by_contra hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show a.size ≤ w by omega)] at h
  simp at h

omit [Kraken.Labels] in
/-- **S4's buffers stay** across a step from `σ` in `d` to `σ'` in `d'` that keeps the blocks handed out along the
fragment and each of their bytes. -/
theorem Bufs4.keep {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {b : Bufs} {wins : Array Win} {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hsame : ∀ x, FreshB σs T sc tk σ m0 x d → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i)) :
    Bufs4 σs T sc tk m0 b wins g σ' d' := by
  obtain ⟨ba, hf, hwl, hpw, ⟨hsz, hwa⟩, hq, hw, hi⟩ := h
  have win : ∀ o i, o + i < 16 * nCols →
      d'.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) = d.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) :=
    fun o i ho => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ hW _ ho
  have slot : ∀ (base : BitVec 64) (n : Nat), (base, n) ∈ ba.blocks b → ∀ j (v : K), 8 * j + 8 ≤ n →
      KsAt d.dmem (off base (8 * j)) [v] → KsAt d'.dmem (off base (8 * j)) [v] := fun base n hx j v hj hk =>
    ksAt_agree hk fun i hi => by
      simp only [List.length_singleton] at hi
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame (base, n) (hf _ hx (by omega)) _ (by omega)
  refine ⟨ba, fun x hx hp => hfr x (hf x hx hp), hwl, hpw, ⟨hsz, fun c hc => ?_⟩, fun j v h => ?_,
    fun w j v h => ?_, fun v j u h => ?_⟩
  · have hc' : c < nCols := hsz ▸ hc
    exact ⟨usizeAt_agree (hwa c hc).1 fun i hi => win _ _ (by omega),
      fun hn => usizeAt_agree ((hwa c hc).2 hn) fun i hi => win _ _ (by omega)⟩
  · have hj := lt_size_of_getElem? h
    exact slot _ _ (List.mem_append_left _ List.mem_cons_self) j v (by omega) (hq j v h)
  · obtain ⟨hw', hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw', rfl⟩)))
      j v (by omega) (hw w j v h)
  · obtain ⟨hv, hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))
      j u (by omega) (hi v j u h)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte S4's walks may write** (`lim4`: the frame's, `IN_TASK`'s) is in no block handed out along the
fragment. -/
theorem fresh_lim4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {σ : RtState} {x : BitVec 64 × Nat}
    {d : MachineData} (hf : FreshB σs T sc tk σ m0 x d) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) lim4 q) :
    ¬ InRange x.1 x.2 q := by
  intro hx
  have hs := src_fresh hf hx
  have hq' : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q := hq
  rcases inLim_append.mp hq' with hq | hq
  · exact (fixed_frag h hS8 (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap
      (by decide) hq)).not_src htk hs
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (A.regions g)[4]? = _
      rw [Cut.regions_get, hAr, show rs3[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    exact (fixed_it h hS8 (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)).not_src htk hs

/-- **S4's buffers across a walk of S4** (its writes in `lim4`) that keeps the blocks handed out. -/
theorem Bufs4.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {b : Bufs} {wins : Array Win}
    {g' : Nat → BitVec 64} (h173 : g' 173 = g 173) {σ : RtState} {st1 : MachineState} {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    (hkb : KeepsB σs T sc m0 σ σ st.data st1.data)
    (hB : Bufs4 σs T sc tk m0 b wins g σ st.data) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) st.data) :
    Bufs4 σs T sc tk m0 b wins g' σ st1.data := by
  have hso := hm.sameOutside_within hA.wf hw
  unfold Bufs4
  rw [h173]
  exact hB.keep hW (fun x hx => hkb tk x hx hx.1.1) fun x hx i hi =>
    hso _ fun hq => fresh_lim4 h hS8 hA hAr hg56 htk hx hq (inR _ hi)

end

end

end ProverAsm.Layout.X64.Build
