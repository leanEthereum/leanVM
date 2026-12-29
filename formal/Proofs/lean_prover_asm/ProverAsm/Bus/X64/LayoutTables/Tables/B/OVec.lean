module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Store
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `tables`' phase B: the operands' `Vec<Form>` built in its buffer

`bytecode`'s eleven operands are one-term forms that the code builds straight into the buffer's slots, over many
walks: each form's key's buffer and leaf are blocks being filled, their words (and the slot's) in the cuts. A form's
node length (two bytes at 538) is then a word the cut knows, not one the leaf wrote (`hasLen`, `inline_formK`).
`GFacts.vecInl` makes the buffer and the forms a `Vec<Form>` record across the leaf that writes its header.

`g_rowsL` and `g_bytecodeL` are `g_rows` and `g_bytecode` for a cut `B` that keeps label regions (any first `p`
regions of `A`); `f_malRo` is `f_malL` for a walk that reads read-only data (`walkB`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- A leaf's node length `1` (two bytes at offset 538 of region `r`): the leaf wrote it, or the cut knows it and the
leaf left it alone. -/
def hasLen (c : Cut2) (Sy : SState) (r : Nat) : Bool :=
  wroteLen Sy r || (c.words.contains ⟨r, 538, 2, .lit 1⟩ && untouched Sy r 538 2)

/-- Pairs swapped in a `flatMap`. -/
theorem perm_pairs {α β : Type _} (l : List α) (a b : α → β) :
    (l.flatMap fun i => [a i, b i]).Perm (l.flatMap fun i => [b i, a i]) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.swap (b x) (a x) []).append ih

section
variable [Host] {k : Nat} {σ0 : RtState} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A one-term form built inline** (`inline_form`), its node length written by the leaf or known by the cut
(`hasLen`). -/
theorem inline_formK (hA : At2 k m0 fsz Out H c P g st (rtRel σ0.own)) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr bk bl : BitVec 64} {rf nf o rk rl n : Nat}
    (hb0 : (c.envAt k g st.data).regions[rf]? = some (fr, nf)) (ho : o + 24 ≤ nf)
    (hbk : (c.envAt k g st.data).regions[rk]? = some (bk, 8 * n))
    (hbl : (c.envAt k g st.data).regions[rl]? = some (bl, 544))
    (hn : n < 2 ^ 63) (hbk0 : bk ≠ 0) (hbk8 : bk.toNat % 8 = 0) {ks : List Sym} (hks : ks.length = n)
    (hw : (formWr rf o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord c Sy) = true)
    (hlen : hasLen c Sy rl = true) :
    FormAt d1.dmem (fr + BitVec.ofNat 64 o)
      (.term (ks.map fun s => (s.eval (c.envAt k g st.data)).toNat) (eNew 1 0 0))
      (some (.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (c.envAt k g st.data)).toNat, eNew 1 0 0)] [])) := by
  set E0 := c.envAt k g st.data
  have hnwl := hA.wf.noWrap rl bl 544 hbl
  have hall := List.all_eq_true.mp hw
  have hW : ∀ w ∈ formWr rf o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks, hasWord c Sy w = true := hall
  have hpl : (Sym.ptr rl 0).eval E0 = bl := by
    show E0.base rl + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hbl]
    exact BitVec.add_zero _
  have hpk : (Sym.ptr rk 0).eval E0 = bk := by
    show E0.base rk + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hbk]
    exact BitVec.add_zero _
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval E0).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the leaf's words
  have lw : ∀ (off : Nat) (v : Sym), off + 8 ≤ 544 → (⟨rl, off, 8, v⟩ : Write) ∈ (leafW rl rk n).take 7 →
      UsizeAt d1.dmem (bl + BitVec.ofNat 64 off) (v.eval E0).toNat := fun off v hoff hmem =>
    usize_has (w := ⟨rl, off, 8, v⟩) hA hm (hW _ (by simp [hmem])) hbl hoff
  have l0 := lw 0 (.lit 0) (by omega) (by simp [leafW])
  have l8 := lw 8 (.lit n) (by omega) (by simp [leafW])
  have l16 := lw 16 (.ptr rk 0) (by omega) (by simp [leafW])
  have l24 := lw 24 (.lit n) (by omega) (by simp [leafW])
  have l272 := lw 272 (.lit 1) (by omega) (by simp [leafW])
  have l280 := lw 280 (.lit 0) (by omega) (by simp [leafW])
  have l288 := lw 288 (.lit 0) (by omega) (by simp [leafW])
  rw [hlit 0 (by decide)] at l0 l280 l288
  rw [hlit 1 (by decide)] at l272
  rw [hlit n (by omega)] at l8 l24
  rw [hpk] at l16
  -- the form's words
  have fw : ∀ (j : Nat) (v : Sym), j ≤ 16 → (⟨rf, o + j, 8, v⟩ : Write) ∈ formWr rf o rl →
      UsizeAt d1.dmem (fr + BitVec.ofNat 64 (o + j)) (v.eval E0).toNat := fun j v hj hmem =>
    usize_has (w := ⟨rf, o + j, 8, v⟩) hA hm (hW _ (by simp [hmem])) hb0 (by simp only; omega)
  have f0 := fw 0 (.ptr rl 0) (by omega) (by simp [formWr])
  have f8 := fw 8 (.lit 0) (by omega) (by simp [formWr])
  have f16 := fw 16 (.lit 1) (by omega) (by simp [formWr])
  rw [Nat.add_zero, hpl] at f0
  rw [hlit 0 (by decide)] at f8
  rw [hlit 1 (by decide)] at f16
  -- the key's words
  have kw : ∀ i (h : i < ks.length), UsizeAt d1.dmem (off bk (8 * i)) (ks[i].eval E0).toNat := fun i h => by
    have hmem : (⟨rk, 8 * i, 8, ks[i]⟩ : Write) ∈ keyW rk ks := by
      simp only [keyW, List.mem_map]
      exact ⟨(ks[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [h]), rfl⟩
    have := usize_has (w := ⟨rk, 8 * i, 8, ks[i]⟩) hA hm (hW _ (by simp [hmem])) hbk (by simp only; omega)
    rwa [off]
  -- the leaf's length
  have hl538 : ∀ t < 2, d1.dmem.get? (bl + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t) := by
    simp only [hasLen, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hlen
    rcases hlen with hlen | ⟨hk, hu⟩
    · intro t ht
      rw [← addr_add]
      exact bytes_at hm hbl (by omega) (w := 2) (v := .lit 1) (fun t ht => by
        have := List.all_eq_true.mp hlen t (List.mem_range.mpr ht)
        simpa using this) t ht
    · exact known_byte hA hm hk hbl (by show 538 + 2 ≤ 544; omega) (untouched_spec hu)
  -- the value, `E::ONE`
  have hnv : NoWrap (bl + BitVec.ofNat 64 272) 24 := by
    unfold NoWrap at hnwl ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hv : EsAt d1.dmem (bl + BitVec.ofNat 64 272) [eNew 1 0 0] := esAt_of_limbs hnv fun j => match j with
    | ⟨0, _⟩ => by rw [addr_add]; exact l272
    | ⟨1, _⟩ => by rw [addr_add]; exact l280
    | ⟨2, _⟩ => by rw [addr_add]; exact l288
  -- the node
  have hnode := Term.leafAt (d := d1.dmem) (a := bl) (key := ⟨n, bk⟩)
    (ks := ks.map fun s => (s.eval E0).toNat) (v := eNew 1 0 0) l0
    ⟨⟨l8, by rw [Term.off_add]; exact l16, by rw [Term.off_add]; simpa [hks] using l24, by simp [hks], hn, hbk0, hbk8⟩,
      fun i h => by simpa using kw i (by simpa using h)⟩ hv hl538
  exact Term.formAt_words f0 f8 f16 hnode (by simp [FormRs.term]) (by simp [Term.leaf_entries, FormRs.term])

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A `Vec<Form>` built in its buffer, a record**, across a leaf from a cut `A` of G whose records are `r0`: the
buffer (region `rb`, the block `(gb, 24 · m)` being filled) holds in slot `i < m` the one-term form `col(ns[i], 0)`
(its key's buffer region `rk i` holding `ks i`, its leaf region `rl i`, both blocks being filled), as the leaf wrote
or the cut knows them (`hinl`), and the leaf writes the vector's header at the frame's `oV`; the other records' frame
bytes it leaves alone. The buffer and the forms become a record at `oV`, of height `0`; the blocks still being filled
are `padK`. -/
theorem GFacts.vecInl (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A : Cut2} (hA0 : Std0 A = true)
    {n : Nat} {r0 : GRecs} {pad padK : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 n r0 pad) g st) {Sy : SState}
    {d1 : MachineData} (hm : Match (A.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (A.envAt k g st.data) lim a →
      InLim (A.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (r0.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r0.recs, q.1 + q.2 ≤ 2072)
    {m rb : Nat} {gb : BitVec 64} (hb : (A.regions g)[rb]? = some (gb, 24 * m))
    {rk rl : Nat → Nat} {gk gl : Nat → BitVec 64} {ks : Nat → Sym}
    (hbk : ∀ i < m, (A.regions g)[rk i]? = some (gk i, 8))
    (hbl : ∀ i < m, (A.regions g)[rl i]? = some (gl i, 544))
    (hpp : pad.Perm (padK ++ (gb, 24 * m) :: (List.range m).flatMap fun i => [(gk i, 8), (gl i, 544)]))
    (hpK : PadOk padK)
    (hinl : (List.range m).all (fun i => (formWr rb (24 * i) (rl i) ++ (leafW (rl i) (rk i) 1).take 7 ++
      keyW (rk i) [ks i]).all (hasWord A Sy) && hasLen A Sy (rl i)) = true)
    {ns : List Nat} (hns : ns.length = m)
    (hkv : ∀ i < m, ((ks i).eval (A.envAt k g st.data)).toNat = ns.getD i 0)
    {oV : Nat} (hoV : oV + 24 ≤ 2064)
    (hhd : ([⟨0, oV, 8, .lit m⟩, ⟨0, oV + 8, 8, .ptr rb 0⟩, ⟨0, oV + 16, 8, .lit m⟩] : List Write).all
      (hasWord A Sy) = true)
    (hz : r0.HzOk (r0.hz ++ [oV])) (hm0 : m ≠ 0) (hm63 : m < 2 ^ 63) :
    GFacts rt σ0 m0 n { r0 with vs := r0.vs ++ [(oV, ns.map (col · 0))], hz := r0.hz ++ [oV] } padK g d1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  have hgb : (A.envAt k g st.data).base rb = gb := Env.base_eq hb
  have hmem : ∀ x, x ∈ padK ++ (gb, 24 * m) :: (List.range m).flatMap (fun i => [(gk i, 8), (gl i, 544)]) →
      x ∈ pad := fun x hx => hpp.mem_iff.mpr hx
  have hgb0 : gb ≠ 0 ∧ gb.toNat % 8 = 0 := hA.p.2 _ (hmem _ (List.mem_append_right _ List.mem_cons_self))
  have hpk : ∀ i < m, gk i ≠ 0 ∧ (gk i).toNat % 8 = 0 := fun i hi =>
    hA.p.2 _ (hmem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩))))
  have hinl' := List.all_eq_true.mp hinl
  have hhdw := List.all_eq_true.mp hhd
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval (A.envAt k g st.data)).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the header
  have e0 := usize_has hA hm (hhdw ⟨0, oV, 8, .lit m⟩ (by simp)) hb0 (by show oV + 8 ≤ 2072; omega)
  have e8 := usize_has hA hm (hhdw ⟨0, oV + 8, 8, .ptr rb 0⟩ (by simp)) hb0 (by show oV + 8 + 8 ≤ 2072; omega)
  have e16 := usize_has hA hm (hhdw ⟨0, oV + 16, 8, .lit m⟩ (by simp)) hb0
    (by show oV + 16 + 8 ≤ 2072; omega)
  rw [hlit _ (by omega)] at e0 e16
  rw [show (Sym.ptr rb 0).eval (A.envAt k g st.data) = gb by
    show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = _
    rw [hgb]
    exact BitVec.add_zero _] at e8
  have hhdr : VecHdrAt d1.dmem (off (fr0 m0) oV) ⟨m, gb⟩ m :=
    Term.vecHdrAt_words (b := ⟨m, gb⟩) e0 e8 e16 (le_refl _) hm63 hgb0.1 hgb0.2
  -- each slot's form
  have hform : ∀ i (hi : i < m), FormAt d1.dmem (off gb (24 * i)) (col (ns.getD i 0) 0)
      (some (.mk (gl i) [(⟨1, gk i⟩, [ns.getD i 0], eNew 1 0 0)] [])) := fun i hi => by
    have hc := hinl' i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hc
    have h := inline_formK hA hm (o := 24 * i) (n := 1) hb (by omega) (hbk i hi) (hbl i hi) (by decide)
      (hpk i hi).1 (hpk i hi).2 (ks := [ks i]) rfl hc.1 hc.2
    simp only [List.map_cons, List.map_nil, hkv i hi] at h
    rw [col_term] at h
    rw [off]
    exact h
  -- each slot's height `0`
  have hH : HeightsAt d1.dmem gb m 0 := fun i hi => ⟨0, by
    have hc := hinl' i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have h := usize_has hA hm (hc.1 ⟨rb, 24 * i + 8, 8, .lit 0⟩ (by simp [formWr])) hb
      (by show 24 * i + 8 + 8 ≤ 24 * m; omega)
    rw [hlit 0 (by decide)] at h
    rw [off]
    exact h, le_refl _⟩
  refine GFacts.leafWith hpre hS hA hA0 hm hw hlim hpK rfl rfl fun s hat hag => ?_
  have hat1 := (hat.move hag fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)).setHz hz
  let v : FormsShape :=
    ⟨⟨m, gb⟩, (List.range m).map fun i => some (.mk (gl i) [(⟨1, gk i⟩, [ns.getD i 0], eNew 1 0 0)] [])⟩
  have hfv : FormsAt d1.dmem (off (fr0 m0) oV) (ns.map (col · 0)) v := by
    refine ⟨by rw [List.length_map, hns]; exact hhdr, by simp [v, hns], fun i hi hi' => ?_⟩
    rw [List.length_map, hns] at hi
    have e : ns.getD i 0 = ns[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [v, List.getElem_map, List.getElem_range]
    rw [← e]
    exact hform i hi
  obtain ⟨hat2, hbs2⟩ := hat1.pushVec hfv fun _ => by rw [List.length_map, hns]; exact hH
  refine ⟨_, hat2, ?_⟩
  have hvb : v.blocks.Perm ((gb, 24 * m) :: (List.range m).flatMap fun i => [(gk i, 8), (gl i, 544)]) := by
    have hfb : ∀ i, formBlocks (some (Node.mk (gl i) [(⟨1, gk i⟩, [ns.getD i 0], eNew 1 0 0)] [])) =
        [(gl i, 544), (gk i, 8)] := fun i => Term.leaf_blocks _ _ (by decide) _
    have h1 : v.blocks = (gb, 24 * m) :: (List.range m).flatMap fun i => [(gl i, 544), (gk i, 8)] := by
      simp only [v, FormsShape.blocks, Buf.block, hm0, ite_false, List.flatMap_map, hfb, List.singleton_append]
    rw [h1]
    exact (perm_pairs _ _ _).cons _
  exact (hpp.append_right _).trans (by
    rw [List.append_assoc]
    exact ((hvb.symm.append_right _).trans hbs2.symm).append_left _)


/-- **`g_rows`, `B` keeping `A`'s first `p` regions** (its label regions with them). -/
theorem g_rowsL {l : Label} {S' : Nat} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : S' + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true)
    {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p)
        (hAl : LabsOk A = true)
    (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat}
    {r rk : GRecs} {f : FlushesRs} (hfl : r.fl = some f) (hrk : rk.fl = none) (hfo : rk.fo = r.fo)
    (hcl : rk.cl = r.cl) (hbuf : rk.buf = r.buf)
    {push pull : List FormRs} {X : GShape → List (BitVec 64 × Nat)} {sk : GShape → GShape}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r [] g st1.data)
    (hsplit : ∀ s, GAt r st1.data.dmem (fr0 m0) s → GAt rk st1.data.dmem (fr0 m0) (sk s) ∧
      (s.blocks r).Perm (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s ++
        (rowsBlocks s.fl ++ (sk s).blocks rk)))
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions ([] ++ (r.rb g ++ (rowsBlocks s.fl ++ (sk s).blocks rk))) (b + BitVec.ofNat 64 i))
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ (r.fo, 48) :: ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim (((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ (r.fo, 48) :: ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (([] ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ [] ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQc : ∀ σ s d2, Qc σ s st1.data d2 → RowsPost rt S' σ (fr0 m0 + BitVec.ofNat 64 r.fo) s.fl.push.buf
      s.fl.pull.buf f.push.length f.pull.length push pull (X s) st1.data d2) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { rk with fl := some (f.pair push pull) } []) g' st2) st1 := by
  refine Eventually.mono (g_callG (Sr := S') (l := l) (B := B) (σs := []) (res := []) (padF := fun _ => []) (r := r)
    (rk := rk) (r' := { rk with fl := some (f.pair push pull) }) (ws := (r.fo, 48) :: ws) (Pc := Pc) (Qc := Qc)
    hspec hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF hws hok hcv hrsp hrec hrec2 hg
    (fun _ => rfl) hPc (fun s hat => ?_) (Q := fun _ => True) (fun _ => trivial) hcl hbuf)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  obtain ⟨hk, hperm⟩ := hsplit s hat
  have hfl0 : FlushesAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 r.fo) f s.fl := (hat.2.2.1 f hfl).1
  let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s
  have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
    fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
  refine ⟨sk s, gone, rowsBlocks s.fl, hk, hperm, hbl s hat, fun σ d2 hq => ?_⟩
  obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hQc σ s d2 hq
  dsimp only at hrest
  obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2, hhk⟩ := hrest
  refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
    fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
    hdf2, hhk, fun hagY hat2 => ?_⟩
  · rcases h with h | h
    · exact .inl ⟨(r.fo, 48), List.mem_cons_self, h⟩
    · exact .inr h
  · rcases h with h | h
    · exact hno a ⟨(_, 48), List.mem_cons_self, h⟩
    · exact absurd h hg
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hbP with rfl | hbP
        · exact .inr (.inr (hgo ⟨b, List.mem_append_left _ hb, inRange_add hi⟩))
        · exact ((hbP b hb).2.2 i hi).1
      · rcases hbL with rfl | hbL
        · exact .inr (.inr (hgo ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
        · exact ((hbL b hb).2.2 i hi).1
    · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right fun h =>
        h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩)
  · -- the `Flushes` with its new row
    have hfl2 := hfl0.pair (d' := d2.dmem) (FormssAt.mapped hfl0.1) (FormssAt.mapped hfl0.2) hagY hvP hvL hbyP
      hbyL hfP hfL
    refine ⟨{ sk s with fl := ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩ },
      ⟨hat2.1, hat2.2.1, fun f' hf => ?_, hat2.2.2.2⟩, ?_⟩
    · obtain rfl := Option.some.inj hf
      refine ⟨?_, hcP, hcL⟩
      show FlushesAt d2.dmem (off (fr0 m0) rk.fo) _ _
      rw [hfo]
      exact hfl2
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, hrk, FlushesShape.blocks, FormssShape.blocks, List.count_append]
      omega


/-- **`g_bytecode`, `B` keeping `A`'s first `p` regions** (its label regions with them). -/
theorem g_bytecodeL (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
        (hBb : B.bounds = alignedG)
    (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs} {f : FlushesRs}
    (hfl0 : r0.fl = some f) (hvs0 : r0.vs = []) {oV pc cnt op : Nat} {ops : List FormRs}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call bytecodeLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } [] g st1.data)
    (hbl : ∀ s, GAt { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born,
      ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
        InRegions ([] ++ (r0.rb g ++ (rowsBlocks s.fl ++ GShape.blocks { r0 with fl := none } { s with vecs := [] })))
          (b + BitVec.ofNat 64 i))
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(r0.fo, 48), (oV, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oV, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hr8 : Sy.reg .r8 = some (.ptr 0 oV)) (hrsi : (reg st1.data .rsi).toNat = pc)
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hrcx : (reg st1.data .rcx).toNat = op)
    (hne : ∀ f ∈ ops, f.terms ≠ []) (hops : ops ≠ [])
    (hrec : ∀ q ∈ ({ r0 with fl := none } : GRecs).recs, ∀ w ∈ [(r0.fo, 48), (oV, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fl := none } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r0 with fl := some (f.bytecode pc cnt op ops) } []) g' st2) st1 := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi _ hrdi
  have hr81 := hreg .r8 oV hr8
  -- the records' shape: one vector
  have hshape : ∀ s, GAt { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } st1.data.dmem (fr0 m0) s →
      ∃ v0, s.vecs = [v0] ∧ s.vecs.getD 0 vD = v0 := fun s hat => by
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp hat.1.2.1
    exact ⟨v0, hv0, by rw [hv0]; rfl⟩
  refine g_rowsL (S' := bytecodeStack Sr 0) (l := bytecodeLabel)
    (Pc := fun σ s => BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (Qc := fun σ s => BytecodePost rt (bytecodeStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (r := { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] })
    (rk := { r0 with fl := none }) (push := (rowOf (({} : FlushesRs).bytecode pc cnt op ops)).1)
    (pull := (rowOf (({} : FlushesRs).bytecode pc cnt op ops)).2)
    (X := fun s => (s.vecs.getD 0 vD).blocks) (sk := fun s => { s with vecs := [] }) (ws := [(oV, 24)])
    (fun σ s => hbc _ σ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn
    hfl0 rfl rfl rfl rfl hA hm hpc hF
    (fun s hat => ?_) hbl (fun w hw' => (hw w hw').2.1) hok hcv hrsp hrec hrec2 hg
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun σ s d2 hq => ?_)
  · -- the records the call keeps
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    obtain ⟨⟨ht, -, -⟩, hcol, -, hl, hfs⟩ := hat
    refine ⟨⟨⟨ht, by simp [hvs0], fun i h => absurd h (by simp [hvs0])⟩, hcol, fun _ h => by simp at h, hl,
      fun i h h' => ⟨(hfs i h h').1, fun hz => (hfs i h h').2 (List.mem_append_left _ hz)⟩⟩,
      List.perm_iff_count.mpr fun a => ?_⟩
    rw [hge]
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append]
    omega
  · -- `bytecode`'s precondition
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, hcap⟩ := hfl f hfl0
    have hfv : FormsAt st1.data.dmem (off (fr0 m0) oV) ops v0 ∧ HeightsAt st1.data.dmem v0.buf.ptr ops.length 0 := by
      have := hvs 0 (by simp) (by simp [hv0])
      simp only [hv0, List.getElem_cons_zero] at this
      exact ⟨this.1, this.2 (by simp)⟩
    obtain ⟨hfv, hH⟩ := hfv
    -- the blocks the call takes: the `Flushes`' buffers and the operands'
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let rest := r0.rb g ++ (rowsBlocks s.fl ++ GShape.blocks { r0 with fl := none } { s with vecs := [] })
    have hL : ([] ++ (r0.rb g ++ s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] })).Perm (bl ++ rest) :=
      List.perm_iff_count.mpr fun a => by
        simp [bl, rest, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append]
        omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (r0.rb g ++ s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp hk0 hdf hrod (ws := [(r0.fo, 48), (oV, 24)])
      hw hwp hfl hcap (bl := v0.blocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => FormsShape.blocks_pos hx) hbp
    show BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length ops
      (s.vecs.getD 0 vD) st1.data
    rw [hge]
    unfold BytecodePre
    rw [hrdi1, hr81]
    exact ⟨hE, hSelf, hfv, hops, hne, hH, hArgs, hCon⟩
  · -- `bytecode`'s postcondition, its row
    simp only [BytecodePost, hrsi, hrdx, hrcx, hrdi1] at hq
    exact hq


/-- **`f_malL` for a walk that reads read-only data**: the walk from `withRo A ws` (`walkB`). -/
theorem f_malRo (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    {ws : List Write} (hws : ∀ w ∈ ws, w ∈ labWB)
    (hw : run code jt cs iA (withRo (cutG iA regsA wA bl retA buf labs) ws).S =
      some [⟨cnd, Sy, .call "malloc" B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG (cutG iA regsA wA bl retA buf labs) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat) {σs : List (Nat × Sym)} {j sz : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hun : ((({ r0 with fs := [] } : GRecs).recs).all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmv : ((fs.map Prod.fst).all fun o => movedOk2 (cutG iA regsA wA bl retA buf labs) Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hok : callOk2 σs [(.rax, j)] [] (cutG iA regsA wA bl retA buf labs) B (cutG iA regsA wA bl retA buf labs).rs.length
      Sy lim [] [] = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim ++ []).all
      (coveredP σs (exOf [(.rax, j)] []) (cutG iA regsA wA bl retA buf labs) B
        (cutG iA regsA wA bl retA buf labs).rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ (({ r0 with fs := fs } : GRecs).reloc ρ).recs, q.1 + q.2 ≤ 2072)
    {Q0 Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs bl Q0 c) g st)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2,
      blksAt bl (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2) = blksAt bl g)
    (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] ((cutG iA regsA wA bl retA buf labs).envAt k g st.data) d2))
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072 := by decide)
    (hz : ∀ q ∈ fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz := by decide)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl)
    (hd : DirtyG (cutG iA regsA wA bl retA buf labs) = true := by decide +kernel)
    (hlB : LabsB (cutG iA regsA wA bl retA buf labs) = true := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (FM rt σ0 m0 r0 (fs.map fun q => (ρ q.1, q.2)) bl j sz Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine walkB (cs := cs) hp hpre hS hA hA0 hd hlB hws hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hF := GFacts.leafMv hpre hS hA1 hA0 hm (callOk2_within hok) (fun h => cutG_lim hA1 hl h) hun h2072 ρ hmv
    hfr hz
  exact g_malloc (B := B) (padF := blksAt bl) hmal hSr hpre hA0 hB0 cutG_take10 hBr hAl hBal hBb hbn hA hm hpc
    hF (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hok hcv
    hrsp
    hrdi h8 hsz hrec2 hg hj
    hpad hQ

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
