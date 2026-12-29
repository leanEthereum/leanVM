module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# A frame's records: an operands' vector built by a leaf

`Tables.GFacts.opsVec` for `Held`: `bytecode`'s operands are built into a buffer the code is filling, each operand
but the last a form record on the frame, the last one written into the buffer inline. A leaf copies the frame's forms
into the buffer and writes the vector's header on the frame (`Held.opsVec`): the forms and the buffer become one
`Vec<Form>` record, its forms of height `0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk cut_usize usize_has)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The operands a `Vec<Form>` record**, across a leaf from a cut `A` whose records are `r0`, the forms `fs0` and
the operands `ops` on the frame: the leaf copies each operand's root and length into the buffer (region `rb`, the
block `(gb, 24 · (m + 1))` being filled, `m` the operands' number) with height `0`, as the cut knows it, the last
operand `fl` already in the buffer (its tree's blocks being filled too), and writes the vector's header at the
frame's `oV`; the other records' frame bytes it leaves alone. The operands and the buffer become a record at `oV`,
of height `0`; the blocks still being filled are `padK`. -/
theorem Held.opsVec (hC : Ctx F S [] σ0 m0) {A : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r0 : GRecs} {fs0 ops : List (Nat × FormRs)} {pad padK : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P { r0 with fs := fs0 ++ ops } pad g st.data) (hstd : RegsOk F N σ0 S m0 A g)
    (hbl : BlkIn N A g pad) {Sy : SState} {d1 : MachineData} (hm : Match (A.envAt k g st.data) Sy d1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] A lim = true)
    (hun : (({ r0 with fs := fs0 } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn F { r0 with fs := fs0 })
    {rb : Nat} {gb : BitVec 64} (hb : (A.regions g)[rb]? = some (gb, 24 * (ops.length + 1)))
    {fl : FormRs} {tl : Option Node}
    (hpp : pad.Perm (padK ++ (gb, 24 * (ops.length + 1)) :: formBlocks tl)) (hpK : PadOk padK)
    (hl : FormAt d1.dmem (off gb (24 * ops.length)) fl tl)
    (hlh : UsizeAt d1.dmem (off gb (24 * ops.length + 8)) 0)
    (hcp : (List.range ops.length).all (fun i => copied Sy rb (24 * i) 0 ((ops.map Prod.fst).getD i 0) 1 &&
      copied Sy rb (24 * i + 16) 0 ((ops.map Prod.fst).getD i 0 + 16) 1 && wrote Sy rb (24 * i + 8) (.lit 0)) = true)
    (hht : ((ops.map Prod.fst).all fun o => A.words.contains ⟨0, o + 8, 8, .lit 0⟩) = true)
    (hops : ∀ q ∈ ops, q.1 + 24 ≤ F + 8)
    {oV : Nat} (hoV : oV + 24 ≤ F + 8)
    (hhd : ([⟨0, oV, 8, .lit (ops.length + 1)⟩, ⟨0, oV + 8, 8, .ptr rb 0⟩, ⟨0, oV + 16, 8, .lit (ops.length + 1)⟩] :
      List Write).all (Tables.hasWord A Sy) = true)
    (hz : ({ r0 with fs := fs0 } : GRecs).HzOk (r0.hz ++ [oV])) (hm63 : ops.length + 1 < 2 ^ 63) :
    Held rt σ0 m0 F P { r0 with fs := fs0, vs := r0.vs ++ [(oV, ops.map Prod.snd ++ [fl])], hz := r0.hz ++ [oV] }
      padK g d1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  set m := ops.length with hmdef
  have hgb : (A.envAt k g st.data).base rb = gb := Env.base_eq hb
  have hgb0 : gb ≠ 0 ∧ gb.toNat % 8 = 0 :=
    hF.2.2.1 _ (hpp.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self))
  have hcpi := List.all_eq_true.mp hcp
  have hhdw := List.all_eq_true.mp hhd
  -- the header
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval (A.envAt k g st.data)).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have e0 := usize_has hA hm (hhdw ⟨0, oV, 8, .lit (m + 1)⟩ (by simp)) hb0 (by show oV + 8 ≤ F + 8; omega)
  have e8 := usize_has hA hm (hhdw ⟨0, oV + 8, 8, .ptr rb 0⟩ (by simp)) hb0 (by show oV + 8 + 8 ≤ F + 8; omega)
  have e16 := usize_has hA hm (hhdw ⟨0, oV + 16, 8, .lit (m + 1)⟩ (by simp)) hb0
    (by show oV + 16 + 8 ≤ F + 8; omega)
  rw [hlit _ (by omega)] at e0 e16
  rw [show (Sym.ptr rb 0).eval (A.envAt k g st.data) = gb by
    show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = _
    rw [hgb]
    exact BitVec.add_zero _] at e8
  have hhdr : VecHdrAt d1.dmem (off (frB F m0) oV) ⟨m + 1, gb⟩ (m + 1) :=
    Term.vecHdrAt_words (b := ⟨m + 1, gb⟩) e0 e8 e16 (le_refl _) hm63 hgb0.1 hgb0.2
  -- each copy's height `0`
  have hht' : ∀ i, i < m → UsizeAt d1.dmem (off gb (24 * i + 8)) 0 := fun i hi => by
    have hc := hcpi i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hc
    rw [off]
    exact usize_leaf hm hb (by omega) (wrote_spec hc.2)
  refine Held.leafWith hC hA hF hstd hbl hm hw hwo hpK fun s hat hag => ?_
  obtain ⟨hat0, htl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := fs0 }) hat
  generalize { s with forms := s.forms.take ({ r0 with fs := fs0 } : GRecs).fs.length } = s0 at hat0 hbs
  generalize s.forms.drop ({ r0 with fs := fs0 } : GRecs).fs.length = ts at htl hts hbs
  have hag0 : Agree st.data.dmem d1.dmem (GShape.blocks { r0 with fs := fs0 } s0) :=
    hag.mono fun x hx => by rw [hbs]; exact List.mem_append_left _ hx
  have hat1 := (hat0.move hag0 fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)).setHz hz
  -- the copies
  have hcopy : ∀ i (hi : i < m) (hi' : i < ts.length),
      FormAt d1.dmem (off gb (24 * i)) ops[i].2 ts[i] := fun i hi hi' => by
    have hc := hcpi i (List.mem_range.mpr hi)
    have ho : (ops.map Prod.fst).getD i 0 = ops[i].1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    simp only [Bool.and_eq_true, ho] at hc
    obtain ⟨⟨hr, hl16⟩, -⟩ := hc
    have hq := hops _ (List.getElem_mem hi)
    have hmap : ∀ o', o' + 8 ≤ F + 8 → Mapped (A.envAt k g st.data).mem0
        ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o') (8 * 1) := fun o' ho' j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs0 := copy_same hm hb (od := 24 * i) (by omega) hr (hmap _ (by omega))
    have hs16 := copy_same hm hb (od := 24 * i + 16) (by omega) hl16 (hmap _ (by omega))
    rw [Env.base_eq hb0] at hs0 hs16
    have h8 := cut_usize hA (List.contains_iff_mem.mp (List.all_eq_true.mp hht _
      (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))) hb0
    rw [hlit 0 (by decide)] at h8
    refine Tables.FormAt.copyTo (hts i hi hi') (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h8)
      (by rw [off, off]; exact hs0) (by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs16)
      (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, ← off]; exact hht' i hi) (hag.mono fun x hx => ?_)
    rw [hbs]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)
  -- the vector
  have hfv : FormsAt d1.dmem (off (frB F m0) oV) (ops.map Prod.snd ++ [fl]) ⟨⟨m + 1, gb⟩, ts ++ [tl]⟩ := by
    refine ⟨by simpa using hhdr, by simp [htl], fun i hi hi' => ?_⟩
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · simp only [List.getElem_append_left (show i < (ops.map Prod.snd).length by simpa using h1),
        List.getElem_append_left (show i < ts.length by omega), List.getElem_map]
      exact hcopy i h1 (by omega)
    · obtain rfl : i = m := by omega
      simp only [List.getElem_append_right (show (ops.map Prod.snd).length ≤ m by simp [hmdef]),
        List.getElem_append_right (show ts.length ≤ m by omega), List.length_map, htl]
      simpa [hmdef] using hl
  have hH : HeightsAt d1.dmem gb (ops.map Prod.snd ++ [fl]).length 0 := fun i hi => ⟨0, by
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact hht' i h1
    · obtain rfl : i = m := by omega
      exact hlh, le_refl _⟩
  obtain ⟨hat2, hbs2⟩ := hat1.pushVec hfv fun _ => hH
  have h3 : GShape.blocks { r0 with fs := fs0, hz := r0.hz ++ [oV] } s0 = GShape.blocks { r0 with fs := fs0 } s0 :=
    rfl
  rw [h3] at hbs2
  refine ⟨_, hat2, ?_⟩
  rw [hbs]
  refine ((hpp.append_right _).trans ?_).trans (hbs2.symm.append_left _)
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append, List.count_cons, FormsShape.blocks, Buf.block, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_one_ne_zero, ite_false, List.count_nil]
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
