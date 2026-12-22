module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call
public import ProverAsm.Bus.X64.LayoutTables.Term.Leaf

/-!
# `tables`' phase G: a one-term form built inline

`flushes_jump` builds most of its one-term forms inline: a key's buffer (`malloc(8 · n)`) holding the key's `n`
columns, a leaf (`malloc(544)`) whose one key is that buffer and whose value is `E::ONE`, and the `Form`'s 24 bytes
on the frame (`leafW`, `formW`). `inline_form` reads that form from the words a leaf wrote or its cut knows
(`hasWord`); `GFacts.addForm` moves its two blocks from the blocks the code is filling (`pad`) to a record of G.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A key's words in region `r`: the columns `ks`, from offset `0`. -/
def keyW (r : Nat) (ks : List Sym) : List Write := ks.zipIdx.map fun (s, i) => ⟨r, 8 * i, 8, s⟩

/-- The word `w` (of 8 bytes) after a leaf from the cut `c`: the leaf wrote it, or the cut knows it and the leaf
left it alone. -/
def hasWord (c : Cut2) (Sy : SState) (w : Write) : Bool :=
  w.n == 8 && (wrote Sy w.r w.off w.v || (c.words.contains w && untouched Sy w.r w.off 8))

/-- A leaf's 2-byte write `1` at offset 538 of region `r`: the node's length. -/
def wroteLen (Sy : SState) (r : Nat) : Bool :=
  (List.range 2).all fun t => findWrite r (538 + t) Sy.mem == some (.lit 1, t)

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A word after a leaf** (`hasWord`). -/
theorem usize_has (hA : At2 k m0 fsz Out H c P g st) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {w : Write} (hw : hasWord c Sy w = true) {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g st.data).regions[w.r]? = some (b, n)) (hn : w.off + 8 ≤ n) :
    UsizeAt d1.dmem (b + BitVec.ofNat 64 w.off) (w.v.eval (c.envAt k g st.data)).toNat := by
  simp only [hasWord, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hw
  obtain ⟨hw8, hw | ⟨hc, hu⟩⟩ := hw
  · exact usize_leaf hm hb hn (wrote_spec hw)
  · obtain ⟨r, o, n', v⟩ := w
    simp only at hw8
    subst hw8
    exact known_usize hA hm hc hb hn (untouched_spec hu)

/-- **A one-term form built inline**, after a leaf from `c`: the frame's 24 bytes at `o` (`formW o rl`) point to
the leaf (region `rl`, `leafW rl rk n`), whose one key is the `n` columns `ks` in region `rk` (`keyW rk ks`) and
whose value is `E::ONE`. -/
theorem inline_form (hA : At2 k m0 fsz Out H c P g st) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr bk bl : BitVec 64} {o rk rl n : Nat}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, 2072)) (ho : o + 24 ≤ 2072)
    (hbk : (c.envAt k g st.data).regions[rk]? = some (bk, 8 * n))
    (hbl : (c.envAt k g st.data).regions[rl]? = some (bl, 544))
    (hn : n < 2 ^ 63) (hbk0 : bk ≠ 0) (hbk8 : bk.toNat % 8 = 0) {ks : List Sym} (hks : ks.length = n)
    (hw : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord c Sy) = true)
    (hlen : wroteLen Sy rl = true) :
    FormAt d1.dmem (fr + BitVec.ofNat 64 o)
      (.term (ks.map fun s => (s.eval (c.envAt k g st.data)).toNat) (eNew 1 0 0))
      (some (.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (c.envAt k g st.data)).toNat, eNew 1 0 0)] [])) := by
  set E0 := c.envAt k g st.data
  have hnwl := hA.wf.noWrap rl bl 544 hbl
  have hall := List.all_eq_true.mp hw
  have hW : ∀ w ∈ formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks, hasWord c Sy w = true := hall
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
  have fw : ∀ (j : Nat) (v : Sym), j ≤ 16 → (⟨0, o + j, 8, v⟩ : Write) ∈ formW o rl →
      UsizeAt d1.dmem (fr + BitVec.ofNat 64 (o + j)) (v.eval E0).toNat := fun j v hj hmem =>
    usize_has (w := ⟨0, o + j, 8, v⟩) hA hm (hW _ (by simp [hmem])) hb0 (by simp only; omega)
  have f0 := fw 0 (.ptr rl 0) (by omega) (by simp [formW])
  have f8 := fw 8 (.lit 0) (by omega) (by simp [formW])
  have f16 := fw 16 (.lit 1) (by omega) (by simp [formW])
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
  have hl538 : ∀ t < 2, d1.dmem.get? (bl + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t) :=
    fun t ht => by
      rw [← addr_add]
      exact bytes_at hm hbl (by omega) (w := 2) (v := .lit 1) (fun t ht => by
        have := List.all_eq_true.mp hlen t (List.mem_range.mpr ht)
        simpa using this) t ht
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

/-! ## A form on the frame, a record of G -/

section
variable [Host] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}

/-- **A form on the frame becomes a record of G**: its tree's blocks move from the blocks the code is filling to
the record's. -/
theorem GFacts.addForm {n : Nat} {r : GRecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d) {o : Nat} {f : FormRs} {t : Option Node}
    (hp : pad.Perm (formBlocks t ++ pad')) (hf : FormAt d.dmem (off (fr0 m0) o) f t) :
    GFacts rt σ0 m0 n { r with fs := r.fs ++ [(o, f)] } pad' g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, ⟨ht, hc, hfl, hl, hfs⟩⟩, hpad⟩ := h
  beta_reduce at hperm hnb
  have hb : ((g 22, 624) :: GShape.blocks { r with fs := r.fs ++ [(o, f)] } { s with forms := s.forms ++ [t] }).Perm
      (formBlocks t ++ ((g 22, 624) :: s.blocks r)) := by
    have e : GShape.blocks { r with fs := r.fs ++ [(o, f)] } { s with forms := s.forms ++ [t] } =
        GShape.blocks r s ++ formBlocks t := by
      simp [GShape.blocks, List.flatMap_append, List.append_assoc]
    rw [e]
    exact List.perm_append_comm (l₁ := (g 22, 624) :: s.blocks r)
  have hall : (pad' ++ (g 22, 624) :: GShape.blocks { r with fs := r.fs ++ [(o, f)] }
      { s with forms := s.forms ++ [t] }).Perm (pad ++ (g 22, 624) :: s.blocks r) :=
    ((List.Perm.refl pad').append hb).trans (by
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans ((hp.symm).append_right _))
  refine ⟨⟨hdf, hP, σ, { s with forms := s.forms ++ [t] }, hrt, ?_, fun x hx => hnb x (hall.mem_iff.mp hx),
    ht, hc, hfl, by simp [hl], fun i hi hi' => ?_⟩, fun x hx => hpad x (hp.mem_iff.mpr (List.mem_append_right _ hx))⟩
  · exact hperm.trans (hall.append_right σ0.live).symm
  · simp only [List.length_append, List.length_singleton] at hi hi'
    rcases Nat.lt_or_ge i r.fs.length with h1 | h1
    · simp only [List.getElem_append_left h1, List.getElem_append_left (show i < s.forms.length by omega)]
      exact hfs i h1 (by omega)
    · obtain rfl : i = r.fs.length := by omega
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_right (show s.forms.length ≤ r.fs.length by omega), hl]
      exact hf

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
