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

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A word after a leaf** (`hasWord`). -/
theorem usize_has {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData}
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

/-- **A form's height `0` written by a leaf**: the word at offset `8` of the frame's 24 bytes at `o`. -/
theorem height_has {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr : BitVec 64} {o : Nat}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, 2072)) (ho : o + 24 ≤ 2072)
    (hw : hasWord c Sy ⟨0, o + 8, 8, .lit 0⟩ = true) : HeightsAt d1.dmem (off fr o) 1 0 := fun i hi => by
  obtain rfl : i = 0 := by omega
  have h := usize_has hA hm hw hb0 (by show o + 8 + 8 ≤ 2072; omega)
  have h0 : ((Sym.lit 0).eval (c.envAt k g st.data)).toNat = 0 := rfl
  rw [h0] at h
  refine ⟨0, ?_, le_refl _⟩
  rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- **A one-term form built inline**, after a leaf from `c`: the 24 bytes at `o` of region `rf` (`formWr rf o rl`,
the frame's `formW o rl` for `rf = 0`) point to
the leaf (region `rl`, `leafW rl rk n`), whose one key is the `n` columns `ks` in region `rk` (`keyW rk ks`) and
whose value is `E::ONE`. -/
theorem inline_form {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr bk bl : BitVec 64} {rf nf o rk rl n : Nat}
    (hb0 : (c.envAt k g st.data).regions[rf]? = some (fr, nf)) (ho : o + 24 ≤ nf)
    (hbk : (c.envAt k g st.data).regions[rk]? = some (bk, 8 * n))
    (hbl : (c.envAt k g st.data).regions[rl]? = some (bl, 544))
    (hn : n < 2 ^ 63) (hbk0 : bk ≠ 0) (hbk8 : bk.toNat % 8 = 0) {ks : List Sym} (hks : ks.length = n)
    (hw : (formWr rf o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord c Sy) = true)
    (hlen : wroteLen Sy rl = true) :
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

/-! ## The tree a one-term form's bytes fix -/

/-- Two `usize`s at one address are equal. -/
theorem UsizeAt.unique {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a n') :
    n = n' := by
  have e := (word_of_usizeAt h).symm.trans (word_of_usizeAt h')
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at this
  exact this

/-- **A form whose bytes are a one-term leaf's** (at a nonzero address, its key's buffer of nonzero capacity):
any tree `t` the form's bytes hold has the leaf's bytes and its key buffer's among its blocks. -/
theorem FormAt.leaf_bytes {d : DataMem} {a bl : BitVec 64} {f : FormRs} {cap : Nat} {p : BitVec 64}
    {ks : List Nat} {v : E} (h0 : FormAt d a f (some (.mk bl [(⟨cap, p⟩, ks, v)] []))) (hbl : bl ≠ 0)
    (hc : cap ≠ 0) {t : Option Node} (h : FormAt d a f t) :
    ∀ x ∈ [(bl, 544), (p, 8 * cap)], ∀ i < x.2, InRegions (formBlocks t) (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨_, hr0, -, -, hn0, -⟩ := h0
  unfold NodeAt at hn0
  obtain ⟨-, hlen0, -, hk0, -, -⟩ := hn0
  obtain ⟨hcap0, hptr0, -⟩ := (hk0 0 (by simp)).1.1
  match t, h with
  | none, h =>
    have : 0 = bl.toNat := UsizeAt.unique h.1 hr0
    exact absurd (BitVec.eq_of_toNat_eq (by rw [← this]; rfl)) hbl
  | some (.mk a' keys edges), ⟨_, hr, _, _, hn, _⟩ =>
    have ha : a' = bl := BitVec.eq_of_toNat_eq (UsizeAt.unique (n' := bl.toNat) hr hr0)
    subst ha
    unfold NodeAt at hn
    obtain ⟨hkl, hlen, -, hk, -, -⟩ := hn
    -- one key, as the length's first byte says
    have hl1 : keys.length = 1 := by
      have e := (WordAt.byte hlen (i := 0) (by decide)).symm.trans (WordAt.byte hlen0 (i := 0) (by decide))
      have := congrArg (fun o => (Option.getD o 0).toNat) e
      simp only [Option.getD_some, Nat.pow_zero, Nat.div_one, List.length_singleton, UInt8.toNat_ofNat',
        Nat.reducePow] at this
      omega
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hl1
    obtain ⟨hcap, hptr, -⟩ := (hk 0 (by simp)).1.1
    simp only [List.getElem_cons_zero] at hcap hptr hcap0 hptr0
    have ecap : k.1.cap = cap := UsizeAt.unique hcap hcap0
    have eptr : k.1.ptr = p := BitVec.eq_of_toNat_eq (UsizeAt.unique hptr hptr0)
    intro x hx i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(a', Node.size edges), by simp [formBlocks, Node.blocks], inRange_add ?_⟩
      unfold Node.size
      split <;> simp only at hi ⊢ <;> omega
    · refine ⟨(p, 8 * cap), ?_, inRange_add hi⟩
      have hb : k.1.block 8 = [(p, 8 * cap)] := by simp [Buf.block, ecap, eptr, hc]
      simp [formBlocks, Node.blocks, hb]

/-! ## A form on the frame, a record of G -/

section
variable [Host] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- **A form on the frame pushed on G's records**, its tree's blocks the record's. -/
theorem GAt.push {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) {o : Nat} {f : FormRs}
    {t : Option Node} (hf : FormAt d (off fr o) f t)
    (hz : o ∈ r.hz → HeightsAt d (off fr o) 1 0 := by intro h; exact absurd h (by decide)) :
    GAt { r with fs := r.fs ++ [(o, f)] } d fr { s with forms := s.forms ++ [t] } ∧
      (GShape.blocks { r with fs := r.fs ++ [(o, f)] } { s with forms := s.forms ++ [t] }) =
        GShape.blocks r s ++ formBlocks t := by
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  refine ⟨⟨ht, hc, hfl, by simp [hl], fun i hi hi' => ?_⟩, by
    simp [GShape.blocks, List.flatMap_append, List.append_assoc]⟩
  simp only [List.length_append, List.length_singleton] at hi hi'
  rcases Nat.lt_or_ge i r.fs.length with h1 | h1
  · simp only [List.getElem_append_left h1, List.getElem_append_left (show i < s.forms.length by omega)]
    exact hfs i h1 (by omega)
  · obtain rfl : i = r.fs.length := by omega
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.getElem_append_right (show s.forms.length ≤ r.fs.length by omega), hl]
    exact ⟨hf, hz⟩

omit [Host] in
/-- **A `Vec<Form>` on the frame pushed on G's records**, its blocks the record's. -/
theorem GAt.pushVec {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) {o : Nat}
    {fs : List FormRs} {v : FormsShape} (hf : FormsAt d (off fr o) fs v)
    (hz : o ∈ r.hz → HeightsAt d v.buf.ptr fs.length 0 := by intro h; exact absurd h (by decide)) :
    GAt { r with vs := r.vs ++ [(o, fs)] } d fr { s with vecs := s.vecs ++ [v] } ∧
      (GShape.blocks { r with vs := r.vs ++ [(o, fs)] } { s with vecs := s.vecs ++ [v] }).Perm
        (v.blocks ++ GShape.blocks r s) := by
  obtain ⟨⟨ht, hvl, hvs⟩, hc, hfl, hl, hfs⟩ := h
  refine ⟨⟨⟨ht, by simp [hvl], fun i hi hi' => ?_⟩, hc, hfl, hl, hfs⟩, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi hi'
    rcases Nat.lt_or_ge i r.vs.length with h1 | h1
    · simp only [List.getElem_append_left h1, List.getElem_append_left (show i < s.vecs.length by omega)]
      exact hvs i h1 (by omega)
    · obtain rfl : i = r.vs.length := by omega
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_right (show s.vecs.length ≤ r.vs.length by omega), hvl]
      exact ⟨hf, hz⟩
  · refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, List.flatMap_append, List.count_append]
    omega

/-- **G's facts with other offsets of height `0`** (`GAt.setHz`). -/
theorem GFacts.setHz {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : GFacts rt σ0 m0 n r pad g d) {hz : List Nat} (hok : r.HzOk hz) :
    GFacts rt σ0 m0 n { r with hz := hz } pad g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  exact ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat.setHz hok⟩, hpad⟩

/-- **A form on the frame becomes a record of G**: its tree's blocks move from the blocks the code is filling to
the record's. -/
theorem GFacts.addForm {n : Nat} {r : GRecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d) {o : Nat} {f : FormRs} {t : Option Node}
    (hp : pad.Perm (formBlocks t ++ pad')) (hf : FormAt d.dmem (off (fr0 m0) o) f t)
    (hz : o ∈ r.hz → HeightsAt d.dmem (off (fr0 m0) o) 1 0 := by intro h; exact absurd h (by decide)) :
    GFacts rt σ0 m0 n { r with fs := r.fs ++ [(o, f)] } pad' g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  beta_reduce at hperm hnb
  obtain ⟨hat', he⟩ := hat.push hf hz
  have hall : (pad' ++ (r.rb g ++ GShape.blocks { r with fs := r.fs ++ [(o, f)] }
      { s with forms := s.forms ++ [t] })).Perm (pad ++ (r.rb g ++ s.blocks r)) := by
    rw [he]
    refine List.perm_iff_count.mpr fun a => ?_
    have := hp.count_eq a
    simp only [List.count_append] at this ⊢
    omega
  exact ⟨⟨hdf, hP, σ, { s with forms := s.forms ++ [t] }, hrt, hperm.trans (hall.append_right σ0.live).symm,
    fun x hx => hnb x (hall.mem_iff.mp hx), hat'⟩, fun x hx => hpad x (hp.mem_iff.mpr (List.mem_append_right _ hx))⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
