module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pre
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild

/-!
# `tables`' phase G: `Vec<Form>`s, constants, and the `Flushes` builders' arguments

A `Vec<Form>` the code fills in a block of its own becomes a record of G once its header is on the frame: the blocks
the code was filling, and the forms' records it took, regrouped (`GFacts.regroup`). A form record copied word by
word, its height word `0` at both, holds the same form at its copy (`FormAt.copyTo`). A `constant(E::ZERO)` built
inline is a leaf with the empty key (`inline_const`). `flushesArgs_of` states what the builders `bytecode`,
`memory_cols` and the others need of their caller's `Flushes` and frame.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A `constant` leaf's words in region `r`: parent `0`, the empty key (capacity `0`, the dangling pointer `8`,
length `0`), the value's limbs `l` (`0` by default, `E::ZERO`). -/
def constW (r : Nat) (l : Nat × Nat × Nat := (0, 0, 0)) : List Write :=
  [⟨r, 0, 8, .lit 0⟩, ⟨r, 8, 8, .lit 0⟩, ⟨r, 16, 8, .lit 8⟩, ⟨r, 24, 8, .lit 0⟩, ⟨r, 272, 8, .lit l.1⟩,
    ⟨r, 280, 8, .lit l.2.1⟩, ⟨r, 288, 8, .lit l.2.2⟩]

/-- The tree of a `constant(v)` leaf at `a` (`E::ZERO` by default). -/
def constNode (a : BitVec 64) (v : E := 0) : Node := .mk a [(⟨0, 8⟩, [], v)] []

theorem constNode_blocks (a : BitVec 64) (v : E := 0) : formBlocks (some (constNode a v)) = [(a, 544)] := by
  simp [formBlocks, constNode, Node.blocks, Node.size, Buf.block]

/-- **A form record copied into another memory**: its root and its length copied, its height `0` at both, its
tree's blocks agreeing. -/
theorem FormAt.copyTo {d d' : DataMem} {a a' : BitVec 64} {f : FormRs} {t : Option Node} (h : FormAt d a f t)
    (h8 : UsizeAt d (off a 8) 0) (h0 : Same d d' a a' 8) (h16 : Same d d' (off a 16) (off a' 16) 8)
    (h8' : UsizeAt d' (off a' 8) 0) (hb : Agree d d' (formBlocks t)) : FormAt d' a' f t := by
  rcases t with _ | n
  · exact ⟨UsizeAt.move h.1 h0, UsizeAt.move h.2.1 h16, h.2.2⟩
  · obtain ⟨hh, hr, hh8, hl, hn, he⟩ := h
    obtain rfl : hh = 0 := UsizeAt.unique hh8 h8
    exact ⟨0, UsizeAt.move hr h0, h8', UsizeAt.move hl h16, NodeAt.agree _ hn hb, he⟩

/-- A `Vec<Vec<Form>>`'s rows' headers are data memory. -/
theorem FormssAt.mapped {d : DataMem} {a : BitVec 64} {fss : List (List FormRs)} {s : FormssShape}
    (h : FormssAt d a fss s) : Mapped d s.buf.ptr (24 * fss.length) := by
  intro j hj
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ j = 24 * q + r :=
    ⟨j / 24, j % 24, Nat.mod_lt _ (by decide), (Nat.div_add_mod j 24).symm⟩
  have hq : q < fss.length := by omega
  obtain ⟨⟨h0, h8, h16, -⟩, -, -⟩ := h.2.2 q hq (by rw [h.2.1]; exact hq)
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h0 h8 h16
  have key : ∀ (o n : Nat), UsizeAt d (s.buf.ptr + BitVec.ofNat 64 o) n → ∀ t < 8,
      (d.get? (s.buf.ptr + BitVec.ofNat 64 (o + t))).isSome := fun o n hu t ht => by
    rw [← addr_add, bytes_of_usizeAt hu t ht]
    rfl
  by_cases h1 : r < 8
  · exact key _ _ h0 r h1
  · by_cases h2 : r < 16
    · have := key _ _ h8 (r - 8) (by omega)
      rwa [show 24 * q + 8 + (r - 8) = 24 * q + r by omega] at this
    · have := key _ _ h16 (r - 16) (by omega)
      rwa [show 24 * q + 16 + (r - 16) = 24 * q + r by omega] at this

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **`constant(v)` built inline**, after a leaf from `c`: the 24 bytes at offset `o` of region `rf`
(`formWr rf o rl`) point to the leaf (region `rl`, `constW rl l`), whose one key is empty and whose value is `v`, its
limbs `l`. -/
theorem inline_constE {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {bf bl : BitVec 64} {rf o rl nf : Nat}
    (hbf : (c.envAt k g st.data).regions[rf]? = some (bf, nf)) (ho : o + 24 ≤ nf)
    (hbl : (c.envAt k g st.data).regions[rl]? = some (bl, 544)) (v : E) (l : Nat × Nat × Nat)
    (hl0 : (v.limb 0).lane.toNat = l.1) (hl1 : (v.limb 1).lane.toNat = l.2.1)
    (hl2 : (v.limb 2).lane.toNat = l.2.2)
    (hw : (formWr rf o rl ++ constW rl l).all (hasWord c Sy) = true) (hlen : wroteLen Sy rl = true) :
    FormAt d1.dmem (bf + BitVec.ofNat 64 o) (constant v) (some (constNode bl v)) := by
  set E0 := c.envAt k g st.data
  have hnwl := hA.wf.noWrap rl bl 544 hbl
  have hW : ∀ w ∈ formWr rf o rl ++ constW rl l, hasWord c Sy w = true := List.all_eq_true.mp hw
  have hpl : (Sym.ptr rl 0).eval E0 = bl := by
    show E0.base rl + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hbl]
    exact BitVec.add_zero _
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval E0).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the leaf's words
  have lw : ∀ (off v : Nat), off + 8 ≤ 544 → v < 2 ^ 64 → (⟨rl, off, 8, .lit v⟩ : Write) ∈ constW rl l →
      UsizeAt d1.dmem (bl + BitVec.ofNat 64 off) v := fun off v hoff hv hmem => by
    have := usize_has (w := ⟨rl, off, 8, .lit v⟩) hA hm (hW _ (by simp [hmem])) hbl hoff
    rwa [hlit v hv] at this
  have l0 := lw 0 0 (by omega) (by decide) (by simp [constW])
  have l8 := lw 8 0 (by omega) (by decide) (by simp [constW])
  have l16 := lw 16 8 (by omega) (by decide) (by simp [constW])
  have l24 := lw 24 0 (by omega) (by decide) (by simp [constW])
  have l272 := lw 272 l.1 (by omega) (hl0 ▸ (v.limb 0).lane.toNat_lt) (by simp [constW])
  have l280 := lw 280 l.2.1 (by omega) (hl1 ▸ (v.limb 1).lane.toNat_lt) (by simp [constW])
  have l288 := lw 288 l.2.2 (by omega) (hl2 ▸ (v.limb 2).lane.toNat_lt) (by simp [constW])
  -- the form's words
  have fw : ∀ (j : Nat) (v : Sym), j ≤ 16 → (⟨rf, o + j, 8, v⟩ : Write) ∈ formWr rf o rl →
      UsizeAt d1.dmem (bf + BitVec.ofNat 64 (o + j)) (v.eval E0).toNat := fun j v hj hmem =>
    usize_has (w := ⟨rf, o + j, 8, v⟩) hA hm (hW _ (by simp [hmem])) hbf (by simp only; omega)
  have f0 := fw 0 (.ptr rl 0) (by omega) (by simp [formWr])
  have f8 := fw 8 (.lit 0) (by omega) (by simp [formWr])
  have f16 := fw 16 (.lit 1) (by omega) (by simp [formWr])
  rw [Nat.add_zero, hpl] at f0
  rw [hlit 0 (by decide)] at f8
  rw [hlit 1 (by decide)] at f16
  -- the leaf's length
  have hl538 : ∀ t < 2, d1.dmem.get? (bl + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t) :=
    fun t ht => by
      rw [← addr_add]
      exact bytes_at hm hbl (by omega) (w := 2) (v := .lit 1) (fun t ht => by
        have := List.all_eq_true.mp hlen t (List.mem_range.mpr ht)
        simpa using this) t ht
  -- the value
  have hnv : NoWrap (bl + BitVec.ofNat 64 272) 24 := by
    unfold NoWrap at hnwl ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hv : EsAt d1.dmem (bl + BitVec.ofNat 64 272) [v] := esAt_of_limbs hnv fun j => match j with
    | ⟨0, _⟩ => by rw [addr_add]; exact hl0 ▸ l272
    | ⟨1, _⟩ => by rw [addr_add]; exact hl1 ▸ l280
    | ⟨2, _⟩ => by rw [addr_add]; exact hl2 ▸ l288
  -- the node
  have hnode := Term.leafAt (d := d1.dmem) (a := bl) (key := ⟨0, 8⟩) (ks := []) (v := v) l0
    ⟨⟨l8, by rw [Term.off_add]; exact l16, by rw [Term.off_add]; exact l24, le_refl _, by decide, by decide,
      by decide⟩, fun i h => absurd h (Nat.not_lt_zero _)⟩ hv hl538
  exact Term.formAt_words f0 f8 f16 hnode (by simp [constant, FormRs.term])
    (by simp [constNode, Term.leaf_entries, constant, FormRs.term])

/-- **`constant(E::ZERO)` built inline**: `inline_constE` at `0`. -/
theorem inline_const {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {bf bl : BitVec 64} {rf o rl nf : Nat}
    (hbf : (c.envAt k g st.data).regions[rf]? = some (bf, nf)) (ho : o + 24 ≤ nf)
    (hbl : (c.envAt k g st.data).regions[rl]? = some (bl, 544))
    (hw : (formWr rf o rl ++ constW rl).all (hasWord c Sy) = true) (hlen : wroteLen Sy rl = true) :
    FormAt d1.dmem (bf + BitVec.ofNat 64 o) (constant 0) (some (constNode bl)) :=
  inline_constE hA hm hbf ho hbl 0 (0, 0, 0) rfl rfl rfl hw hlen

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **G's facts regrouped**: the blocks the code was filling `pad` and the records `r` become the blocks `pad'` and
the records `r'`, the same blocks in all. -/
theorem GFacts.regroup {n : Nat} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d) (hpad : PadOk pad')
    (hs : ∀ s, GAt r d.dmem (fr0 m0) s → ∃ s', GAt r' d.dmem (fr0 m0) s' ∧
      (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) (hcG : r'.cl = r.cl := by rfl)
    (hbuf : r'.buf = r.buf := by rfl) : GFacts rt σ0 m0 n r' pad' g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := h
  beta_reduce at hperm hnb
  obtain ⟨s', hat', hp⟩ := hs s hat
  have hall : (pad' ++ (r'.rb g ++ s'.blocks r')).Perm (pad ++ (r.rb g ++ s.blocks r)) := by
    rw [GRecs.rb_of hbuf]
    exact List.perm_iff_count.mpr fun a => by
      have := hp.count_eq a
      simp only [List.count_append] at this ⊢
      omega
  exact ⟨⟨hdf, by rw [hcG, hbuf]; exact hP, σ, s', hrt, hperm.trans (hall.append_right σ0.live).symm,
    fun x hx => hnb x (hall.mem_iff.mp hx),
    hat'⟩, hpad⟩

/-- **A callee's arguments on the frame**, entered at the frame's base: the frame's ranges `ws` mapped, apart from
the GOT slots and none of them the runtime's; the blocks `bl` live; the ranges, the callee's stack and the blocks
pairwise apart. -/
theorem frameArgs_of (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {ws : List (Nat × Nat)}
    (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) {bl : List (BitVec 64 × Nat)}
    (hbl : ∀ x ∈ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2) (hpos : ∀ x ∈ bl, 0 < x.2)
    (hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    (∀ r ∈ frameAreas m0 ws, Mapped d1.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧
      Statement.TranscriptTier.NotOwned σ (frameAreas m0 ws) ∧ Statement.TranscriptTier.BlocksLive σ d1.dmem bl ∧
      Statement.TranscriptTier.Disjoint (frameAreas m0 ws ++ Statement.TranscriptTier.stackRegion d1 Sr :: bl) := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have harea : ∀ r ∈ frameAreas m0 ws, ∃ o, 8 ≤ o ∧ o + r.2 ≤ 2064 ∧ r = (fr0 m0 + BitVec.ofNat 64 o, r.2) :=
    fun r hr => by
      unfold frameAreas at hr
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1, h2, -⟩ := hw w hw'
      exact ⟨w.1, h1, h2, rfl⟩
  refine ⟨fun r hr => ?_, fun p ⟨r, hr, hp⟩ => ?_, fun x hx => ⟨(hbl x hx).1, (hbl x hx).2.1, (hbl x hx).2.2.1⟩,
    callee_disjoint hpre hSr hrsp hw hwp (fun x hx => (hbl x hx).2) hpos hbp⟩
  · obtain ⟨o, h8, ho, he⟩ := harea r hr
    rw [he]
    dsimp only
    refine ⟨fun i hi => ?_, ((frame_regions hpre hSr hrt hrsp h8 ho).1 _ (List.mem_singleton_self _)).2.2⟩
    rw [addr_add]
    exact (frame_mine hpre hS (by omega)).getRt hk0
  · obtain ⟨o, h8, ho, he⟩ := harea r hr
    rw [he] at hp
    dsimp only at hp
    rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hp
    obtain ⟨h1, h2⟩ := hp
    exact (frame_byte hpre hS (by omega) (by omega)).1.not_own hrt

omit [Host] in
theorem rodataF_pos : ∀ t ∈ stateDerivedRodata ++ flushesRodata, 0 < t.2.length := by decide

/-- **What a `Flushes` builder needs of its caller**, entered at the frame's base with the `Flushes` at the frame's
`fo`: its entry, the `Flushes` itself, its arguments (the frame's ranges `ws`, the blocks `bl` the forms it takes own)
and the constants it reads, apart from those ranges and the `Flushes`' buffers. -/
theorem flushesArgs_of (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {ws : List (Nat × Nat)}
    (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {fo : Nat} {f : FlushesRs} {sh : FlushesShape}
    (hfl : FlushesAt d1.dmem (fr0 m0 + BitVec.ofNat 64 fo) f sh)
    (hcap : FlCap sh) {bl : List (BitVec 64 × Nat)}
    (hbl : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hpos : ∀ x ∈ bl, 0 < x.2)
    (hbp : (sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    EntryOk rt Sr σ d1 ∧
      SelfAt σ d1.dmem (fr0 m0 + BitVec.ofNat 64 fo) sh.push.buf sh.pull.buf f.push.length f.pull.length ∧
      ArgsOk σ Sr sh.push.buf sh.pull.buf (frameAreas m0 ws) bl d1 ∧
      FlushesConstsAt σ Sr (frameAreas m0 ws ++ sh.push.buf.block 24 ++ sh.pull.buf.block 24) d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hT1 : Statement.TablesAt m0 S (clmulRodata ++ squareRodata) := hpre.2.2.2.2.2.2.2.1
  have hO1 := hpre.2.2.2.2.2.2.2.2.1
  have hT2 : Statement.TablesAt m0 S (stateDerivedRodata ++ flushesRodata) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hO2 : ∀ t ∈ stateDerivedRodata ++ flushesRodata, ∀ i < t.2.length,
      ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  obtain ⟨hT1', hO1'⟩ := tables_callee hpre hSr hrt hrsp hrod hT1 hO1
  obtain ⟨hT2', hO2'⟩ := tables_callee hpre hSr hrt hrsp hrod hT2 hO2
  have hc := consts_callee hpre hSr hrt hrsp hrod (ws := ws) fun w hw' => by have := hw w hw'; omega
  have hpos' : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl, 0 < x.2 := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      exacts [Buf.block_pos (by decide) hx, Buf.block_pos (by decide) hx]
    · exact hpos x hx
  have hbuf : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24,
      x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl := fun x hx => List.mem_append_left _ hx
  -- each of the ranges: the frame's bytes at `o`
  have harea : ∀ r ∈ frameAreas m0 ws, ∃ o, 8 ≤ o ∧ o + r.2 ≤ 2064 ∧ r = (fr0 m0 + BitVec.ofNat 64 o, r.2) :=
    fun r hr => by
      unfold frameAreas at hr
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1, h2, -⟩ := hw w hw'
      exact ⟨w.1, h1, h2, rfl⟩
  -- the tables apart from the ranges and the buffers
  have hapT : ∀ {L : List (Label × List UInt8)}, Statement.TablesAt m0 S L →
      (∀ t ∈ L, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i)) → (∀ t ∈ L, 0 < t.2.length) →
      ∀ t ∈ L, ∀ b ∈ frameAreas m0 ws ++ sh.push.buf.block 24 ++ sh.pull.buf.block 24,
        Apart b.1 b.2 (Kraken.label! t.1).toBitVec t.2.length := fun hT hO hp t ht b hb => by
    obtain ⟨-, hmap, hnw, hap⟩ := hT t ht
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨o, h8, ho, he⟩ := harea b hb
        rw [he]
        exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))
      · exact apart_symm (newBlk_apart_entry (hbl b (hbuf b (List.mem_append_left _ hb))).2
          (hpos' b (hbuf b (List.mem_append_left _ hb))) (hp t ht) hmap (hO t ht))
    · exact apart_symm (newBlk_apart_entry (hbl b (hbuf b (List.mem_append_right _ hb))).2
        (hpos' b (hbuf b (List.mem_append_right _ hb))) (hp t ht) hmap (hO t ht))
  have hsub : ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], ∀ t ∈ ts,
      t ∈ clmulRodata ++ squareRodata ∨ t ∈ stateDerivedRodata ++ flushesRodata := fun ts hts t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl
    · exact .inl (List.mem_append_left _ ht)
    · exact .inl (List.mem_append_right _ ht)
    · exact .inr (List.mem_append_left _ ht)
    · exact .inr (List.mem_append_right _ ht)
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  obtain ⟨hA1, hA2, hA3, hA4⟩ := frameArgs_of hpre hSr hrt hrsp hk0 hw hwp hbl hpos' hbp
  refine ⟨⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret⟩,
    ⟨hfl.1.1, hfl.2.1, hcap.1, hcap.2, fun x hx => hA3 x (List.mem_append_left _ hx)⟩,
    ⟨hA1, hA2, fun x hx => hA3 x (List.mem_append_right _ hx), hA4⟩,
    fun c hc' => ?_, fun ts hts => ⟨fun t ht => (hsub ts hts t ht).elim (hT1' t) (hT2' t), fun b hb t ht => ?_,
      fun t ht => (hsub ts hts t ht).elim (hO1' t) (hO2' t)⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc c hc'
    obtain ⟨hes, -, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc'
    refine ⟨h1, h2, fun r hr => ?_, h4⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact h3 r hr
      · exact newBlk_apart_entry (hbl r (hbuf r (List.mem_append_left _ hr))).2
          (hpos' r (hbuf r (List.mem_append_left _ hr))) (l := 24) (by decide)
          (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
    · exact newBlk_apart_entry (hbl r (hbuf r (List.mem_append_right _ hr))).2
        (hpos' r (hbuf r (List.mem_append_right _ hr))) (l := 24) (by decide)
        (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
  · rcases hsub ts hts t ht with h | h
    · exact hapT hT1 hO1 rodata_pos t h b hb
    · exact hapT hT2 hO2 rodataF_pos t h b hb

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
