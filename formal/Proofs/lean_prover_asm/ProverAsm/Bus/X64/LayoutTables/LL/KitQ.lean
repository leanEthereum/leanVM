module

public import ProverAsm.Bus.X64.LayoutTables.LL.S

/-!
# `layout_limb`: the steps with the constant a record whose leaf is a region

With `a = b` set, the constant `constant(E::ZERO)` is a record at the frame's 8 (`rK`, of height `0`) and its leaf
stays region 7 of the cuts up to the first `dying_next`, so that the cuts know its words. Its bytes are then the
record's (`rec_blocks`), not among the blocks the code is filling, which `held_leafQ` (`Held.leafWithW` whose leaf
writes no region of a record) and `blkQ` allow. A leaf that writes nothing keeps the memory (`held_dmem`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)

set_option Elab.async false

@[expose] public section

/-- The constant's record: `constant(E::ZERO)` at the frame's 8, of height `0`. -/
abbrev rK : GRecs := rL [(8, constant 0)] [8]

/-- **The constant's tree**: a leaf at the root word `x`, of 544 bytes, its key's buffer empty when the key's capacity
word is `0`. -/
theorem rec_tree {d : DataMem} {fr x : BitVec 64} {s : GShape} (hat : GAt rK d fr s)
    (hx : UsizeAt d (fr + BitVec.ofNat 64 8) x.toNat) :
    ∃ keys, s.forms = [some (.mk x keys [])] ∧ keys.length = 1 ∧ NodeAt d 0 none (.mk x keys []) ∧
      (Node.mk x keys []).entries = (constant 0).terms := by
  have hl1 : s.forms.length = 1 := hat.2.2.2.1
  obtain ⟨t, ht⟩ : ∃ t, s.forms = [t] := by
    rcases h' : s.forms with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> rw [h'] at hl1 <;> simp at hl1
    exact ⟨t, rfl⟩
  have hrec := hat.2.2.2.2 0 (by simp) (by simp [ht])
  simp only [ht] at hrec
  obtain ⟨hf, hz⟩ := hrec
  have hh := hz (by simp)
  rcases t with _ | ⟨a, keys, edges⟩
  · exact absurd hf.2.2 (by simp [constant, FormRs.term])
  obtain ⟨h, h0, h8, h16, hn, he⟩ := hf
  obtain ⟨h', hh8, hle⟩ := hh 0 (by decide)
  have e8 : h = h' := Tables.UsizeAt.unique h8 (by simpa [off] using hh8)
  obtain rfl : h = 0 := by omega
  have ha : a = x := by
    have := Tables.UsizeAt.unique h0 (by simpa [off] using hx)
    exact BitVec.eq_of_toNat_eq this
  subst ha
  have hn' := hn
  unfold NodeAt at hn'
  obtain ⟨-, -, -, -, hleaf, -⟩ := hn'
  obtain rfl := hleaf rfl
  refine ⟨keys, ht, ?_, hn, he⟩
  have := congrArg List.length he
  simpa [Node.entries, Node.weave, constant, FormRs.term] using this

/-- **The constant's leaf is the record's block.** -/
theorem rec_blocks {d : DataMem} {fr x : BitVec 64} {s : GShape} (hat : GAt rK d fr s)
    (hx : UsizeAt d (fr + BitVec.ofNat 64 8) x.toNat) : (x, 544) ∈ s.blocks rK := by
  obtain ⟨keys, ht, -, -, -⟩ := rec_tree hat hx
  simp [GShape.blocks, ht, formBlocks, Node.blocks, Node.size]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}

/-- **The facts in a memory with the same bytes.** -/
theorem held_dmem {F : Nat} {Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d d1 : MachineData} (h : Held rt σ0 m0 F Q r pad g d) (hd : d1.dmem = d.dmem)
    (hdf : d1.df = d.df) : Held rt σ0 m0 F Q r pad g d1 := by
  obtain ⟨h1, h2, h3, σ, s, h4, h5, h6, h7⟩ := h
  refine ⟨hdf.trans h1, h2, h3, σ, s, ?_, h5, fun x hx => ?_, by rw [hd]; exact h7⟩
  · exact ⟨by rw [hd]; exact h4.1, h4.2, fun p hp hn => by rw [hd]; exact h4.hole p hp hn, h4.threads⟩
  · have := h6 x hx
    unfold NewBlk at this ⊢
    rw [hd]
    exact this

/-- **A leaf that writes nothing keeps the memory.** -/
theorem nowrite_dmem {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtLL k S σ0 m0 c P0 g st) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : writesWithin Sy [] = true) : d1.dmem = st.data.dmem :=
  Std.ExtHashMap.ext_getElem? fun p => by
    have := hm.sameOutside_within hA.wf hw p fun ⟨q, hq, _⟩ => by cases hq
    simp only [Std.ExtHashMap.get?_eq_getElem?] at this
    exact this

/-- **`Held.leafWithW` for a leaf that writes no region of a record**: the regions from 7 it writes are among the
blocks the code is filling (`hbl`); the others may be the records'. -/
theorem held_leafQ (hC : Ctx 544 S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtLL k S σ0 m0 c P0 g st)
    {Q : (Nat → BitVec 64) → Prop} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 544 Q r pad g st.data) (hstd : RegsOk 544 7 σ0 S m0 c g)
    {W : List Nat} (hWm : ∀ i ∈ W, 0 < i ∧ i < 7 ∧ i ∉ c.born)
    (hWg : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → GotApart b n)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 7 W c lim = true)
    (hbl : ∀ q ∈ lim, 7 ≤ q.1 → ∀ b sz, (c.regions g)[q.1]? = some (b, sz) → ∀ i < sz,
      InRegions pad (b + BitVec.ofNat 64 i)) (hpad : Tables.PadOk pad')
    (hT : ∀ s, GAt r st.data.dmem ((rspOf m0 - BitVec.ofNat 64 544)) s →
      Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem ((rspOf m0 - BitVec.ofNat 64 544)) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    Held rt σ0 m0 544 Q r' pad' g d1 := by
  obtain ⟨hdf, hP, -, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hlive : ∀ x ∈ pad ++ s.blocks r, x ∈ σ.live := fun x hx => hperm.mem_iff.mpr (List.mem_append_left _ hx)
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (∃ j < 544 + 8, a = (rspOf m0 - BitVec.ofNat 64 544) + BitVec.ofNat 64 j) ∨
      (Mine [] σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    have hle := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
      decide_eq_true_eq] at hle
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hle
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hle.1 with (h0 | hWq) | hN
    · rw [h0, hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inl ⟨i, hi, rfl⟩
    · obtain ⟨h0, hN, hnb0⟩ := hWm q.1 hWq
      refine .inr (.inl ⟨hstd.mine q.1 b sz h0 hN hnb0 hb' i hi, fun l hl t ht he => ?_⟩)
      exact hWg q.1 hWq b sz hb' l hl t ht (he ▸ inRange_add hi)
    · exact .inr (.inr (hbl q hq hN b sz hb' i hi))
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨j, hj, rfl⟩ | ⟨hmn, -⟩ | ⟨x, hx, hxa⟩
    · exact frame_not_new hC (L := s.blocks r) (fun x hx => hnb x (List.mem_append_right _ hx)) hj hin
    · exact mine_not_new (fun x hx => hnb x (List.mem_append_right _ hx)) hmn hin
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact Tables.apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  obtain ⟨s', hat', hp⟩ := hT s hat fun p hp => hs1 p fun h => hmiss h hp
  have hall : (pad' ++ s'.blocks r').Perm (pad ++ s.blocks r) := hp.symm
  refine ⟨hm.df.trans hdf, hP, hpad, σ, s',
    Tables.RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ?_,
    hperm.trans (hall.append_right σ0.live).symm, fun x hx => (hnb x (hall.mem_iff.mp hx)).kept hk1, hat'⟩
  rcases hW ha with ⟨j, hj, rfl⟩ | ⟨hmn, hgot⟩ | ⟨x, hx, hxa⟩
  · exact ⟨frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2, (frame_byte hC hj).2.2.2.2⟩
  · exact ⟨mine_not_own hrt hmn, hgot⟩
  · exact Tables.safe_live hrt (hlive x (List.mem_append_left _ hx)) hxa

/-- **A leaf that keeps the records** (`keptK`) and writes no region of a record. -/
theorem l_keepQ (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}
    {hz : List Nat} {pad : List (BitVec 64 × Nat)} (hF : Held rt σ0 m0 544 Q (rL fs hz) pad g st.data)
    {W : List Nat} (hWm : ∀ i ∈ W, 0 < i ∧ i < 7 ∧ i ∉ c.born) (hW1 : ∀ i ∈ W, i = 1)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hwo : WriteOk 7 W c lim = true)
    (hbl : ∀ q ∈ lim, 7 ≤ q.1 → ∀ b sz, (c.regions g)[q.1]? = some (b, sz) → ∀ i < sz,
      InRegions pad (b + BitVec.ofNat 64 i))
    (hfs : ∀ q ∈ fs, q.1 + 24 ≤ 552) (hun : (fs.map Prod.fst).all (keptK c Sy) = true) :
    Held rt σ0 m0 544 Q (rL fs hz) pad g d1 := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hc h22).regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hb1 := res_region hc hA (d := st.data)
  have := held_leafQ hC hA hF hstd hWm (fun i hi b n hb => by
      obtain rfl := hW1 i hi
      have hb' : (c.envAt k g st.data).regions[1]? = some (b, n) := hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact (res_off h).2.2) hm hw hwo hbl hF.2.2.1 fun s hat hag =>
    ⟨s, hat.reloc id hag (fun q hq => by simp [GRecs.recs] at hq) (fun q hq =>
      keptK_same hA hm hb0 (hfs q hq) (List.all_eq_true.mp hun q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      (fun _ _ h => h), .refl _⟩
  simpa [Arith.reloc_id] using this

omit [Host] in
/-- **The regions from 7 of a cut whose region 7 is the constant's leaf**: the leaf the record's block, the others
`bl` among the blocks `pad`. -/
theorem blkQ [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ (51, 544) :: bl)
    (hborn : ∀ q < bl.length + 1, 7 + q ∈ c.born) (hb7 : ∀ j ∈ c.born, 7 ≤ j) {g : Nat → BitVec 64}
    {d : DataMem} {s : GShape} (hat : GAt rK d (frB 544 m0) s)
    (hx : UsizeAt d (frB 544 m0 + BitVec.ofNat 64 8) (g 51).toNat) {pad : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ pad) : BlkIn 7 c g (pad ++ s.blocks rK) :=
  mk_blkIn7 hrs (fun q hq => hborn q (by simpa using hq)) hb7 fun x hx' => by
    simp only [List.map_cons, List.mem_cons] at hx'
    rcases hx' with rfl | hx'
    · exact List.mem_append_right _ (rec_blocks hat hx)
    · exact List.mem_append_left _ (hL x hx')

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
