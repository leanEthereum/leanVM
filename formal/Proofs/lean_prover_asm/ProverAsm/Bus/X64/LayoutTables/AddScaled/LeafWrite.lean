module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import ProverAsm.Bus.X64.LayoutTables.Tables.HExit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key written into the leaf with room

`lw_step`: the key's slot takes the clone and `E::ZERO`, the leaf's length and `self`'s grow; the tree
holds the key, on to the value's update (`v`). The new leaf (`newLeaf`) is the old one with the key
inserted at the edge; its entries are `entryAdd`'s (`newLeaf_entries`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr usizesAt_congr esAt_congr)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_usize)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The new leaf -/

theorem flatMap_insertIdx_perm {α β : Type} (f : α → List β) {l : List α} {i : Nat} (hi : i ≤ l.length) (x : α) :
    ((l.insertIdx i x).flatMap f).Perm (f x ++ l.flatMap f) := by
  have := (List.perm_insertIdx x l hi).flatMap_right f
  simpa using this

/-- The leaf with the key `kv` at the edge `i`. -/
def newLeaf (a : BitVec 64) (ks : List KV) (i : Nat) (kv : KV) : Node := .mk a (ks.insertIdx i kv) []

/-- **The new leaf's entries**: below the parents, `entryAdd`'s. -/
theorem newLeaf_entries {T : Node} {m : List Nat} {cx : Path} {a : BitVec 64} {ks : List KV}
    (h : Around T m cx (.mk a ks [])) (hT : TermsSorted T.entries) (hf : (findKey m ks).2 = false)
    (b : Buf) (v : E) :
    (plug cx (newLeaf a ks (findKey m ks).1 (b, m, 0 + v))).entries = entryAdd T.entries m v := by
  rw [plug_entries, newLeaf, Clone.entries_mk, ← vacant_entries h hT hf v]
  simp [Node.weave, List.map_insertIdx]

/-- The new leaf has one entry more. -/
theorem newLeaf_len (a : BitVec 64) (ks : List KV) {i : Nat} (hi : i ≤ ks.length) (kv : KV) :
    (newLeaf a ks i kv).entries.length = (Node.mk a ks []).entries.length + 1 := by
  simp only [newLeaf, Clone.entries_mk, Clone.weave_length, List.map_nil, List.sum_nil, List.length_map,
    List.length_insertIdx_of_le_length hi]
  omega

theorem setEdge_len_succ (p : Node) {j : Nat} (hj : j < p.edges.length) {n n' : Node}
    (h : n'.entries.length = n.entries.length + 1) :
    (p.setEdge j n').entries.length = (p.setEdge j n).entries.length + 1 := by
  obtain ⟨a, ks, es⟩ := p
  have hj' : j < es.length := hj
  simp only [Node.setEdge, Clone.entries_mk, Clone.weave_length, List.map_set, List.sum_set,
    List.length_map, hj', ite_true, h]
  omega

/-- **One more entry in a subtree** is one more in the tree. -/
theorem plug_len_succ : ∀ (ctx : Path), PathOk ctx → ∀ {n n' : Node},
    n'.entries.length = n.entries.length + 1 → (plug ctx n').entries.length = (plug ctx n).entries.length + 1
  | [], _, _, _, h => h
  | (p, _) :: ctx, hok, _, _, h =>
    plug_len_succ ctx (fun q hq => hok q (List.mem_cons_of_mem _ hq))
        (setEdge_len_succ p (hok _ List.mem_cons_self).2 h)

/-- `trunc16(len + 1)` of a leaf's length below eleven. -/
theorem trunc_succ : ∀ L, L < 11 →
    UnOp.apply .trunc .W16 (BinOp.apply .add .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (L + 1) := by decide


theorem set_insertIdx {α : Type} : ∀ (l : List α) (i : Nat) (x y : α), i ≤ l.length →
    (l.insertIdx i x).set i y = l.insertIdx i y
  | l, 0, x, y, _ => by simp
  | [], _ + 1, _, _, h => by simp at h
  | z :: l, i + 1, x, y, h => by
    simp only [List.insertIdx_succ_cons, List.set_cons_succ]
    rw [set_insertIdx l i x y (by simp at h; omega)]

/-- The ranges `lw`'s leaf writes. -/
abbrev limLw : List (Nat × Nat × Nat) :=
  [(5, 16, 24), (7, 0, 2), (6, 280, 288), (6, 272, 280), (6, 264, 272), (6, 16, 24), (6, 8, 16), (6, 0, 8)]

sym_walk wLw := run code jt cuts lw.i lw.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The key written into the leaf** (`lw`): on to the value's update (`v`). -/
theorem lw_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lw (PLw rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .lw g') st := by
  have hC := ctx hpre hS
  have hc : Std0 lw = true := by decide +kernel
  obtain ⟨⟨t, h, kk, kb, m, c, T, H, cx, a, ks, d0, ⟨⟨σ, xs, hG, hW, hCl, hSp, hH, hAr, hlenH, hPS, hn, h30⟩,
    hf, h40, h56⟩, hl, hk0, hk, hdf, hs0, hgap, hlen, hpar⟩, hsl, h50, h60⟩ := hA.p
  obtain ⟨f1, -, -, -⟩ := findKey_spec m ks
  rw [hf] at f1
  have hil : (g' 49).toNat ≤ ks.length := by simpa using f1
  have hfk : (findKey m ks).2 = false := by rw [hf]
  have hfi : (findKey m ks).1 = (g' 49).toNat := by rw [hf]
  have h59 := slot_eq hsl h56
  have ha30 : g' 30 = a := h30
  -- the leaf's block and its bytes
  have hblk : (a, 544) ∈ formBlocks (some T) ++ xs := by
    refine List.mem_append_left _ ?_
    show _ ∈ T.blocks
    rw [← hAr.1]
    exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
  have hnwa : NoWrap a 544 := world_nowrap hpre hW hblk
  have hnws : NoWrap (reg m0 .rdi) 24 := (pre_apart hpre).1 _ List.mem_cons_self
  unfold NoWrap at hnwa hnws
  have e59 : (g' 59).toNat = a.toNat + (8 + 24 * (g' 49).toNat) := by
    rw [h59, ha30, off, toNat_add_ofNat _ _ (by omega)]
  have e60 : (g' 60).toNat = a.toNat + 538 := by
    rw [h60, ha30, show (538#64 : BitVec 64) = BitVec.ofNat 64 538 from rfl, toNat_add_ofNat _ _ (by omega)]
  -- the leaf is apart from `self`
  have hapS : a.toNat + 544 ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 24 ≤ a.toNat := by
    have := apart_of_sep (Q := fun p => ¬InRange (reg m0 .rdi) 24 p) (b := a) (n := 544) (b2 := reg m0 .rdi)
      (n2 := 24) (by decide) (by decide)
      (fun j hj => world_not_self hpre hS hW ⟨_, hblk, Clone.inRange_add hj⟩) fun j hj h => h (Clone.inRange_add hj)
    exact this
  have hb5 : (lw.envAt k g' st.data).regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have hb6 : (lw.envAt k g' st.data).regions[6]? = some (g' 59, 288) := rfl
  have hb7 : (lw.envAt k g' st.data).regions[7]? = some (g' 60, 2) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf [] (lw.envAt k g' st.data), ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩, trivial⟩
  have hs1 := hm.sameOutside_within hA.wf (lim := limLw) (by decide +kernel)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the bytes the leaf writes
  have hR : ∀ p, InLim (lw.envAt k g' st.data) limLw p →
      (a.toNat + (8 + 24 * (g' 49).toNat) ≤ p.toNat ∧ p.toNat < a.toNat + (32 + 24 * (g' 49).toNat)) ∨
      (a.toNat + (272 + 24 * (g' 49).toNat) ≤ p.toNat ∧ p.toNat < a.toNat + (296 + 24 * (g' 49).toNat)) ∨
      (a.toNat + 538 ≤ p.toNat ∧ p.toNat < a.toNat + 540) ∨
      ((reg m0 .rdi).toNat + 16 ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 24) := by
    intro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [limLw, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only at h1 h2; omega)
      | (rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only at h1 h2; omega)
      | (rw [hb7, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only at h1 h2; omega)
  set i := (g' 49).toNat with hi
  set kv : KV := (⟨m.length, g' 28⟩, m, 0) with hkv
  have hi10 : i ≤ 10 := by omega
  have ta : ∀ x, x < 544 → (a + BitVec.ofNat 64 x).toNat = a.toNat + x := fun x hx =>
    toNat_add_ofNat _ _ (by omega)
  have hblkT : (a, 544) ∈ formBlocks (some T) := by
    show _ ∈ T.blocks
    rw [← hAr.1]
    exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
  -- a byte of the leaf off the written ranges is not written
  have hnl : ∀ x, x < 544 → (x < 8 + 24 * i ∨ 32 + 24 * i ≤ x) → (x < 272 + 24 * i ∨ 296 + 24 * i ≤ x) →
      (x < 538 ∨ 540 ≤ x) → ¬InLim (lw.envAt k g' st.data) limLw (a + BitVec.ofNat 64 x) :=
    fun x hx h1 h2 h3 hin => by
      have := ta x hx
      rcases hR _ hin with h | h | h | h <;> omega
  -- the written bytes: the leaf's and `self`'s length
  have hlim : ∀ p, InLim (lw.envAt k g' st.data) limLw p → InRange a 544 p ∨ LenByte m0 p := fun p hp => by
    rcases hR p hp with h | h | h | h
    · left; exact (inRange_iff hnwa).mpr ⟨by omega, by omega⟩
    · left; exact (inRange_iff hnwa).mpr ⟨by omega, by omega⟩
    · left; exact (inRange_iff hnwa).mpr ⟨by omega, by omega⟩
    · right
      refine ⟨p.toNat - (reg m0 .rdi).toNat, by omega, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hs : SameOutside d0.dmem st'.data.dmem (fun p => InRange a 544 p ∨ scratchRet m0 S p ∨ LenByte m0 p) :=
    (hs0.trans hs1).mono fun p h => by
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact (hlim p h).elim .inl fun h => .inr (.inr h)
  -- a byte of the world off the leaf is kept
  have hoff : ∀ p, InRegions (formBlocks (some T) ++ xs) p → ¬InRange a 544 p →
      ¬(InRange a 544 p ∨ scratchRet m0 S p ∨ LenByte m0 p) := fun p hw hna h => by
    rcases h with h | h | ⟨j, -, hj2, rfl⟩
    · exact hna h
    · exact (world_byte hpre hS hk0 hW (.inr hw)).2.2 h
    · exact world_not_self hpre hS hW hw (Clone.inRange_add hj2)
  -- `self`'s length, one more
  obtain ⟨-, -, ⟨H0, -, -, hlen0, -, hTe⟩, hso, -⟩ := id hW
  have hlen1 : UsizeAt st.data.dmem (off (reg m0 .rdi) 16) (fk f g kk).terms.length :=
    usizeAt_congr hs0 hlen0 fun t ht h => by
      rw [off, addr_add] at h
      rcases h with h | h
      · rw [inRange_iff hnwa, toNat_add_ofNat _ _ (by omega)] at h; omega
      · exact (world_byte hpre hS hk0 hW (.inl (Clone.inRange_add (show 16 + t < 24 by omega)))).2.2 h
  have hL1 := world_len_lt hpre hW
  have hlenN : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) ((fk f g kk).terms.length + 1) := by
    have hld : (lw.envAt k g' st.data).load 5 16 8 = BitVec.ofNat 64 (fk f g kk).terms.length :=
      load_usize (by rw [Env.base_eq hb5]; exact hlen1)
    have := usize_wrote hm hb5 (o := 16) (by omega) (v := .bin .add .W64 (.load 5 16 8) (.lit 1)) (by decide +kernel)
    have e : (Sym.bin .add .W64 (.load 5 16 8) (.lit 1)).eval (lw.envAt k g' st.data) =
        BitVec.ofNat 64 ((fk f g kk).terms.length + 1) := by
      show BinOp.apply .add .W64 ((lw.envAt k g' st.data).load 5 16 8) (BitVec.ofNat 64 1) = _
      rw [hld, add_eq, BitVec.ofNat_add]
    rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1] at this
  -- the key's slot: its header, its value zero
  have hslot : g' 59 = off a (8 + 24 * i) := by rw [h59, ha30]
  have hcap : m.length < 2 ^ 63 := Nat.lt_of_le_of_lt hG.2.2.2.1.1.1.2.2.2.1 hG.2.2.2.1.1.1.2.2.2.2.1
  have hxs1 : m.length ≠ 0 → xs = [(g' 28, 8 * m.length)] := fun h0 => by
    rw [hCl.2.2.1]; simp [Buf.block, h0]
  have hp0 : g' 28 ≠ 0 := by
    by_cases hm0 : m.length = 0
    · rw [hCl.2.2.2.1 (List.eq_nil_of_length_eq_zero hm0)]; decide
    · obtain ⟨r, hr⟩ := swapLive_spare hW.2.2.2.2.1
      rw [hxs1 hm0] at hr
      exact (hW.1.1.2.1.2.2 _ (hr.mem_iff.mpr List.mem_cons_self)).2.2.1
  have hcw : ∀ j (hj : j < m.length), UsizeAt st'.data.dmem (off (g' 28) (8 * j)) m[j] := fun j hj => by
    have hx : (g' 28, 8 * m.length) ∈ xs := by rw [hxs1 (by omega)]; exact List.mem_cons_self
    refine usizeAt_congr hs (hCl.2.1 j hj) fun t ht => ?_
    rw [off, addr_add]
    have hin : InRange (g' 28) (8 * m.length) (g' 28 + BitVec.ofNat 64 (8 * j + t)) := Clone.inRange_add (by omega)
    refine hoff _ ⟨_, List.mem_append_right _ hx, hin⟩ fun ha => ?_
    exact (spare_byte hpre hS hW hSp hx hin).2.2 ⟨_, hblkT, ha⟩
  have hw0 := usize_wrote hm hb6 (o := 0) (by omega) (v := .var 29) (by decide +kernel)
  have hw8 := usize_wrote hm hb6 (o := 8) (by omega) (v := .var 28) (by decide +kernel)
  have hw16 := usize_wrote hm hb6 (o := 16) (by omega) (v := .var 29) (by decide +kernel)
  rw [hslot, off_add] at hw0 hw8 hw16
  have hkey : KeyAt st'.data.dmem a i kv := by
    refine ⟨⟨?_, ?_, ?_, le_refl _, hcap, hp0, hCl.2.2.2.2⟩, hcw⟩
    · have := hw0; rw [Nat.add_zero] at this; show UsizeAt _ _ m.length; rw [← hCl.1]; exact this
    · rw [off_add]; exact hw8
    · rw [off_add]; show UsizeAt _ _ m.length; rw [← hCl.1]; exact hw16
  have hval : ValAt st'.data.dmem a i kv := by
    refine esAt_of_limbs (by unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
    have hz : ∀ j : Fin 3, ∀ t < 8, findWrite 6 (264 + 8 * j.val + t) wLw.S0.mem = some (.lit 0, t) := by
      decide +kernel
    have := usize_wrote hm hb6 (o := 264 + 8 * j.val) (by omega) (v := .lit 0) (hz j)
    rw [hslot, off_add, off, show 8 + 24 * i + (264 + 8 * j.val) = 272 + 24 * i + 8 * j.val by omega,
      ← addr_add] at this
    have h0 : ∀ j : Fin 3, ((0 : E).limb j).lane.toNat = 0 := by decide
    rw [h0 j]
    exact this
  -- the leaf's keys at their slots, its length and parent link
  have hgap' : Gap st'.data.dmem a ks i true true := gap_frame hgap hs1 fun j hj => by
    have hsj : slot true i j ≠ i ∧ slot true i j ≤ 10 := by
      by_cases h : i ≤ j
      · rw [slot_true h]; omega
      · rw [slot_true' (by omega)]; omega
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun u hu hin => ?_⟩
    · rw [off, addr_add]; exact hnl _ (by omega) (by omega) (by omega) (by omega)
    · rw [off, addr_add]
      refine hnl _ (by omega) ?_ (by omega) (by omega)
      rcases Nat.lt_or_ge (slot true i j) i with h | h
      · omega
      · have : slot true i j ≥ i + 1 := by omega
        omega
    · have hb := leaf_bufs hpre hW hAr.1 hPS.ok hn (p := ks[j].1.ptr + BitVec.ofNat 64 u) ⟨j, hj, Clone.inRange_add hu⟩
      rcases hlim _ hin with h | ⟨o, -, ho, he⟩
      · exact hb.1 h
      · exact world_not_self hpre hS hW hb.2 (he ▸ Clone.inRange_add ho)
  have hpar' : ParAt st'.data.dmem a (parOf cx) :=
    parAt_congr hpar hs1 (fun t ht => hnl t (by omega) (by omega) (by omega) (by omega))
      fun t ht => by rw [off, addr_add]; exact hnl _ (by omega) (by omega) (by omega) (by omega)
  have hlenw : WordAt st'.data.dmem (off a 538) 2 (ks.length + 1) := by
    have h40' : g' 40 = BitVec.ofNat 64 ks.length :=
      BitVec.eq_of_toNat_eq (by rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have e : (Sym.un .trunc .W16 (.bin .add .W32 (.var 40) (.lit 1))).eval (lw.envAt k g' st.data) =
        BitVec.ofNat 64 (ks.length + 1) := by
      show UnOp.apply .trunc .W16 (BinOp.apply .add .W32 (g' 40) (BitVec.ofNat 64 1)) = _
      rw [h40']
      exact trunc_succ _ hl
    rw [show off a 538 = g' 60 by rw [h60, ha30]]
    simpa [off] using word16_wrote_sym hm hb7 (o := 0) (by omega) (by omega) e (by decide +kernel)
  have hn' : NodeAt st'.data.dmem 0 (parOf cx) (newLeaf a ks i kv) :=
    nodeAt_leaf_of (by rw [List.length_insertIdx_of_le_length hil]; omega)
      (by rw [List.length_insertIdx_of_le_length hil]; exact hlenw) hpar' (gap_insert hil hgap' hkey hval)
  -- the tree with the new leaf
  have hT : TermsSorted T.entries := by rw [hTe]; exact hso
  have hent : ∀ x : E, (plug cx (newLeaf a ks i (⟨m.length, g' 28⟩, m, 0 + x))).entries = entryAdd T.entries m x :=
    fun x => by rw [← hfi]; exact newLeaf_entries hAr hT hfk _ x
  have hent0 : (plug cx (newLeaf a ks i kv)).entries = entryAdd T.entries m 0 := by
    have := hent 0; rwa [zero_add] at this
  have hlenT : (plug cx (newLeaf a ks i kv)).entries.length = (fk f g kk).terms.length + 1 := by
    rw [plug_len_succ cx hPS.ok (newLeaf_len a ks hil kv), hAr.1, hTe]
  have hbl : ((newLeaf a ks i kv).blocks ++ []).Perm ((Node.mk a ks []).blocks ++ xs) := by
    rw [List.append_nil, newLeaf, Clone.blocks_mk, Clone.blocks_mk, hCl.2.2.1]
    simp only [List.map_nil, List.flatten_nil, List.append_nil, List.cons_append]
    exact ((flatMap_insertIdx_perm _ hil kv).trans List.perm_append_comm).cons _
  have hW' := world_plug hpre hS hk0 hW hAr.1 hPS.ok (h := 0)
    (by rw [show 0 + cx.length = H by omega]; exact hH) (hk.trans hk1) ((df_leaf hm).trans hdf) hs
    (fun p hp => by
      rcases hp with h | h | h
      · exact .inl ⟨_, by rw [Clone.blocks_mk]; exact List.mem_cons_self, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h))
    hn' rfl hbl (fc' := ⟨(plug cx (newLeaf a ks i kv)).entries⟩) rfl
    (show TermsSorted _ by rw [hent0]; exact entryAdd_sorted _ _ _ hT) (by rw [hlenT]; exact hlenN)
    (by show _ ≤ (plug cx (newLeaf a ks i kv)).entries.length; omega)
    (occupied_plug_congr hPS.ok (n := .mk a ks []) (n' := newLeaf a ks i kv) (by rw [newLeaf]; rfl)
      (by rw [newLeaf]; simp only [Node.keys]; rw [List.length_insertIdx_of_le_length hil]; omega))
  -- the key's entry, at the edge
  have hlt : i < (ks.insertIdx i kv).length := by rw [List.length_insertIdx_of_le_length hil]; omega
  have hx : (ks.insertIdx i kv)[i] = kv := List.getElem_insertIdx_self hlt
  have hP : PV rt σ0 m0 f g tf tg g' st'.data := by
    refine ⟨t, h, kk, c, _, cx, newLeaf a ks i kv, kb, m, σ, _, hG, hW', rfl, rfl, by rw [ha30]; rfl,
      ⟨0, hPS, shape_of_nodeAt hn'⟩, hlt, by show (ks.insertIdx i kv)[i].2.1 = m; rw [hx], ?_⟩
    show (plug cx (Node.mk a ((ks.insertIdx i kv).set i ((ks.insertIdx i kv)[i].1, m,
      (ks.insertIdx i kv)[i].2.2 + 1 * c)) [])).entries = _
    simp only [hx]
    rw [set_insertIdx ks i kv _ hil, hkv]
    rw [show ((⟨m.length, g' 28⟩, m, 0 + 1 * c) : KV) = (⟨m.length, g' 28⟩, m, 0 + 1 * c) from rfl]
    exact (hent (1 * c)).trans (by rw [hTe, fk_succ f g hG.2.2.1])
  refine At2.nextOut hA hm hpc (B := v) (σ := []) (p := 6) (lim := limLw) (by decide +kernel)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq) ?_ hP
  -- the bytes written: `self`'s and the frame's, or the leaf's, outer memory or the heap part
  have hsplit : ∀ q ∈ lw.dirty ++ limLw, (q.1 = 6 ∧ q.2.2 ≤ 288) ∨ (q.1 = 7 ∧ q.2.2 ≤ 2) ∨
      q ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)) := by decide +kernel
  rintro p (⟨q, hq, b, sz, hb, h1, h2⟩ | h)
  · rcases hsplit q hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩ | hq'
    · rw [h6, hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hin : InRegions (formBlocks (some T) ++ xs) p :=
        ⟨_, List.mem_append_left _ hblkT, (inRange_iff hnwa).mpr ⟨by omega, by omega⟩⟩
      exact (world_out hW hin).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
    · rw [h7, hb7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hin : InRegions (formBlocks (some T) ++ xs) p :=
        ⟨_, List.mem_append_left _ hblkT, (inRange_iff hnwa).mpr ⟨by omega, by omega⟩⟩
      exact (world_out hW hin).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
    · exact .inl (covered_all (σ := []) (ex := []) (fun _ _ => rfl)
        (l := [(0, 0, 368), (5, 0, 24), (5, 16, 24)]) (by decide +kernel) ⟨q, hq', b, sz, hb, h1, h2⟩)
  · exact .inr (.inl h)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
