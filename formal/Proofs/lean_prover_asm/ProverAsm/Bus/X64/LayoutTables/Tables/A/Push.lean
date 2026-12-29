module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Vec

/-!
# `tables`' phase A: a push into the columns' buffer, and `memcpy`

From `aN 0` on, the columns' `Vec<String>` is a record (`ARecs.vec`): its buffer is region 53 of the cuts (the
ghost 104, 137 `String`s), its capacity and pointer the frame's 1176 and 1184 (`cols_of`). A push is a leaf that
writes the next slot (`a_push`): the slot `n` then holds `keccakColumnsRs`' name `n`, in a buffer of a block the
code was filling (a name's copy) or of a pending `String` (a name `format!` returned, `"cnt_bc"`). `a_memcpy` is the
call of `memcpy` that fills a name's block from read-only data.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The records while the columns' `Vec` holds `n` names, the `String`s `ps` pending on the frame. -/
abbrev rA (n : Nat) (ps : List (Nat × String)) : ARecs := { vec := true, n := n, pend := ps }

/-- `"cnt_bc"`'s pending `String`, at the frame's 432 until the last push. -/
abbrev cbP : List (Nat × String) := [(432, "cnt_bc")]

theorem rA_recs (n : Nat) (ps : List (Nat × String)) :
    (rA n ps).recs = [(1176, 8), (1184, 8)] ++ ps.map fun q => (q.1, 24) := by
  simp [ARecs.recs]

theorem rA_blocks (n : Nat) (ps : List (Nat × String)) (s : AShape) :
    s.blocks (rA n ps) = s.cols.block 24 ++ s.names.flatMap (·.block 1) ++ s.pend.flatMap (·.block 1) := by
  simp [AShape.blocks]

/-- **A split `Vec<String>` across pushes**: its header and its first `cs.length` slots kept, its names' blocks too,
the next slots `String`s holding `xs`. -/
theorem ColumnsSplitAt.pushN {d d' : DataMem} {ac ap : BitVec 64} {cs : List String} {b : Buf} {names : List Buf}
    (h : ColumnsSplitAt d ac ap cs b names) (hc : Same d d' ac ac 8) (hp : Same d d' ap ap 8)
    {xs : List String} (hlt : cs.length + xs.length ≤ b.cap)
    (hold : ∀ i < cs.length, Same d d' (off b.ptr (24 * i)) (off b.ptr (24 * i)) 24)
    (hblk : Agree d d' (names.flatMap (·.block 1))) {nbs : List Buf} (hl : nbs.length = xs.length)
    (hnew : ∀ i (h : i < xs.length) (h' : i < nbs.length), StringAt d'
        (off b.ptr (24 * (cs.length + i))) nbs[i] xs[i]) :
    ColumnsSplitAt d' ac ap (cs ++ xs) b (names ++ nbs) := by
  obtain ⟨⟨h0, h8, -, hcap, hnz, hal⟩, hnl, hn⟩ := h
  refine ⟨⟨UsizeAt.move h0 hc, UsizeAt.move h8 hp, by simp; omega, hcap, hnz, hal⟩, by simp [hnl, hl],
    fun i hi hi' => ?_⟩
  simp only [List.length_append] at hi hi'
  rcases Nat.lt_or_ge i cs.length with hlt' | hge
  · rw [List.getElem_append_left hlt', List.getElem_append_left (by omega)]
    exact (hn i hlt' (by omega)).move (hold i hlt')
      (hblk.mono fun r hr => List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hr⟩)
  · rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
    have := hnew (i - cs.length) (by omega) (by omega)
    simp only [show cs.length + (i - cs.length) = i by omega] at this
    simpa [hnl] using this

/-- `keccakColumnsRs`' first `n + 1` names. -/
theorem take_succ_cols {n : Nat} (hn : n < keccakColumnsRs.length) :
    keccakColumnsRs.take (n + 1) = keccakColumnsRs.take n ++ [keccakColumnsRs.getD n ""] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn]
  simp [List.getD_eq_getElem?_getD, hn]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The columns' buffer at a cut**: its capacity (137) at the frame's 1176 and its pointer (region 53, the ghost
104) at 1184 are words of the cut, so the record's buffer, in a memory `d` that keeps those words, is the ghost
104's block. -/
theorem cols_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true)
    (h53 : (c.envAt k g st.data).regions[53]? = some (g 104, 3288))
    (hw1 : (⟨0, 1176, 8, .lit 137⟩ : Write) ∈ c.words) (hw2 : (⟨0, 1184, 8, .ptr 53 0⟩ : Write) ∈ c.words)
    {d : DataMem} (hs1 : Same st.data.dmem d (off (fr0 m0) 1176) (off (fr0 m0) 1176) 8)
    (hs2 : Same st.data.dmem d (off (fr0 m0) 1184) (off (fr0 m0) 1184) 8)
    {r : ARecs} (hv : r.vec = true) {s : AShape} (hat : AAt r d (fr0 m0) s) :
    s.cols = ⟨137, g 104⟩ := by
  set E0 := c.envAt k g st.data
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hc
  have hcs := (hat.1 hv).1
  have u1 := usizeAt_of_bytes (d := st.data.dmem) (a := E0.base 0 + BitVec.ofNat 64 1176)
    (x := (Sym.lit 137).eval E0) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.m.known _ hw1 i hi
  have u2 := usizeAt_of_bytes (d := st.data.dmem) (a := E0.base 0 + BitVec.ofNat 64 1184)
    (x := (Sym.ptr 53 0).eval E0) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.m.known _ hw2 i hi
  have e2 : (Sym.ptr 53 0).eval E0 = g 104 := by
    show E0.base 53 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h53]
    exact BitVec.add_zero _
  rw [Env.base_eq hb0] at u1 u2
  rw [e2] at u2
  replace u1 := UsizeAt.move u1 hs1
  replace u2 := UsizeAt.move u2 hs2
  have hcap : s.cols.cap = 137 := (UsizeAt.unique hcs.1 u1).trans rfl
  have hptr : s.cols.ptr = g 104 := BitVec.eq_of_toNat_eq (UsizeAt.unique hcs.2.1 u2)
  rcases hs : s.cols with ⟨cap, ptr⟩
  rw [hs] at hcap hptr
  simp only at hcap hptr
  rw [hcap, hptr]

/-- The columns' header words, which a leaf that keeps the records leaves alone. -/
theorem cols_same {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {n : Nat} {ps : List (Nat × String)}
    (hun : ((rA n ps).recs.all fun q => untouched Sy 0 q.1 q.2) = true) :
    Same st.data.dmem d1.dmem (off (fr0 m0) 1176) (off (fr0 m0) 1176) 8 ∧
      Same st.data.dmem d1.dmem (off (fr0 m0) 1184) (off (fr0 m0) 1184) 8 :=
  ⟨untouched_same hm (frame_region hA hc) (by omega) (List.all_eq_true.mp hun (1176, 8) (by simp [ARecs.recs])),
    untouched_same hm (frame_region hA hc) (by omega) (List.all_eq_true.mp hun (1184, 8) (by simp [ARecs.recs]))⟩

omit [Host] in
/-- A cut of 54 regions has no region 54. -/
theorem no54 {c : Cut2} (h : c.rs.length ≤ 54) {g : Nat → BitVec 64} {pad : List (BitVec 64 × Nat)} :
    ∀ b sz, (c.regions g)[54]? = some (b, sz) → (b, sz) ∈ pad := fun b sz hb => by
  rw [Cut.regions_get, List.getElem?_eq_none h] at hb
  cases hb

omit [Host] in
/-- **A cut's born regions in the blocks**: region 6 (empty), the columns' buffer (region 53) and region 54, a
block the code is filling. -/
theorem born53 {c : Cut2} (hb : ∀ j ∈ c.born, j = 6 ∨ j = 53 ∨ j = 54) (hr : c.rs.take 10 = rsGb false)
    (h53 : c.rs[53]? = some (104, 3288)) {g : Nat → BitVec 64} {r : ARecs} (hv : r.vec = true) {s : AShape}
    (hs : s.cols = ⟨137, g 104⟩) {pad : List (BitVec 64 × Nat)}
    (h54 : ∀ b sz, (c.regions g)[54]? = some (b, sz) → (b, sz) ∈ pad) :
    ∀ j ∈ c.born, ∀ b sz, (c.regions g)[j]? = some (b, sz) → ∀ i < sz,
      InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i) := by
  intro j hj b sz hb' i hi
  rcases hb j hj with rfl | rfl | rfl
  rotate_left 2
  · exact ⟨(b, sz), List.mem_append_left _ (h54 b sz hb'), inRange_add hi⟩
  · rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr] at hb'
    simp [rsGb, rbSize] at hb'
    omega
  · rw [Cut.regions_get, h53] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨(g 104, 3288), ?_, inRange_add hi⟩
    simp [AShape.blocks, hv, hs, Buf.block]

/-! ## A push -/

/-- **A push of names `xs` from slot `n`** into the columns' buffer (region 53 of `c`, the ghost 104): a leaf that
writes the frame and the slots, leaving the records' frame words alone. The records after are the columns with
`n + xs.length` names and the first `m` pending `String`s; `hnew` gives the slots' `String`s and their buffers
`nbs`, from the blocks the leaf did not write, and the blocks before and after. -/
theorem a_pushN (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2} {r : ARecs}
    {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    {P0 : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k S σ0 m0 c P0 g st)
    (hF : AFacts rt σ0 m0 r pad g st.data) (hc : Std0 c = true)
    (h53 : (c.envAt k g st.data).regions[53]? = some (g 104, 3288))
    (hcol : ∀ s, AAt r st.data.dmem (fr0 m0) s → s.cols = ⟨137, g 104⟩) (hv : r.vec = true) {n m : Nat}
    {xs : List String} (hn : r.n = n) (hn1 : n + xs.length ≤ 137)
    (hxs : keccakColumnsRs.take (n + xs.length) = keccakColumnsRs.take n ++ xs) {Sy : SState} {d1 : MachineData}
        (hm : Match (c.envAt k g st.data) Sy d1)
    (hw : writesWithin Sy [(0, 0, 2064), (53, 24 * n, 24 * n + 24 * xs.length)] = true)
    (hun : ((rA (n + xs.length) (r.pend.take m)).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ (rA (n + xs.length) (r.pend.take m)).recs, q.1 + q.2 ≤ 2072)
    (hnew : ∀ s, AAt r st.data.dmem (fr0 m0) s →
      Agree st.data.dmem d1.dmem (pad ++ s.names.flatMap (·.block 1) ++ s.pend.flatMap (·.block 1)) →
      ∃ nbs : List Buf, nbs.length = xs.length ∧ (∀ i (h : i < xs.length) (h' : i < nbs.length),
        StringAt d1.dmem (off (g 104) (24 * (n + i))) nbs[i] xs[i]) ∧
        (pad ++ s.blocks r).Perm (pad' ++ AShape.blocks (rA (n + xs.length) (r.pend.take m))
          ⟨s.cols, s.names ++ nbs, s.pend.take m⟩)) :
    AFacts rt σ0 m0 (rA (n + xs.length) (r.pend.take m)) pad' g d1 := by
  have hA' := hA.reP (P' := fun g d => AFacts rt σ0 m0 r pad g d ∧ True) ⟨hF, trivial⟩
  have hb0 : (c.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hc
  have hnw53 : NoWrap (g 104) 3288 := hA.wf.noWrap 53 _ _ h53
  -- a byte of the leaf's slot range: in the columns' block
  have hslot : ∀ {a}, InLim (c.envAt k g st.data) [(53, 24 * n, 24 * n + 24 * xs.length)] a →
      InRange (g 104) 3288 a ∧ (g 104).toNat + 24 * n ≤ a.toNat ∧ a.toNat < (g 104).toNat + 24 * n + 24 * xs.length :=
          by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hb h1 h2
    rw [h53] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    simp only at h1 h2
    exact ⟨(inRange_iff hnw53).mpr ⟨by omega, by omega⟩, h1, by omega⟩
  have hlimc : ∀ {a}, InLim (c.envAt k g st.data) [(0, 0, 2064), (53, 24 * n, 24 * n + 24 * xs.length)] a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InLim (c.envAt k g st.data)
          [(53, 24 * n, 24 * n + 24 * xs.length)] a := by
    rintro a ⟨q, hq, h⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, h⟩
    · exact .inr ⟨_, List.mem_singleton_self _, h⟩
  refine a_leaf hpre hS hA' hc hm hw (fun s hat a ha => ?_) fun σ s hrt hperm hnb hat hout => ?_
  · rcases hlimc ha with h | h
    · exact .inl h
    · refine .inr ⟨(g 104, 3288), List.mem_append_right _ ?_, (hslot h).1⟩
      simp [AShape.blocks, hv, hcol s hat, Buf.block]
  have hs := hcol s hat
  have hsb : s.blocks r = (g 104, 3288) :: (s.names.flatMap (·.block 1) ++ s.pend.flatMap (·.block 1)) := by
    simp [AShape.blocks, hv, hs, Buf.block]
  set rest := pad ++ s.names.flatMap (·.block 1) ++ s.pend.flatMap (·.block 1) with hrest
  have hperm0 : (pad ++ s.blocks r).Perm ((g 104, 3288) :: rest) := by
    rw [hsb, hrest, List.append_assoc]
    exact List.perm_middle
  have hpw : ((g 104, 3288) :: rest).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    ((hperm0.pairwise_iff fun {a b} h => by unfold Apart at h ⊢; omega).mp (live_pairwise hrt hperm))
  have hnwL : ∀ x ∈ (g 104, 3288) :: rest, NoWrap x.1 x.2 := fun x hx => (hnb x (hperm0.mem_iff.mpr hx)).2.1
  have hnbr : ∀ x ∈ rest, NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx =>
    hnb x (hperm0.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  have hnb53 : NewBlk σ0 m0 σ st.data (g 104) 3288 := hnb _ (hperm0.mem_iff.mpr List.mem_cons_self)
  -- the blocks the leaf does not write
  have hag : Agree st.data.dmem d1.dmem rest := fun p hp => hout p fun h => by
    rcases hlimc h with h | h
    · exact (newBlk_byte (S := S) hnbr hp).2.2.1 (frame_write hpre hS hA hc h).1
    · exact not_in_rest hpw hnwL (hslot h).1 hp
  obtain ⟨nbs, hnl', hstr, hpm⟩ := hnew s hat hag
  -- the slots before `n`
  have hold : ∀ i < n, Same st.data.dmem d1.dmem (off (g 104) (24 * i)) (off (g 104) (24 * i)) 24 :=
    fun i hi t ht => hout _ fun h => by
      have hin : (24 * i + t) < 3288 := by omega
      have hp : off (g 104) (24 * i) + BitVec.ofNat 64 t = g 104 + BitVec.ofNat 64 (24 * i + t) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hp] at h
      rcases hlimc h with h | h
      · exact NewBlk.not_mine (S := S) hnb53 hin (frame_write hpre hS hA hc h).1
      · have := (hslot h).2
        rw [toNat_add_ofNat _ _ (by unfold NoWrap at hnw53; omega)] at this
        omega
  -- the records' frame words
  have hfr : ∀ q ∈ (rA (n + xs.length) (r.pend.take m)).recs, Same st.data.dmem d1.dmem (off (fr0 m0) q.1)
      (off (fr0 m0) q.1) q.2 := fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)
  have h1176 := hfr (1176, 8) (by simp [ARecs.recs])
  have h1184 := hfr (1184, 8) (by simp [ARecs.recs])
  obtain ⟨hcs, hpl, hps, -⟩ := hat
  have hcs := hcs hv
  rw [hn, hs] at hcs
  have hlen : (keccakColumnsRs.take n).length = n := by
    rw [List.length_take, keccakColumnsRs_length]; omega
  have hcs' := ColumnsSplitAt.pushN hcs h1176 h1184 (by rw [hlen]; exact hn1) (by rw [hlen]; exact hold)
    (hag.mono fun x hx => by simp only [hrest, List.mem_append]; tauto) hnl' (by rw [hlen]; exact hstr)
  rw [← hxs] at hcs'
  refine ⟨⟨s.cols, s.names ++ nbs, s.pend.take m⟩, ⟨fun _ => by rw [hs]; exact hcs', by simp [hpl], fun i h h' => ?_,
    fun q hq => by cases hq⟩, hpm⟩
  simp only [List.length_take] at h h'
  simp only [List.getElem_take]
  have hq : ((r.pend[i]'(by omega)).1, 24) ∈ (rA (n + xs.length) (r.pend.take m)).recs := by
    simp only [ARecs.recs, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨r.pend[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩)
  exact (hps i (by omega) (by omega)).move (hfr _ hq) (hag.mono fun x hx =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩))

/-- **A push of name `n`**: `a_pushN` of one name, `hnew` giving the slot's `String` and its buffer `nb`. -/
theorem a_push (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2} {r : ARecs}
    {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    {P0 : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k S σ0 m0 c P0 g st)
    (hF : AFacts rt σ0 m0 r pad g st.data) (hc : Std0 c = true)
    (h53 : (c.envAt k g st.data).regions[53]? = some (g 104, 3288))
    (hcol : ∀ s, AAt r st.data.dmem (fr0 m0) s → s.cols = ⟨137, g 104⟩) (hv : r.vec = true) {n m : Nat}
    (hn : r.n = n) (hn1 : n < 137) {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    (hw : writesWithin Sy [(0, 0, 2064), (53, 24 * n, 24 * n + 24)] = true)
    (hun : ((rA (n + 1) (r.pend.take m)).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ (rA (n + 1) (r.pend.take m)).recs, q.1 + q.2 ≤ 2072)
    (hnew : ∀ s, AAt r st.data.dmem (fr0 m0) s →
      Agree st.data.dmem d1.dmem (pad ++ s.names.flatMap (·.block 1) ++ s.pend.flatMap (·.block 1)) →
      ∃ nb, StringAt d1.dmem (off (g 104) (24 * n)) nb (keccakColumnsRs.getD n "") ∧
        (pad ++ s.blocks r).Perm (pad' ++ AShape.blocks (rA (n + 1) (r.pend.take m))
          ⟨s.cols, s.names ++ [nb], s.pend.take m⟩)) :
    AFacts rt σ0 m0 (rA (n + 1) (r.pend.take m)) pad' g d1 :=
  a_pushN (xs := [keccakColumnsRs.getD n ""]) hpre hS hA hF hc h53 hcol hv hn (by simp; omega)
    (take_succ_cols (by rw [keccakColumnsRs_length]; omega)) hm (by simpa using hw) hun hrec2 fun s hat hag => by
      obtain ⟨nb, hstr, hpm⟩ := hnew s hat hag
      exact ⟨[nb], rfl, fun i h _ => by
        obtain rfl : i = 0 := by simpa using h
        simpa using hstr, hpm⟩

/-! ## `memcpy` -/

/-- **`memcpy` into a block the code is filling**, from a cut `A` of A to `B` at the same ghosts: the block `b`
(region `rd` of `A`, one of `pad`) then holds the `len` bytes `bs` of read-only data at `src`. -/
theorem a_memcpy (hcpy : MemcpySpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs.take 10 = rsGb false) (hBr : B.rs = A.rs)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    (hd : DirtyG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {r : ARecs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i)) (hF : AFacts rt σ0 m0 r pad g st1.data)
    (hbl : ∀ s, AAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {lim : List (Nat × Nat × Nat)} (hl : LimG A lim = true) {rd len : Nat} {b : BitVec 64}
    (hrd : (A.envAt k g st.data).regions[rd]? = some (b, len)) (hbp : (b, len) ∈ pad) (hlen : 0 < len)
    (hok : callOk2 [] [] [] A B A.rs.length Sy lim [(rd, 0, len)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(rd, 0, len)]).all (coveredP [] (exOf [] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hrdi : reg st1.data .rdi = b) (hrdx : (reg st1.data .rdx).toNat = len) {src : BitVec 64}
    {bs : List UInt8} (hrsi : reg st1.data .rsi = src) (hbs : bs.length = len) (hsrc : BytesAt m0.dmem src bs)
    (hrod : ∀ i < len, Rod σ0 S m0 (src + BitVec.ofNat 64 i)) (hsnw : NoWrap src len) :
    Eventually (step1 Host.exe) (fun st2 => AtT k S σ0 m0 B
      (fun g' d => AFacts rt σ0 m0 r pad g' d ∧ BytesAt d.dmem b bs) g st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := hF
  beta_reduce at hperm hnb
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hw := callOk2_within hok
  have hsrc1 : ∀ i < len, st1.data.dmem.get? (src + BitVec.ofNat 64 i) = m0.dmem.get? (src + BitVec.ofNat 64 i) :=
    fun i hi => rod_leaf hpre hS hA hA0 hd hm hw hl _ (hrod i hi)
  have hbL : (b, len) ∈ pad ++ s.blocks r := List.mem_append_left _ hbp
  have hnew := hnb _ hbL
  have hlive : (b, len) ∈ σ.live := hperm.mem_iff.mpr (List.mem_append_left _ hbL)
  have hPc : (MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false) := by
    refine ⟨?_, rtPre_callee_stackOk_rt (pre_rt hpre) hSr hrsp1 hk0, hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨rtPre_callee_stackOk_rt (Sr := 0) (pre_rt hpre) (by omega) hrsp1 hk0, hnew.1,
      fun i hi => by rw [hsrc1 i hi]; exact (hrod i hi).1, hnew.2.1, hsnw,
      apart_of_new hlen (fun i hi => (hnew.2.2 i hi).1) hlen fun i hi => ⟨(hrod i hi).1, (hrod i hi).2.1⟩, ?_⟩
    rw [hrsp1]
    exact apart_of_new hlen (fun i hi => (hnew.2.2 i hi).1) (by decide) fun j hj =>
      ⟨(frame_mine hpre hS (j := j) (by omega)).1, (frame_mine hpre hS (j := j) (by omega)).not_own0⟩
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := A.rs.length)
    (lim := lim) (clim := [(rd, 0, len)]) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ False)
    (H' := Hp σ0 m0) (P' := fun g' d => AFacts rt σ0 m0 r pad g' d ∧ BytesAt d.dmem b bs) hok ?_)
    fun st2 h => by rwa [show gC [] [] [] (A.envAt k g st.data) st2.data = g from funext fun _ => rfl] at h
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx] at hby hsa
  have hso : SameOutside st1.data.dmem st2.data.dmem (fun a => scratch st1.data Sr a ∨ InRange b len a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hhk : HoleKept st1.data st2.data := HoleKept.of_sameOutside hso fun a h => h.elim
    (fun h => hk0.getRt (rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1).2
        (rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1).1)
    fun h => hnew.1.isSome_of_inRange h
  have hrt2 : RtOk rt σ0 m0 σ st2.data := RtOk.write hrt hso hkept hhk fun a h => h.elim
    (fun h => safe_stack hpre hrt (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1) (safe_live hrt hlive)
  have hpost : RtPost rt Sr σ σ (InRange b len) st1.data st2.data :=
    ⟨⟨hsv.1, fun p _ hp => hkept p hp⟩, hrt2.1.1, hrt2.1.2.1,
      hso.mono fun a h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h)), fun a h => .inl h,
      hrt2.1.2.2, ⟨rfl, rfl⟩⟩
  have hL : ∀ x ∈ pad ++ s.blocks r, x ∈ σ.live := fun x hx => hperm.mem_iff.mpr (List.mem_append_left _ hx)
  obtain ⟨hce, hfr, hal', hbd, hcov⟩ := g_after hpre hSr hA0 hB0 hAr (len10 hAr) (by rw [hBr, List.take_length])
    hAl hBal hBb hbn hA hk1 hrsp1 hrt (hpost.give _) hL hnb (hbl s hat) (X := fun _ => False) (fun _ h => h.elim)
    (fun _ _ _ _ _ _ h => h) (clim := [(rd, 0, len)]) (fun a h => .inl ⟨(rd, 0, len), List.mem_singleton_self _, b,
      len, hrd, by have := (inRange_iff hnew.2.1).mp h; dsimp only at this ⊢; omega,
      by have := (inRange_iff hnew.2.1).mp h; dsimp only at this ⊢; omega⟩) hcv rfl rfl
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd, hcov, ?_⟩
  show AFacts rt σ0 m0 r pad g st2.data ∧ BytesAt st2.data.dmem b bs
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hnotb : ∀ {p}, InRegions (s.blocks r) p → ¬InRange b len p := fun ⟨y, hy, hyp⟩ hbp' =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 _ hbp y hy) (hnw _ hbL) (hnw y (List.mem_append_right _ hy)) hbp' hyp
  have hat2 : AAt r st2.data.dmem (fr0 m0) s := by
    refine hat.move (fun p hp => hso p fun h => h.elim (fun h => ?_) (hnotb hp)) fun q hq i hi => hso _ fun h => ?_
    · exact (blk_safe (S := S) hpre hnb (L := pad ++ s.blocks r) (by
        obtain ⟨y, hy, hyp⟩ := hp
        exact ⟨y, List.mem_append_right _ hy, hyp⟩)).2 (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1
    · have hq2 := hrec2 q hq
      have hmine : Mine σ0 S m0 (off (fr0 m0) q.1 + BitVec.ofNat 64 i) := by
        rw [off, addr_add]
        exact frame_mine hpre hS (by omega)
      rcases h with h | h
      · exact (callee_out hpre hSr hrsp1 h).2 hmine rfl
      · obtain ⟨j, hj, he⟩ := addr_of_range (b := b) (n := len) ((inRange_iff hnew.2.1).mp h).1
          ((inRange_iff hnew.2.1).mp h).2
        exact NewBlk.not_mine hnew hj (he ▸ hmine)
  refine ⟨⟨hdf2, hP, σ, s, hrt2, hperm, fun x hx => (hnb x hx).kept hkept, hat2⟩, fun i hi => ?_⟩
  have hi' : i < len := by omega
  rw [hsd _ fun h => (blk_safe (S := S) hpre hnb ⟨_, hbL, inRange_add hi'⟩).2
    (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1]
  have := hby i (by simp [NativeRustcX64.bytesOf]; omega)
  rw [this]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hsrc1 i hi', hsrc i hi]
  rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
