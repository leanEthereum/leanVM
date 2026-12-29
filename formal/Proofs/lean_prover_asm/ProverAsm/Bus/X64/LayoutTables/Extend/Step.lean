module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Enter

/-!
# `spec_extend`: a step of the loop

What the loop's leaves share. The source form `i` after a leaf is as at the entry (`src_form`), its length the
load of region 2's word 16 (`src_len`). After form `i`'s clone is in its slot, a leaf goes on to form `i + 1`
(`next_head`, `24 i`, the length and the forms left stepped by `σstep`) or, the last form done, to `done`
(`next_done`); the test between them is `last_iff`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The loop's ghosts after form `i`: `24 (i + 1)`, the length plus one, the forms left minus one, the source form
and the slot `i + 1`. -/
abbrev σstep : List (Nat × Sym) :=
  [(31, .bin .add .W64 (.lit 24) (.var 31)), (33, .bin .add .W64 (.var 33) (.lit 1)),
    (34, .bin .sub .W64 (.var 34) (.lit 1)), (30, .bin .add .W64 (.var 4) (.bin .add .W64 (.lit 24) (.var 31))),
    (35, .bin .add .W64 (.var 32) (.bin .add .W64 (.lit 24) (.var 31)))]

/-- The ghosts after the last form: the length plus one. -/
abbrev σlast : List (Nat × Sym) := [(33, .bin .add .W64 (.var 33) (.lit 1))]

theorem sub_one {x : Nat} (h1 : 1 ≤ x) (hx : x < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x - 1) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have hle : BitVec.ofNat 64 1 ≤ BitVec.ofNat 64 x := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    exact h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega)]
  show x - 1 = (x - 1) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]

theorem add_one (x : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 1) :=
    by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_add]

/-- **The last form's test**: the forms left minus one is zero after form `i` of `n` exactly when `i + 1 = n`. -/
theorem last_iff [Kraken.Labels] {env : Env} {bb : Bool} {i n : Nat} (hi : i < n) (hn : n < 2 ^ 64)
    (h34 : env.vars 34 = BitVec.ofNat 64 (n - i))
    (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 34) (.lit 1)) (.lit 0)).eval env = bb) :
    bb = true ↔ i + 1 = n := by
  rw [eq_test _ 0 h]
  show BinOp.apply .sub .W64 (env.vars 34) (BitVec.ofNat 64 1) = _ ↔ _
  rw [h34, sub_one (by omega) (by omega)]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro he
    rw [show n - i - 1 = 0 by omega]

/-- One form is a slice. -/
theorem slice_one {d : DataMem} {a : BitVec 64} {f : FormRs} {t : Option Node} (hf : FormAt d a f t) :
    FormSliceAt d a [f] [t] :=
  ⟨rfl, fun j hj _ => by
    match j, hj with
    | 0, _ => rw [show off a (24 * 0) = a from BitVec.add_zero _]; exact hf⟩

/-- A `usize` at an address is one value. -/
theorem usizeAt_eq {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) : x = y := by
  have e := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at e

/-- The first `i + 1` forms: the first `i` and form `i`. -/
theorem take_succ {fs : List FormRs} {i : Nat} (hi : i < fs.length) : fs.take (i + 1) = fs.take i ++ [fs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {lim : List (Nat × Nat × Nat)} {pc ret : Nat} {w : List Write}

omit [Host] in
/-- A byte off a range is not in it. -/
theorem not_in_of_apart {a q : BitVec 64} {n m : Nat} (hap : Apart a n q m) (hna : NoWrap a n) (hnq : NoWrap q m)
    {j : Nat} (hj : j < m) : ¬InRange a n (q + BitVec.ofNat 64 j) := fun hin => by
  unfold NoWrap at hna hnq
  rw [inRange_iff hna, toNat_add_ofNat _ _ (by omega)] at hin
  unfold Apart at hap
  omega

/-- **A byte of the function's own, off the `Vec`, after a leaf** from a `Std` cut that writes the frame or born
regions: as at the entry. -/
theorem mine_leaf2 (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {c : Cut2}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) c P g st (rtRel (σX σ0 b).own)) (hc : Std c = true)
    (hd : c.dirty.all (fun q => (q.1 == 0 || q.1 == 1 || c.born.contains q.1) &&
      decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true)
    {a : BitVec 64} (ha : Mine [] (σX σ0 b) S m0 a) (hv : ¬InRange (reg m0 .rdi) 24 a) :
    st'.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨h17, -, -, -⟩ := base0 hA
  rw [← kept_mine h hC hA hc hd ha hv]
  refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, bb, sz, hb, h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hq'
  obtain ⟨h0 | hborn, hsz⟩ := hq'
  · have hb' : (c.regions g)[0]? = some (bb, sz) := by rw [← h0]; exact hb
    rw [region_get hc (by decide)] at hb'
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h17, hlo] at h1 h2
    have hsz' : q.2.2 ≤ 104 := by rw [sizeAt_of (c := c.toCut) (g := g) hb] at hsz; exact hsz
    exact ha.2.2.1 (frame_stack hC (by omega) (by omega))
  · have hlt := regions_lt (B := c.toCut) (g' := g) hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (a := a) (b := bb) (n := sz) (by omega) (by
      have := sizeAt_of (c := c.toCut) (g := g) hb; omega)
    rcases hA.born q.1 hborn bb sz hb i hi with ho | hn
    · exact ha.not_out hC ho
    · have := ha.1; rw [hn] at this; cases this

/-- **Form `i`'s length is a `usize`.** -/
theorem terms_lt (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {i : Nat} (hi : i < fs.length) :
    fs[i].terms.length < 2 ^ 64 := by
  have hsl := h.2.2.2.2.2.2.1
  have hf := hsl.2 i hi (by rw [hsl.1]; exact hi)
  cases ht : ts[i]'(by rw [hsl.1]; exact hi) with
  | none => rw [ht] at hf; rw [hf.2.2]; simp
  | some n =>
    rw [ht] at hf
    obtain ⟨_, -, -, h16, -⟩ := hf
    exact h16.1

/-- **The source form `i`'s bytes and its tree's after a leaf** from a loop cut, at `start + 24 i` (ghost 30): as
at the entry. -/
theorem src_keep (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) (loopCut pc ret w) P g st (rtRel (σX σ0 b).own))
    (hm : Match ((loopCut pc ret w).envAt k g st.data) Sy st'.data) (hw : writesWithin Sy lim = true)
    (hl : LimOk (loopCut pc ret w) lim = true) {i : Nat} (hi : i < fs.length) (hi' : i < ts.length)
    (h31 : g 31 = BitVec.ofNat 64 (24 * i)) :
    g 30 = off (reg m0 .rsi) (24 * i) ∧ Same m0.dmem st'.data.dmem (g 30) (g 30) 24 ∧
      Agree m0.dmem st'.data.dmem (formBlocks ts[i]) := by
  have hne : fs ≠ [] := by rintro rfl; simp at hi
  have e30 : g 30 = off (reg m0 .rsi) (24 * i) := by rw [(loop_bases hA).1, (base0 hA).2.2.1, h31]
  obtain ⟨hnwV, -, hblV, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  obtain ⟨hnwS, -, -, -⟩ := pre_rs h (r := (reg m0 .rsi, 24 * fs.length)) (by simp [rsP, hne])
  have hd : (loopCut pc ret w).dirty.all (fun q => (q.1 == 0 || q.1 == 1 || (loopCut pc ret w).born.contains q.1) &&
      decide (q.2.2 ≤ sizeAt (loopCut pc ret w).toCut q.1)) = true := rfl
  refine ⟨e30, fun j hj => ?_, fun a ha => ?_⟩
  · rw [e30, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mine_leaf2 h hC hA rfl hd hm hw hl (src_mine h (by omega))
      (not_in_of_apart (pre_vec_src h hne) hnwV hnwS (by omega))
  · obtain ⟨x, hx, j, hj, rfl⟩ := InRegions.cases ha
    have hx' : x ∈ ts.flatMap formBlocks := List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩
    exact mine_leaf2 h hC hA rfl hd hm hw hl (tree_mine h hx' hj)
      (not_in_of_apart (hblV x (List.mem_append_right _ hx')) hnwV
        (pre_blk h (List.mem_append_right _ hx')).2.2.1 hj)

/-- **The source form `i` after a leaf** from a loop cut: at `start + 24 i` (ghost 30), as at the entry. -/
theorem src_form (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) (loopCut pc ret w) P g st (rtRel (σX σ0 b).own))
    (hm : Match ((loopCut pc ret w).envAt k g st.data) Sy st'.data) (hw : writesWithin Sy lim = true)
    (hl : LimOk (loopCut pc ret w) lim = true) {i : Nat} (hi : i < fs.length) (h31 : g 31 = BitVec.ofNat 64 (24 * i)) :
    g 30 = off (reg m0 .rsi) (24 * i) ∧ ∃ hi' : i < ts.length, FormAt st'.data.dmem (g 30) fs[i] ts[i] := by
  have hsl := h.2.2.2.2.2.2.1
  have hi' : i < ts.length := by rw [hsl.1]; exact hi
  obtain ⟨e30, hsame, hag⟩ := src_keep h hC hA hm hw hl hi hi' h31
  refine ⟨e30, hi', ?_⟩
  have hf := hsl.2 i hi hi'
  rw [← e30] at hf
  exact hf.move hsame hag

/-- **Form `i`'s length**: region 2's word 16 at a loop cut. -/
theorem src_len (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) (loopCut pc ret w) P g st (rtRel (σX σ0 b).own))
    {i : Nat} (hi : i < fs.length) (h31 : g 31 = BitVec.ofNat 64 (24 * i)) :
    ((loopCut pc ret w).envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 fs[i].terms.length := by
  obtain ⟨e30, hi', hf⟩ := src_form (Sy := (loopCut pc ret w).S) (st' := st) (lim := []) h hC hA hA.m rfl rfl hi h31
  obtain ⟨x, y, -, h16⟩ := Counted.formAt_ends hf
  have hb : ((loopCut pc ret w).envAt k g st.data).base 2 = g 30 := Env.base_eq (n := 24) rfl
  have hy : y = fs[i].terms.length := by
    cases ht : ts[i] with
    | none =>
      rw [ht] at hf
      obtain ⟨-, h16', he⟩ := hf
      rw [he]
      exact usizeAt_eq h16 h16'
    | some n =>
      rw [ht] at hf
      obtain ⟨-, -, -, h16', -⟩ := hf
      exact usizeAt_eq h16 h16'
  rw [load_word (by rw [hb]; exact Counted.usize_mapped h16), hb, ← hy]
  exact word_of_usizeAt h16

/-- **A loop cut's aliases**: the source form at `start + 24 i`, the slot at `ptr + 24 l + 24 i`. -/
theorem loop_aliases {g' : Nat → BitVec 64} {d : MachineData} (h30 : g' 30 = g' 4 + g' 31)
    (h35 : g' 35 = g' 32 + g' 31) :
    ∀ q ∈ (loopCut pc ret w).aliases, q.1.eval ((loopCut pc ret w).envAt k g' d) =
      ((loopCut pc ret w).envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [loopCut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq (b := g' 30) (n := 24) rfl]
    simp only [srcAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact h30.symm
  · rw [Env.base_eq (b := g' 35) (n := 24) rfl]
    simp only [dstAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact h35.symm

/-- A range of a loop cut's leaf covered by `B`'s dirty ranges, or on the slot (region 3), within it. -/
def SlotOr (σ : List (Nat × Sym)) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 3 && decide (q.2.2 ≤ 24)) || covered σ [] A B q

/-- **A loop cut's ranges at the next cut**: covered by its dirty ranges, or the slot's bytes, the heap's (in the
buffer). -/
theorem cov_slot {B : Cut2} {σ : List (Nat × Sym)} {g' : Nat → BitVec 64} {d d' : MachineData}
    {L : List (Nat × Nat × Nat)} (hc : L.all (SlotOr σ (loopCut pc ret w) B) = true)
    (h3 : ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j))
    (hv : GOk σ [] ((loopCut pc ret w).envAt k g d) g') :
    ∀ a, InLim ((loopCut pc ret w).envAt k g d) L a ∨ Hp (σX σ0 b) m0 g a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hp (σX σ0 b) m0 g' a := by
  rintro a (⟨q, hq, bb, sz, hb, h1, h2⟩ | hH)
  · have hq' := List.all_eq_true.mp hc q hq
    simp only [SlotOr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rcases hq' with ⟨h3q, hle⟩ | hcv
    · rw [h3q] at hb
      have hb' : some (g 35, 24) = some (bb, sz) := hb
      cases hb'
      obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 35) (a := a) (n := 24) (by omega) (by omega)
      exact .inr (h3 j hj)
    · exact .inl (covered_spec hv hcv ⟨q, List.mem_singleton_self _, bb, sz, hb, h1, h2⟩)
  · exact .inr hH

/-- **On to form `i + 1`**: after form `i`'s clone is in its slot, a leaf from a loop cut to `head` under
`σstep`. -/
theorem next_head (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) (loopCut pc ret w) P g st (rtRel (σX σ0 b).own))
    (hm : Match ((loopCut pc ret w).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + head.i))
    (hok : edgeOk2 σstep (loopCut pc ret w) head 2 Sy lim = true)
    (hcov : ((loopCut pc ret w).dirty ++ lim).all (SlotOr σstep (loopCut pc ret w) head) = true)
    (h3 : ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j))
    {i : Nat} (hi1 : i + 1 < fs.length) (h31 : g 31 = BitVec.ofNat 64 (24 * i))
    (h33 : g 33 = BitVec.ofNat 64 (l + i)) (h34 : g 34 = BitVec.ofNat 64 (fs.length - i)) {b' : Buf}
    {ts' : List (Option Node)} (h32 : g 32 = off b'.ptr (24 * l)) (hH : Heap rt σ0 b l fs m0 b' ts' st'.data)
    (hsl : FormSliceAt st'.data.dmem (off b'.ptr (24 * l)) (fs.take (i + 1)) ts') (hth : TreeHts m0 ts')
    (hdf : st'.data.df = false) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 (i + 1))
      (gOf σstep ((loopCut pc ret w).envAt k g st.data)) st' (rtRel (σX σ0 b).own) := by
  have hn := len_lt h
  refine to_head h hC hA hm hpc hok rfl rfl rfl (e31 := .bin .add .W64 (.lit 24) (.var 31)) (e32 := .var 32)
    rfl rfl rfl rfl
    (cov_slot hcov h3 fun _ _ => rfl)
    ⟨hdf, hi1, ?_, ?_, ?_, b', ts', h32, hH, hsl, hth⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 31) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [h31, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  · show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _
    rw [h33, add_one, Nat.add_assoc]
  · show BinOp.apply .sub .W64 (g 34) (BitVec.ofNat 64 1) = _
    rw [h34, sub_one (by omega) (by omega), Nat.sub_sub]

/-- **The last form done**: after form `i = n - 1`'s clone is in its slot, a leaf from a loop cut to `done`. -/
theorem next_done (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) (loopCut pc ret w) P g st
    (rtRel (σX σ0 b).own))
    (hm : Match ((loopCut pc ret w).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + done.i))
    (hok : edgeOk2 σlast (loopCut pc ret w) done 2 Sy lim = true)
    (hcov : ((loopCut pc ret w).dirty ++ lim).all (SlotOr σlast (loopCut pc ret w) done) = true)
    (h3 : ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j))
    {i : Nat} (hlast : i + 1 = fs.length) (h33 : g 33 = BitVec.ofNat 64 (l + i)) {b' : Buf}
    {ts' : List (Option Node)} (hH : Heap rt σ0 b l fs m0 b' ts' st'.data)
    (hsl : FormSliceAt st'.data.dmem (off b'.ptr (24 * l)) (fs.take (i + 1)) ts') (hth : TreeHts m0 ts')
    (hdf : st'.data.df = false) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0)
      (gOf σlast ((loopCut pc ret w).envAt k g st.data)) st' (rtRel (σX σ0 b).own) := by
  rw [hlast, List.take_length] at hsl
  refine hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (cov_slot hcov h3 fun _ _ => rfl)
    ⟨hdf, ?_, b', ts', hH, hsl, hth⟩
  show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _
  rw [h33, add_one, Nat.add_assoc, hlast]

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
