module

public import ProverAsm.Commit.X64.RunLayers.Loop
public import ProverAsm.Commit.X64.RunLayers.Memcpy
public import ProverAsm.Commit.X64.RunLayers.Lanes

/-!
# What the closures of `run_layers` share: a group's last lanes through `memcpy`

A group's last lanes, fewer than a vector's, go through the frame's zeroed buffer: a leaf calls
`memcpy` to copy the input's lanes there (`ld_call`), and the code loads the buffer. `inRow`: row
`j` of group `i` where the closure reads it. `in_word_of`, `in_word0`, `in_word`: a word of the
input not yet done. `buf_word`: a word of the buffer after the copy. `At2.walkT`: a walk whose
every leaf a Boolean refutes or handles. `halfL`, `lanes_snoc`, `lanes_pad`: the half-rows loaded.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.Ntt LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- Row `j` of group `i` where the closure reads it: the source's, else the block's. -/
def inRow (s : Shape) (src : Option (BitVec 64 × Nat)) (j i : Nat) : BitVec 64 :=
  match src with
  | none => s.row j i
  | some (p, _) => s.srow p j i

/-- `wordOf` of two pointers whose bytes agree. -/
theorem wordOf_congr2 {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    wordOf d' p' n = wordOf d p n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

/-- **A word of a buffer** at `b`, after a `memcpy` of `L` bytes at `x` into it. -/
theorem buf_word {d1 d2 : DataMem} {b x : BitVec 64} {L t : Nat}
    (hbuf : ∀ i < 32, d2.get? (b + BitVec.ofNat 64 i) =
      if i < L then d1.get? (x + BitVec.ofNat 64 i) else some 0)
    (ht : 8 * t + 8 ≤ L) (ht4 : t < 4) :
    kAt d2 (b + BitVec.ofNat 64 (8 * t)) = kAt d1 (x + BitVec.ofNat 64 (8 * t)) := by
  unfold kAt
  rw [wordOf_congr2 (d := d1) (p := x + BitVec.ofNat 64 (8 * t)) fun u hu => by
    rw [addr_add, addr_add, hbuf _ (by omega)]
    simp only [show 8 * t + u < L from by omega, ↓reduceIte]]

section
variable [Host] {α : Type} {pre : Nat → α → MachineData → Prop} {tab : Label}
  {envP self blk : α → BitVec 64} {N be bP : α → Nat} {cells : α → List (BitVec 64 × BitVec 64)}
  {cellRegions offs : α → List (BitVec 64 × Nat)}
  [hL : Layout pre tab envP self blk N be bP cells cellRegions offs]
  {shape : α → Shape} {src : α → Option (BitVec 64 × Nat)} [hB : Blocks pre blk be shape src]
  {smin fsz : Nat} [hF : Frame smin fsz] {k S : Nat} {a : α} {m0 : MachineData}
include hL hB

omit [Host] hL in
/-- **A word of the input, not yet done**, lane `l ≥ c` of row `j` of group `i`, in memory whose
block is at `(i, c)` and whose source's block is as at the entry. -/
theorem in_word_of (_h : pre S a m0) {d : DataMem} {i c : Nat} (hrows : (shape a).Rows m0.dmem d i c)
    (hsrc : ∀ p len, src a = some (p, len) → ∀ x < 8 * be a,
      d.get? ((shape a).srcBlk p + BitVec.ofNat 64 x) = m0.dmem.get? ((shape a).srcBlk p + BitVec.ofNat 64 x))
    (hi : i < (shape a).q) {j l : Nat} (hj : j < (shape a).k) (hcl : c ≤ l) (hln : l < (shape a).n) :
    kAt d (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)) = (shape a).val m0.dmem i l 0 j := by
  rw [Shape.val_zero hj]
  unfold inRow
  cases hs : src a with
  | none =>
    have he := (hrows i hi l hln j hj).2 (by unfold Done; omega)
    unfold Shape.blkAt at he
    rw [Shape.row_chunk, he]
    unfold Shape.inAt
    rw [hB.blk_eq, ← hB.in_none a hs, addr_add]
    congr 2
    ring
  | some q =>
    obtain ⟨p, len⟩ := q
    dsimp only
    rw [Shape.srow_chunk]
    have hw' := Shape.word_in (s := shape a) (r := j * (shape a).q + i) (l := l) (Shape.slab_row_lt hj hi)
      hln
    rw [hB.be_eq] at hw'
    unfold Shape.inAt kAt
    rw [wordOf_congr (d := m0.dmem) fun u hu => by rw [addr_add]; exact hsrc p len hs _ (by omega),
      Shape.srcBlk, hB.in_some a hs, addr_add]
    congr 2
    ring

/-- **A word of the input, not yet done**, at a loop cut. -/
theorem in_word0 (h : pre S a m0) (hS : smin ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    {i c : Nat} (hrows : (shape a).Rows m0.dmem st.data.dmem i c) (hi : i < (shape a).q) {j l : Nat}
    (hj : j < (shape a).k) (hcl : c ≤ l) (hln : l < (shape a).n) :
    kAt st.data.dmem (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)) =
      (shape a).val m0.dmem i l 0 j :=
  in_word_of h hrows (fun _ _ hs => src_same h hS hA hd hs) hi hj hcl hln

/-- **A word of the input, not yet done**, after a leaf that writes only scratch, from a loop cut. -/
theorem in_word (h : pre S a m0) (hS : smin ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x)
    {i c : Nat} (hrows : (shape a).Rows m0.dmem st.data.dmem i c) (hi : i < (shape a).q) {j l : Nat}
    (hj : j < (shape a).k) (hcl : c ≤ l) (hln : l < (shape a).n) :
    kAt st'.data.dmem (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)) =
      (shape a).val m0.dmem i l 0 j := by
  obtain ⟨hS0, -⟩ := stack_facts h
  refine in_word_of h (rows_of_scr h hA.wf hm hw hl hrows) (fun p len hs x hx => ?_) hi hj hcl hln
  obtain ⟨hsnw, hso, -, -⟩ := src_facts h hs
  rw [← src_same h hS hA hd hs x hx]
  refine hm.sameOutside_within hA.wf hw _ fun hc => ?_
  have := hl _ hc
  rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **A load's leaf calls `memcpy`** to copy the input's lanes `l … l + r - 1` of row `j`,
`0 < r ≤ 4` and not yet done, into the frame's buffer at `bo`, to a cut `B`; the leaf writes only
scratch. `B`'s new regions, aliases and bounds given; its facts given the block as before and the
buffer's first `r` words. -/
theorem ld_call {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + fsz + 80 ≤ S) (h : pre S a m0)
    (hS : smin ≤ S) {bo : Nat} (hbo : 8 ≤ bo ∧ bo + 32 ≤ fsz) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hb : CutBase S (blk a) (8 * be a) m0 st.data) (h4 : (A.regions g)[4]? = some (fBase fsz m0, fsz))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out fsz S m0 (b + BitVec.ofNat 64 i))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B p Sy lim [(4, bo, bo + 32)] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x,
      InLim (A.envAt k g st.data) (A.dirty ++ lim ++ [(4, bo, bo + 32)]) x →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) B.dirty x ∨
        InRange (blk a) (8 * be a) x)
    (hBf : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutBlk fsz S (blk a) (8 * be a) m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2))
    {srcS len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 bo))
    (hrsi : Sy.reg .rsi = some srcS) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (bo + 8 * t + u) Sy.mem = some (.lit 0, u))
    {i c j l r : Nat} (hi : i < (shape a).q) (hj : j < (shape a).k)
    (hrows : (shape a).Rows m0.dmem st.data.dmem i c) (hcl : c ≤ l) (hr0 : 0 < r) (hr4 : r ≤ 4)
    (hlr : l + r ≤ (shape a).n)
    (hsrc : srcS.eval (A.envAt k g st.data) = inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * r))
    (hQ : ∀ d2 : MachineData, CutBase S (blk a) (8 * be a) m0 d2 →
      (shape a).Rows m0.dmem d2.dmem i c →
      (∀ t < r, kAt d2.dmem (fBase fsz m0 + BitVec.ofNat 64 (bo + 8 * t)) =
        (shape a).val m0.dmem i (l + t) 0 j) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a))
        B Q g' s) st1 := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo'⟩ := pre_parts h
  have hnwb := blk_nw h
  rw [offStack_iff hS0] at hbo'
  have hw : writesWithin Sy lim = true := writes_of_callOk2 hok
  have hin := (shape a).chunk_in (w := r) hi hj (c := l) hlr hr0
  rw [hB.be_eq] at hin
  -- the input's lanes: `8 r` bytes at `x`, mapped and off the stack
  obtain ⟨hxw, hxm, hxo⟩ :
      (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)).toNat + 8 * r ≤ 2 ^ 64 ∧
      Mapped m0.dmem (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)) (8 * r) ∧
      ((inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)).toNat + 8 * r ≤
          (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l)).toNat) := by
    unfold inRow
    cases hs : src a with
    | none =>
      dsimp only
      rw [Shape.row_chunk, hB.blk_eq]
      have he : (blk a + BitVec.ofNat 64 (8 * ((j * (shape a).q + i) * (shape a).n + l))).toNat =
          (blk a).toNat + 8 * ((j * (shape a).q + i) * (shape a).n + l) :=
        toNat_add_ofNat _ _ (by omega)
      refine ⟨by rw [he]; omega, fun u hu => by rw [addr_add]; exact hbm _ (by omega),
        by rw [he]; omega⟩
    | some q =>
      obtain ⟨p, len⟩ := q
      dsimp only
      obtain ⟨hsnw, hso, -, hsm⟩ := src_facts h hs
      rw [Shape.srow_chunk]
      have he : ((shape a).srcBlk p + BitVec.ofNat 64 (8 * ((j * (shape a).q + i) * (shape a).n + l))).toNat =
          ((shape a).srcBlk p).toNat + 8 * ((j * (shape a).q + i) * (shape a).n + l) :=
        toNat_add_ofNat _ _ (by omega)
      refine ⟨by rw [he]; omega, fun u hu => by rw [addr_add]; exact hsm _ (by omega),
        by rw [he]; omega⟩
  refine memcpy_to_buf hmc hSm h hS hbo hA hb h4 hnout hm hpc hBi hok
    (fun x hx => .inr (hlim x hx)) hcov hBf hrsp hrdi hrsi hrdx hzw (by omega) (by omega) hxw hxm hxo
    hsrc hlen fun d2 hb2 hblk2 hbuf => hQ d2 hb2 ?_ fun t ht => ?_
  · refine (rows_of_scr h hA.wf hm hw hlim hrows).frame fun x hx => ?_
    rw [hB.be_eq] at hx
    rw [hB.blk_eq]
    exact hblk2 x hx
  · have hb' : ∀ u < 32, d2.dmem.get? (fBase fsz m0 + BitVec.ofNat 64 bo + BitVec.ofNat 64 u) =
        if u < 8 * r then st1.data.dmem.get?
          (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 u) else some 0 :=
      fun u hu => by rw [addr_add]; exact hbuf u hu
    rw [← addr_add, buf_word hb' (by omega) (by omega), addr_add, ← Nat.mul_add]
    exact in_word h hS hA hd hm hw hlim hrows hi hj (by omega) (by omega)


omit [Host] hL in
/-- **A half-row loaded whole**, row `j`'s first: its ghosts the words of a region at the row's
input at lane `c`. -/
theorem lanes_whole [Kraken.Labels] (h : pre S a m0) {E : Env} {g' : Nat → BitVec 64} {b i c j r : Nat}
    (hi : i < (shape a).q) (hj : j < (shape a).k) (hrows : (shape a).Rows m0.dmem E.mem0 i c)
    (hsrc : ∀ p len, src a = some (p, len) → ∀ x < 8 * be a,
      E.mem0.get? ((shape a).srcBlk p + BitVec.ofNat 64 x) = m0.dmem.get? ((shape a).srcBlk p + BitVec.ofNat 64 x))
    (hreg : E.regions[r]? = some (inRow (shape a) (src a) j i + BitVec.ofNat 64 (8 * c), 32))
    (hv : ∀ t < 4, g' (gh b 0 j 0 t) = (Sym.load r (8 * t) 8).eval E) :
    ∀ t < 4, c + 4 * 0 + t < (shape a).n →
      kg g' (gh b 0 j 0 t) = (shape a).val m0.dmem i (c + 4 * 0 + t) 0 j := fun t ht hn => by
  show K.ofLane (UInt64.ofBitVec (g' _)) = _
  rw [hv t ht]
  show K.ofLane (UInt64.ofBitVec (E.load r (8 * t) 8)) = _
  rw [Lone.kAt_load hreg, addr_add, ← Nat.mul_add, Nat.mul_zero, Nat.add_zero]
  exact in_word_of h hrows hsrc hi hj (by omega) (by omega)

omit hB in
/-- No byte of the block is outer memory's stack part. -/
theorem blk_not_out (h : pre S a m0) (hS : smin ≤ S) {x : BitVec 64}
    (hx : InRange (blk a) (8 * be a) x) : ¬Out fsz S m0 x := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo
  rw [inRange_iff (blk_nw h)] at hx
  rw [out_iff hS0 hS]
  omega

/-- No byte of the source's block is outer memory's stack part. -/
theorem src_not_out (h : pre S a m0) (hS : smin ≤ S) {p : BitVec 64} {len : Nat}
    (hs : src a = some (p, len)) {x : BitVec 64} (hx : InRange ((shape a).srcBlk p) (8 * be a) x) :
    ¬Out fsz S m0 x := by
  have := hF.ok
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hsnw, hso, -, -⟩ := src_facts h hs
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [inRange_iff hsnw] at hx
  rw [out_iff hS0 hS]
  omega

/-- A byte of row `j`'s chunk of `8w` bytes at lane `c` is in the block. -/
theorem chunk_blk (h : pre S a m0) {i c j w : Nat} (hi : i < (shape a).q) (hj : j < (shape a).k)
    (hc : c + w ≤ (shape a).n) (hw : 0 < w) {u : Nat} (hu : u < 8 * w) :
    InRange (blk a) (8 * be a) ((shape a).row j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u) := by
  have hnw := blk_nw h
  have hin := (shape a).chunk_in hi hj hc hw
  rw [hB.be_eq] at hin
  rw [Shape.row_chunk, addr_add, inRange_iff hnw, hB.blk_eq, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] hL in
/-- A byte of the source's row `j`'s chunk of `8w` bytes at lane `c` is in the source's block. -/
theorem chunk_src (h : pre S a m0) {p : BitVec 64} {len : Nat} (hs : src a = some (p, len))
    {i c j w : Nat} (hi : i < (shape a).q) (hj : j < (shape a).k) (hc : c + w ≤ (shape a).n)
    (hw : 0 < w) {u : Nat} (hu : u < 8 * w) :
    InRange ((shape a).srcBlk p) (8 * be a)
      ((shape a).srow p j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 u) := by
  obtain ⟨-, hnw, hbl, -⟩ := hB.src_ok h hs
  have hin := (shape a).chunk_in hi hj hc hw
  rw [hB.be_eq] at hin
  have hsnw : ((shape a).srcBlk p).toNat + 8 * be a ≤ 2 ^ 64 := by
    unfold NoWrap at hnw
    rw [Shape.srcBlk, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [Shape.srow_chunk, addr_add, inRange_iff hsnw, toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## A walk's leaves: refuted, or handled -/

/-- A leaf's call returns at the cut's `ret`. -/
def retB (A : Cut2) : Stop → Bool
  | .call _ i => i == A.ret
  | .callAt _ i => i == A.ret
  | _ => true

/-- **A walk whose every leaf is refuted (`dead`) or handled (`live`)**, its calls returning at the
cut's `ret`. -/
theorem At2.walkT [Host] {k : Nat} {m0 : MachineData} {code : List Directive} {jt : List (Nat × Nat)}
    {cuts : List Nat} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) {dead live : Leaf → Bool}
    (hchk : lv.all (fun lf => retB A lf.stop && (dead lf || live lf)) = true)
    (hdead : ∀ lf ∈ lv, dead lf = true → ¬CondsOk (A.envAt k g st.data) lf.conds)
    {R : MachineState → Prop}
    (hlive : ∀ lf ∈ lv, live lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf st' hh => ?_)
  · have h1 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk lf hlf)).1
    rcases lf with ⟨cs, S', stop⟩
    cases stop <;> simp only [retB, beq_iff_eq] at h1 <;> first | trivial | (subst h1; rfl)
  · have h2 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk lf hlf)).2
    cases hd : dead lf
    · rw [hd, Bool.false_or] at h2
      exact hlive lf hlf h2 st' hh
    · exact absurd hh.2.1 (hdead lf hlf hd)

/-! ## The half-rows loaded -/

/-- Half-rows `0 … k - 1` as loaded: half-row `m` is row `m / 2`'s half `m % 2`. -/
def halfL (k : Nat) : List (Nat × Nat × Nat) := (List.range k).map fun m => (0, m / 2, m % 2)

theorem halfL_succ (k : Nat) : halfL (k + 1) = halfL k ++ [(0, k / 2, k % 2)] := by
  simp [halfL, List.range_succ]

/-- **One more half-row.** -/
theorem lanes_snoc {sh : Shape} {d0 : DataMem} {i c lim b : Nat} {g : Nat → BitVec 64}
    {L : List (Nat × Nat × Nat)} {e : Nat × Nat × Nat} (hL : LanesG sh d0 i c lim b g L)
    (he : ∀ t < 4, c + 4 * e.2.2 + t < lim →
      kg g (gh b e.1 e.2.1 e.2.2 t) = sh.val d0 i (c + 4 * e.2.2 + t) e.1 e.2.1) :
    LanesG sh d0 i c lim b g (L ++ [e]) := fun e' he' =>
  (List.mem_append.mp he').elim (hL e') fun h => by rw [List.mem_singleton.mp h]; exact he

/-- **A half-row past the lanes**: nothing to load. -/
theorem lanes_pad {sh : Shape} {d0 : DataMem} {i c lim b : Nat} {g : Nat → BitVec 64}
    {e : Nat × Nat × Nat} (hpad : lim ≤ c + 4 * e.2.2) :
    ∀ t < 4, c + 4 * e.2.2 + t < lim →
      kg g (gh b e.1 e.2.1 e.2.2 t) = sh.val d0 i (c + 4 * e.2.2 + t) e.1 e.2.1 :=
  fun _ _ hl => absurd hl (by omega)


/-- **The half-rows loaded, kept** by an edge that sets only ghosts past theirs. -/
theorem lanes_keepK [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {sh : Shape}
    {d0 : DataMem} {i c lim b k : Nat} (hL : LanesG sh d0 i c lim b g (halfL k)) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, b + 4 * k ≤ q.1) : LanesG sh d0 i c lim b (gOf σ E) (halfL k) := by
  intro e he t ht hl
  have he' := he
  simp only [halfL, List.mem_map, List.mem_range] at he'
  obtain ⟨m, hm, rfl⟩ := he'
  show K.ofLane (UInt64.ofBitVec (gOf σ E _)) = _
  rw [gOf_below (by simp only [gh]; omega) hk, hE]
  exact hL _ he t ht hl

/-- **A half-row from the buffer** at region `4`'s offset `bo`: its ghosts the buffer's words,
half-row `k`. -/
theorem lanes_buf [Kraken.Labels] {E : Env} {g' : Nat → BitVec 64} {sh : Shape} {d0 : DataMem}
    {fb : BitVec 64} {fsz bo b i c k lim : Nat} (hR4 : E.regions[4]? = some (fb, fsz))
    (hbuf : ∀ t < 4, c + 4 * (k % 2) + t < lim →
      kAt E.mem0 (fb + BitVec.ofNat 64 (bo + 8 * t)) = sh.val d0 i (c + 4 * (k % 2) + t) 0 (k / 2))
    (hv : ∀ t < 4, g' (gh b 0 (k / 2) (k % 2) t) = (Sym.load 4 (bo + 8 * t) 8).eval E) :
    ∀ t < 4, c + 4 * (k % 2) + t < lim →
      kg g' (gh b 0 (k / 2) (k % 2) t) = sh.val d0 i (c + 4 * (k % 2) + t) 0 (k / 2) :=
  fun t ht hl => by
    show K.ofLane (UInt64.ofBitVec (g' _)) = _
    rw [hv t ht]
    show K.ofLane (UInt64.ofBitVec (E.load 4 (bo + 8 * t) 8)) = _
    rw [Lone.kAt_load hR4]
    exact hbuf t ht hl

end

end ProverAsm.Commit.X64.RunLayers
