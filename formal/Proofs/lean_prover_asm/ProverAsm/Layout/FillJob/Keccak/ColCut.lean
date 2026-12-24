module

public import ProverAsm.Layout.FillJob.Keccak.Cols

/-!
# `KECCAK`'s fill's trampoline: the column loop's head

The column loop's facts (`P2514`): the block's piece's end (`P2481`), the column's ghosts (`ColG`:
the column `c`, its buffer, the block's bytes, its entry of the windows' array) and the windows
before `c` written (`ColDone`). `ColBytes x t c n d`: the first `n` bytes of task `t`'s rows of
window `c` are block `t`'s column `c`'s. `P52`: a task's end, the claim's tasks up to `t + 1` done.

`P2481.frame`, `P2514.frame`: the facts survive the loop's writes, on the claim's stack off the
buffer and in task `t`'s rows of the windows from `c` on. `fresh7`: the column's entry of the
windows' array is a new read-only region. `c2481_step`: from the piece's end to the first column.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The column loop's ghosts: the column `c` (`40`), its buffer plus `32` (`41`), the block's bytes
(`42`, and `43` as the code recomputes it), the column's entry of the windows' array (`44`). -/
def ColG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (g 40).toNat < 137 ∧ g 41 = srcA x (g 40).toNat + 32#64 ∧ (g 42).toNat = 8 * rowsOf x (g 26).toNat ∧
    g 43 = g 42 ∧ g 44 = x.y.wo + BitVec.ofNat 64 (16 * (g 40).toNat)

/-- **The column loop's head** (`c2514`): the piece's end, the column's ghosts, the windows before
the column written. -/
def P2514 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2481 x g d ∧ ColG x g ∧ ColDone x (g 26).toNat (g 40).toNat d.dmem

/-- The first `n` bytes of task `t`'s rows of window `c` hold block `t`'s column `c`. -/
def ColBytes (x : Ctx) (t c n : Nat) (d : DataMem) : Prop :=
  ∀ i < n, d.get? (dstA x t c + BitVec.ofNat 64 i) =
    some (Sym.byteOf (kWord ((colOf x t c).toList.getD (i / 8) 0)) (i % 8))

/-- **A task's end** (`c52`): the claim's tasks up to `t + 1` done. -/
def P52 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ RtC x d.dmem ∧ Done x ((g 26).toNat + 1) d.dmem ∧ d.df = false

end

theorem shl3 (a : BitVec 64) : a <<< 3 = BitVec.ofNat 64 (8 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem shl4 (a : BitVec 64) : a <<< 4 = BitVec.ofNat 64 (16 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem shiftCount3 : shiftCount Width.W64 3#64 = 3 := by decide
theorem shiftCount4 : shiftCount Width.W64 4#64 = 4 := by decide
theorem shiftCount8 : shiftCount Width.W64 8#64 = 8 := by decide

/-- `-32 t + height`, the task's rows left. -/
theorem left2_eval {t h : Nat} (hh : h < 2 ^ 64) (ht : 32 * t < h) :
    (0#64 - BitVec.ofNat 64 (32 * t)) + BitVec.ofNat 64 h = BitVec.ofNat 64 h - BitVec.ofNat 64 (32 * t) := by
  have h1 := hh
  have h2 := ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega


section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
/-- The column's buffer is the buffer's column. -/
theorem srcA_eq (c : Nat) : srcA x c = bufA x + BitVec.ofNat 64 (8 * runRows * c) := by
  unfold srcA runRows; congr 2

omit [Kraken.Labels] in
/-- **A byte of block `t`'s column `c` in the buffer.** -/
theorem bufAt_byte {d : DataMem} {t : Nat} (h : BufAt d (bufA x) (blockOut .keccak x.a t)) {c i : Nat}
    (hc : c < 137) (hi : i < 256) :
    d.get? (srcA x c + BitVec.ofNat 64 i) =
      some (Sym.byteOf (kWord ((colOf x t c).toList.getD (i / 8) 0)) (i % 8)) := by
  have hc' : c < TableKind.keccak.nCommittedColumns := by rw [keccakN_eq]; exact hc
  have hk := (h c hc').2 i (by rw [length_ksBytes]; simpa [runRows] using hi)
  rw [srcA_eq, hk, ← List.getElem?_eq_getElem, ksBytes_getElem? _ (by simpa [runRows] using hi)]
  simp [colOf, hc']

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The buffer's address. -/
theorem Ok.bufA_toNat (hx : Ok x) : (bufA x).toNat = x.fr.toNat + 16392 := by
  have := hx.frTop
  exact ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (i := 16392) (by omega)

/-- **Byte `j` of the buffer** is byte `16400 + j` of the frame's region. -/
theorem Ok.bufByte (hx : Ok x) {j : Nat} (hj : j < 35072) :
    bufA x + BitVec.ofNat 64 j = x.fr - 8#64 + BitVec.ofNat 64 (16400 + j) := by
  have := hx.frTop
  apply BitVec.eq_of_toNat_eq
  rw [hx.frOff (by omega), ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (by rw [hx.bufA_toNat]; omega),
    hx.bufA_toNat]
  omega

/-- Byte `i` of column `c` of the buffer. -/
theorem Ok.bufCol (hx : Ok x) {c i : Nat} (hc : c < 137) (hi : i < 256) :
    bufA x + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
        x.fr - 8#64 + BitVec.ofNat 64 (16400 + (256 * c + i)) ∧
      InRange (bufA x) 35072 (bufA x + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i) := by
  rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add, show 8 * runRows * c + i = 256 * c + i by unfold runRows; omega]
  exact ⟨hx.bufByte (by omega), inRange_off _ (by omega)⟩

/-- A frame range of region `4` below the buffer: on the claim's stack, off the buffer. -/
theorem Ok.frameLow (hx : Ok x) {E : Env} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q.1 = 4 ∧ q.2.2 ≤ 16400) (h4 : E.regions[4]? = some (x.fr - 8#64, 51496))
    {a : BitVec 64} (h : InLim E l a) : scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨e, hle⟩ := hl q hq
  rw [e, h4] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hft := hx.frTop
  have h0 := hx.frOff (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  rw [h0] at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.fr - 8#64) (n := 51496) (a := a) (by rw [h0]; omega) (by rw [h0]; omega)
  refine ⟨(hx.frameByte hi).2.1, fun hin ↦ ?_⟩
  rw [inRange_iff (by rw [hx.bufA_toNat]; omega), hx.bufA_toNat, hx.frOff hi] at hin
  rw [hx.frOff hi] at h2
  omega

/-- A buffer's byte is no byte of a write on the claim's stack off the buffer or of the windows. -/
theorem Ok.bufNotW (hx : Ok x) {W : BitVec 64 → Prop}
    (hW : ∀ a, W a → (scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a) ∨ x.J a) :
    ∀ c < 137, ∀ i < 256, ¬ W (bufA x + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i) := by
  intro c hc i hi h
  obtain ⟨e, hin⟩ := hx.bufCol hc hi
  rcases hW _ h with ⟨-, hn⟩ | hJ
  · exact hn hin
  · rw [e] at hJ
    exact hx.noJ _ (hx.frameByte (by omega)).2.1 hJ

/-- **The piece's end's facts under other ghosts** that agree from `20` to `35`. -/
theorem P2481.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : P2481 x g d)
    (e : ∀ j, 20 ≤ j → j < 36 → g' j = g j) : P2481 x g' d := by
  obtain ⟨hph, ⟨r32, r33, r34⟩, hbuf⟩ := h
  have e26 := e 26 (by decide) (by decide)
  refine ⟨hph.congr fun j h1 h2 ↦ e j h1 (by omega), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e 32 (by decide) (by decide)]; exact r32
  · rw [e 33 (by decide) (by decide), e26]; exact r33
  · rw [e 34 (by decide) (by decide), e26]; exact r34
  · rw [e26]; exact hbuf

/-- **The piece's end's facts survive** a change of memory on the claim's stack off the buffer
and in task `t`'s rows of the windows. -/
theorem P2481.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : P2481 x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → (scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a) ∨ ∃ c, RowsAt x (g 26).toNat c a)
    (hdf : d'.df = false) : P2481 x g d' := by
  obtain ⟨⟨hB, hT, ⟨σ, hc⟩, hdone, -⟩, hrows, hbuf⟩ := h
  refine ⟨⟨hB, hT, ⟨σ, hc.frame hx hk hs fun a ha ↦ ?_⟩, done_frame hx hdone hs fun a ha ↦ ?_, hdf⟩, hrows,
    BufAt.frame hbuf hs (hx.bufNotW fun a ha ↦ ?_)⟩
  · rcases hW a ha with ⟨hs, -⟩ | ⟨c, -, -, hr⟩
    · exact .inl hs
    · exact .inr (inWords_col hr (Nat.min_le_right _ _))
  · rcases hW a ha with ⟨hs, -⟩ | hr
    · exact .inl (hx.noJ a hs)
    · exact .inr hr
  · rcases hW a ha with h | ⟨c, hr⟩
    · exact .inl h
    · exact .inr (rowsAt_J hx hr)

/-- **The column loop's facts survive** a change of memory on the claim's stack off the buffer and
in task `t`'s rows of the windows from the column on. -/
theorem P2514.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : P2514 x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → (scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a) ∨
      ∃ c, (g 40).toNat ≤ c ∧ RowsAt x (g 26).toNat c a)
    (hdf : d'.df = false) : P2514 x g d' := by
  obtain ⟨h1, hcol, hcd⟩ := h
  refine ⟨h1.frame hx hk hs (fun a ha ↦ (hW a ha).imp id fun ⟨c, _, hr⟩ ↦ ⟨c, hr⟩) hdf, hcol,
    colDone_frame hx hcd hs fun a ha ↦ ?_⟩
  rcases hW a ha with ⟨hs, -⟩ | hr
  · exact .inl (hx.noJ a hs)
  · exact .inr hr

/-- The bases of a cut of the column loop: its regions' ghosts. -/
theorem base_rsC {c : Cut2} (hrs : c.rs = rsC) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).base 0 = g 17 ∧ (c.envAt k g d).base 4 = g 20 ∧ (c.envAt k g d).base 5 = g 21 ∧
      (c.envAt k g d).base 6 = g 23 ∧ (c.envAt k g d).base 7 = g 44 ∧
      (c.envAt k g d).regions[4]? = some (g 20, 51496) ∧ (c.envAt k g d).regions[0]? = some (g 17, 56) ∧
      (c.envAt k g d).regions[7]? = some (g 44, 16) := by
  have e : ∀ r, (c.envAt k g d).base r = ((rsC[r]?).map (fun p ↦ g p.1)).getD 0 := fun r ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs, Option.map_map]; rfl
  refine ⟨e 0, e 4, e 5, e 6, e 7, ?_, ?_, ?_⟩ <;>
  · show (c.regions g)[_]? = _
    rw [Cut.regions_get, hrs]; rfl

/-- The dirty ranges of a cut of the column loop are on the claim's stack. -/
theorem dirtyC (hx : Ok x) {c : Cut2} (hrs : c.rs = rsC) {g : Nat → BitVec 64} {d : MachineData}
    (h20 : g 20 = x.fr - 8#64) (h17 : g 17 = x.rsp0 - 48#64) {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 56) ∨ (q.1 = 4 ∧ q.2.2 ≤ 51496)) {a : BitVec 64}
    (h : InLim (c.envAt k g d) l a) : scratchRet x.m0 x.S a ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  obtain ⟨-, -, -, -, -, b4, b0, -⟩ := base_rsC (k := k) (g := g) (d := d) hrs
  refine hx.dirtyIn (fun q hq ↦ ?_) h
  rcases hl q hq with ⟨e, he⟩ | ⟨e, he⟩
  · exact .inl ⟨e, he, by rw [b0, h17]⟩
  · exact .inr ⟨e, he, by rw [b4, h20]⟩

omit [Host] in
/-- A cut of the column loop's dirty ranges. -/
theorem colDirty {c : Cut2} (hd : c.dirty = [(0, 0, 48), (4, 0, 51496)]) :
    ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ 56) ∨ (q.1 = 4 ∧ q.2.2 ≤ 51496) := by
  rw [hd]; intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨rfl, by decide⟩
  · exact .inr ⟨rfl, le_rfl⟩

/-- **The aliases of a cut of the column loop**: the height's and the rows' count's words, and the
column's entry of the windows' array as `wo + 16 c`. -/
theorem colAliases {c : Cut2} (hrs : c.rs = rsC)
    (hal : c.aliases = baseAliases ++ [(.var 44, 7, 0), (tagA, 7, 0), (tagB, 7, 0)])
    {g : Nat → BitVec 64} {d : MachineData} (h44 : g 44 = g 25 + BitVec.ofNat 64 (16 * (g 40).toNat)) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, b5, b6, b7, -⟩ := base_rsC (k := k) (g := g) (d := d) hrs
  intro q hq
  rw [hal] at hq
  simp only [baseAliases, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [b5]; rfl
  · rw [b6]; rfl
  · rw [b7]; rfl
  · show (Sym.bin .add .W64 (.var 25) (.bin .shl .W64 (.var 40) (.lit 4))).eval (c.envAt k g d) = _
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [shiftCount4, shl4, b7, h44]; rfl
  · show (Sym.bin .add .W64 (.bin .shl .W64 (.var 40) (.lit 4)) (.var 25)).eval (c.envAt k g d) = _
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [shiftCount4, shl4, b7, h44, BitVec.add_comm]; rfl

/-- **The column's entry of the windows' array is a new read-only region** at an edge into the
column loop. -/
theorem fresh7 (hx : Ok x) {B : Cut2} (hrs : B.rs = rsC) (hro : B.ro = [1, 2, 3, 5, 6, 7])
    (hborn : B.born = []) {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept x.m0.dmem d.dmem)
    (h17 : g' 17 = x.rsp0 - 48#64) (h20 : g' 20 = x.fr - 8#64) {c : Nat} (hc : c < 137)
    (h44 : g' 44 = x.y.wo + BitVec.ofNat 64 (16 * c)) : Fresh2 x.m0 d x.Out B g' 7 := by
  have hw : (x.y.wo, 16 * 137) ∈ fillEnvRegions .keccak x.y := by
    have := wo_mem (x := x); rw [keccakN_eq] at this; exact this
  have byte : ∀ i, g' 44 + BitVec.ofNat 64 i = x.y.wo + BitVec.ofNat 64 (16 * c + i) := fun i ↦ by
    rw [h44, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
  have env : ∀ i < 16, ¬ x.Out (g' 44 + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S (g' 44 + BitVec.ofNat 64 i) ∧ ¬ Unm x.m0 (g' 44 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [byte]
    have := hx.envByte (envRegions_of hw (i := 16 * c + i) (by omega))
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have frameIn : ∀ i < 51496, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have push : ∀ i < 56, scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.pushByte hi).2.1
  intro r hr b n hb
  rcases regions_rsC hrs hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩
  iterate 7 exact absurd hr (by decide)
  refine ⟨fun i hi ↦ hk _ (isSome_of_not_unm (env i hi).2.2), ?_, fun r2 b2 n2 hne hb2 hro' ↦ ?_,
    fun _ i hi ↦ (env i hi).1, fun h ↦ by rw [hborn] at h; cases h⟩
  · have hnw := hx.inv.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hw)
    unfold NoWrap at hnw ⊢
    rw [h44, ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (by simp only at hnw; omega)]
    simp only at hnw
    omega
  · have h7 : (7 : Nat) ∈ B.ro := by rw [hro]; decide
    have hr2 : r2 ∉ B.ro := hro'.resolve_left fun h ↦ h h7
    rw [hro] at hr2
    have off : ∀ j < 16, ¬ scratchRet x.m0 x.S (g' 44 + BitVec.ofNat 64 j) := fun j hj ↦ (env j hj).2.1
    rcases regions_rsC hrs hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [h17]; exact (apart_stack (by decide) (by decide) push off).symm
    iterate 3 exact absurd (by decide) hr2
    · rw [h20]; exact (apart_stack (by decide) (by decide) frameIn off).symm
    iterate 2 exact absurd (by decide) hr2
    · exact absurd rfl hne

/-- **From the block's piece's end to the first column.** -/
theorem c2481_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2481 (P2481 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g' st' ∧ g' 26 = g 26 ∧ (g' 40).toNat = 0) st := by
  have hP := hA.p
  obtain ⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, ⟨r32, r33, r34⟩, -⟩ := hP
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2481 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c2481.envAt k g st.data
  obtain ⟨b4, -, -, r4, -⟩ := base_rsH (k := k) (g := g) (d := st.data) (c := c2481) rfl
  have hW := hm.sameOutside_within hA.wf (lim := limC) chk_2481.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hWs : ∀ a, InLim env limC a → scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a :=
    fun a h ↦ hx.frameLow (fun q hq ↦ by
      simp only [limC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩) (by rw [r4, f20]) h
  have hg : ∀ j, (j < 40 ∨ 44 < j) → gOf σC0 env j = g j := fun j hj ↦ by
    show (sv σC0 j).eval env = g j
    have h1 : (j == 40) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h2 : (j == 41) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h3 : (j == 42) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h4 : (j == 43) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h5 : (j == 44) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [sv, σC0, List.lookup, h1, h2, h3, h4, h5, Option.getD_none]
    rfl
  have t26 : 32 * (g 26).toNat < x.a.height := hx.task_lt ht.2.1
  have hh : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have hrows : rowsOf x (g 26).toNat ≤ 32 := by unfold rowsOf runRows; omega
  have e42 : (gOf σC0 env 42).toNat = 8 * rowsOf x (g 26).toNat := by
    show ((Sym.bin .shl .W64 (.var 33) (.lit 3)).eval env).toNat = _
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [shiftCount3, shl3]
    change (BitVec.ofNat 64 (8 * (g 33).toNat)).toNat = _
    rw [r33, toNat_ofNat_of (by omega)]
  have e43 : (gOf σC0 env 43).toNat = 8 * rowsOf x (g 26).toNat := by
    have eL : left2E.eval env = BitVec.ofNat 64 x.a.height - BitVec.ofNat 64 (32 * (g 26).toNat) := by
      show (Sym.bin .add .W64 (.var 28) (.var 32)).eval env = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      change g 28 + g 32 = _
      rw [ht.2.2.2.1, r32, left2_eval hh t26]
    have hr := rows_eval hh t26
    show ((Sym.bin .shl .W32 (.ite (SBool.cmp .ult .W64 left2E (.lit 32)).not (.lit 32) left2E)
      (.lit 3)).eval env).toNat = _
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, eL]
    rw [show shiftCount Width.W32 3#64 = 3 from by decide]
    simp only [BitVec.setWidth_eq] at hr ⊢
    split_ifs at hr ⊢ <;>
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr]
      unfold rowsOf runRows at *
      omega
  refine .done _ ⟨_, hA.next hm hpc (B := c2514) (σ := σC0) (p := 7) (lim := limC) chk_2481.2
    (fresh7 hx rfl rfl rfl (hA.kept.trans hk) h17 f20 (c := 0) (by decide) (by
      show g 25 = _; rw [f25]; simp))
    (colAliases rfl rfl (by
      show g 25 = g 25 + BitVec.ofNat 64 (16 * (gOf σC0 env 40).toNat)
      rw [show (gOf σC0 env 40).toNat = 0 from rfl]; simp))
    (fun q hq ↦ by
      simp only [c2514, colBase, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide))
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
    ⟨(hA.p.frame hx hk hW (fun a h ↦ .inl (hWs a h)) (hm.df.trans hdf)).congr fun j h1 h2 ↦ hg j (by omega),
      ⟨by show (0#64).toNat < 137; decide, ?_, e42, BitVec.eq_of_toNat_eq (by rw [e42, e43]), ?_⟩,
      fun c' hc' ↦ absurd hc' (Nat.not_lt_zero _)⟩, hg 26 (by omega), rfl⟩
  · show (Sym.ptr 4 16432).eval env = _
    have hft := hx.frTop
    simp only [Sym.eval]
    rw [b4, f20]
    apply BitVec.eq_of_toNat_eq
    rw [show BitVec.ofInt 64 16432 = BitVec.ofNat 64 16432 from rfl, hx.frOff (by decide),
      show (gOf σC0 env 40).toNat = 0 from rfl, srcA,
      ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (x := bufA x + BitVec.ofNat 64 (256 * 0)) (i := 32) ?_]
    · rw [Nat.mul_zero, BitVec.add_zero, hx.bufA_toNat]; omega
    · rw [Nat.mul_zero, BitVec.add_zero, hx.bufA_toNat]; omega
  · show g 25 = _
    rw [f25, show (gOf σC0 env 40).toNat = 0 from rfl]; simp

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
