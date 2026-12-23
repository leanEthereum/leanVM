module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall
public import NativeRustcX64.Hasher.Bytes

/-!
# `Witness::prove`'s inline dispatches: back at a cut after the join (x86-64)

At a dispatch's end (`AtDone`) the machine is away from the cuts since the cut `A` it left (at
`st0`). Each site goes back to a cut `B` over `A`'s regions (`Away.enter`); this module gives the
words `B` keeps of `A`:

- `Sym.ghostOnly`, `Sym.eval_ghostOnly`: a value that reads only the ghosts and the regions'
  bases has the same value in two environments that agree on them;
- `At2.word_again`: a word of `A` whose value reads only the ghosts and whose bytes did not
  change since `st0` holds at `B` with the same ghosts;
- `AtDone.frame_get`: a byte of the frame's region from offset `16` (above the calls' return slot)
  off the site's slots and the writes `W` before the head did not change since `st0`;
- `AtDone.out_get`: a byte off `W`, the frame's `2008` bytes, the outer memory and the bytes
  unmapped at the entry did not change since `st0` (the GOT slots' words).

For the calls' preconditions, from the head's data `d0` to a call's entry (`PubKeep`):

- `frame_off`, `block_off'`, `rd_off`: a frame byte, a byte of a block of the run and a read byte
  are off the runtime's state (`OffRt`);
- `notDispW_frame`, `offSlot_of`: a frame byte from offset `16` off the site's slots (`OffSlots`)
  is none of the dispatch's writes; `frame_same`, `block_same`, `rd_same`: such bytes keep their
  values; `frame_word`, `frame_ptr`, `frame_var`: the head's cut's frame words hold;
- `wordAt_of_usizeAt`, `eq_of_inRange1`: bytes and words.
-/

namespace NativeRustcX64

@[expose] public section

/-- The value reads only the environment's ghosts and its regions' bases (and labels). -/
def Sym.ghostOnly : Sym → Bool
  | .lit _ => true
  | .var _ => true
  | .ptr _ _ => true
  | .label _ => true
  | .bin _ _ a b => a.ghostOnly && b.ghostOnly
  | .un _ _ a => a.ghostOnly
  | _ => false

end

public section

variable [Kraken.Labels]

/-- **A ghost-only value** is the same in two environments with the same ghosts and regions. -/
theorem Sym.eval_ghostOnly {env env' : Env} (hv : env.vars = env'.vars)
    (hr : env.regions = env'.regions) : ∀ s : Sym, s.ghostOnly = true → s.eval env = s.eval env'
  | .lit _, _ => rfl
  | .var i, _ => by simp only [Sym.eval, hv]
  | .ptr r o, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [Sym.ghostOnly, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_ghostOnly hv hr a h.1, eval_ghostOnly hv hr b h.2]
  | .un op w a, h => by
    simp only [Sym.ghostOnly] at h
    simp only [Sym.eval, eval_ghostOnly hv hr a h]
  | .reg _, h => by simp [Sym.ghostOnly] at h
  | .load .., h => by simp [Sym.ghostOnly] at h
  | .loadx .., h => by simp [Sym.ghostOnly] at h
  | .retAddr, h => by simp [Sym.ghostOnly] at h
  | .vreg .., h => by simp [Sym.ghostOnly] at h
  | .tern .., h => by simp [Sym.ghostOnly] at h
  | .ite .., h => by simp [Sym.ghostOnly] at h

end

end NativeRustcX64

namespace NativeRustcX64.Sym.Cfg

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}

/-- **A word of the cut the machine was at, again**: at `B` over `A`'s regions with the same
ghosts, a word of `A` whose value reads only the ghosts holds where its bytes did not change. -/
theorem At2.word_again (hA : At2 k m0 fsz Out H A P g st0) (hrs : B.rs = A.rs) {w : Write}
    (hw : w ∈ A.words) (hgo : w.v.ghostOnly = true) {d : MachineData}
    (hag : ∀ i < w.n, d.dmem.get? ((A.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      st0.data.dmem.get? ((A.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i))) :
    ∀ i < w.n, d.dmem.get? ((B.envAt k g d).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (B.envAt k g d)) i) := fun i hi ↦ by
  have hreg : (B.envAt k g d).regions = (A.envAt k g st0.data).regions :=
    ProverX64V3Clmul.KeccakGkr.Prove.regions_congr hrs fun _ _ ↦ rfl
  have hbase : (B.envAt k g d).base w.r = (A.envAt k g st0.data).base w.r := by
    unfold Env.base; rw [hreg]
  have hv : w.v.eval (B.envAt k g d) = w.v.eval (A.envAt k g st0.data) :=
    Sym.eval_ghostOnly (show (B.envAt k g d).vars = (A.envAt k g st0.data).vars from rfl) hreg w.v hgo
  rw [hbase, hag i hi, hv]
  exact hA.m.known w hw i hi

end

end NativeRustcX64.Sym.Cfg

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverX64V3Clmul.Mle.FillTab (Disp)

public section

variable [Host] {k : Nat} {c : Call} {K : DispSite} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
    MachineData → MachineData → Prop}
  {d0 : MachineData} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st : MachineState}

omit [Host] in
/-- `IN_TASK` is a shared byte of the dispatch. -/
theorem shared_it [Kraken.Labels] {X : ProverX64V3Clmul.Mle.FillTab.Disp}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} (h : q = X.it) :
    X.Shared lines d q := by
  subst h
  exact Or.inl (Or.inr (Or.inl (by unfold InRange; simp)))

/-- **A byte off `W`, the frame, the outer memory and the bytes unmapped at the entry** did not
change since `st0`. -/
theorem AtDone.out_get (h : AtDone K k c A P g st0 W lines bl σc Bf Val d0 σ' lines' st)
    {q : BitVec 64} (hW : ¬W q) (hf : ¬InRange c.base 2008 q) (ho : ¬Out c q)
    (hu : ¬Unm c.m0 q) : st.data.dmem.get? q = st0.data.dmem.get? q :=
  (h.away [] fun _ hb ↦ absurd hb List.not_mem_nil).same q fun hx ↦ by
    rcases hx with (hx | hx) | hx | hx
    · exact hW hx
    · exact hf hx
    · exact ho hx
    · exact hu hx

/-- **A byte of the frame's region from offset `16`**, off the site's slots and the writes `W`
before the head, did not change since `st0` (`Away` at the head's data `d0`; `Bf` bytes of the
run's blocks). -/
theorem AtDone.frame_get (he : Entry c)
    (h : AtDone K k c A P g st0 W lines bl σc Bf Val d0 σ' lines' st)
    (hw0 : Away k c A P g st0 W lines bl σc d0) (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q)
    {o : Nat} (ho16 : 16 ≤ o) (ho : o < 2016)
    (hsl : ∀ s ∈ K.slots, ¬InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 (c.base + BitVec.ofNat 64 o))
    (hW : ¬W (c.base + BitVec.ofNat 64 o)) :
    st.data.dmem.get? (c.base + BitVec.ofNat 64 o) =
      st0.data.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  set q := c.base + BitVec.ofNat 64 o
  have hqn : q.toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hst : scratchRet c.m0 c.n q := he.frame_stack ho
  have hr := hw0.run
  have hsh : ¬c.X.Shared lines d0.dmem q := hr.stackX q (.inl hst)
  have hlo : ¬InRange c.lo (c.S - 8) q := fun hx ↦ by
    rw [inRange_iff (by omega)] at hx
    omega
  have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
  have hit : q ≠ c.X.it := fun hx ↦ hsh (shared_it hx)
  have e1 : st.data.dmem.get? q = d0.dmem.get? q := h.same.2 q fun hx ↦ by
    rcases hx with (hx | hx | hx | hx | hx) | hx | hx | hx | hx
    · exact hit hx
    · rw [inRange_iff (by omega)] at hx
      omega
    · obtain ⟨s, hs, hin⟩ := hx
      exact hsl s hs hin
    · exact hsh (Or.inl (Or.inl hx))
    · exact hlo hx
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact he.block_not_stack hr hb hin hst
    · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr.frame hG hst hx
    · exact not_isNone_of_isSome (hw0.kept _ (hw0.at0.kept _ (he.stack_mapped hst))) hx
    · exact hsh (Or.inl (Or.inr (Or.inr hx)))
  rw [e1]
  exact hw0.same q fun hx ↦ by
    rcases hx with hx | (hx | hx | hx) | hx
    · exact hW hx
    · exact he.rt.2.2.2.1 q hst hx
    · exact hlo hx
    · exact he.stackX q hst (Or.inl hx)
    · exact not_isNone_of_isSome (he.stack_mapped hst) hx

end

/-! ## Bytes and words -/

public section

/-- A `usize`'s word. -/
theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    WordAt d a 8 n := by
  have h2 := h.2
  simp only [show n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) from rfl,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, BytesAt, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range] at h2
  have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (d := d) (a := a) (x := BitVec.ofNat 64 n)
    fun i hi ↦ by simp only [List.getElem_map, List.getElem_range]; exact h2 i (by simpa using hi)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1] at this

/-- A byte `j` into the `n` bytes at `a + o` is `a`'s `o + j`. -/
theorem eq_of_inRange1 {p q : BitVec 64} (h : InRange p 1 q) : q = p := by
  have h0 : (q - p).toNat = 0 := by unfold InRange at h; omega
  have e : q - p = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [← BitVec.sub_add_cancel q p, e, BitVec.zero_add]

theorem off_of_inRange {a p : BitVec 64} {o n : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 (o + j) := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
  exact ⟨j, hj, add_add_ofNat _ _ _⟩

theorem ofInt_lit (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := BitVec.ofInt_natCast _ _

end

public section

variable [Kraken.Labels] {c : Call}

/-- **A frame byte**, region `0`'s `o`: on the call's stack, so off the runtime's state. -/
theorem frame_off (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (hr : RunAt c lines bl sp σc d) {p : BitVec 64} (hst : scratchRet c.m0 c.n p) :
    OffRt σc c.X.T c.X.tbs c.X.off lines p := by
  have hG : ∀ q, oldLine c q → ¬scratchRet c.m0 c.n q := fun _ hq ↦ (he.oldLine_off hq).1
  refine ⟨ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr.frame hG hst, fun l hl i hi hin ↦ ?_,
    fun i hi hin ↦ hr.stackX p (.inl hst) ?_⟩
  · exact he.rt.2.2.2.2.2 l hl i hi (eq_of_inRange1 hin ▸ hst)
  · rcases hin with h | h
    · exact Disp.shared_iff.mpr (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, h⟩))))))
    · exact Disp.shared_iff.mpr (.inr ⟨i, hi, h⟩)

/-- **A byte of a block of the run**: off the runtime's state. -/
theorem block_off' {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (hr : RunAt c lines bl sp σc d) {b : Region} (hb : b ∈ bl) {p : BitVec 64}
    (hin : InRange b.1 b.2 p) : OffRt σc c.X.T c.X.tbs c.X.off lines p := by
  refine ⟨(hr.block_off hb hin).1, fun l hl i hi hin' ↦ ?_, fun i hi hs ↦ (hr.blOff b hb p hin).1 ?_⟩
  · exact hr.frame.2.2.2.2.2.2.1 b (hr.blocks b hb).1 l hl i hi (eq_of_inRange1 hin' ▸ hin)
  · rcases hs with h | h
    · exact Disp.shared_iff.mpr (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, h⟩))))))
    · exact Disp.shared_iff.mpr (.inr ⟨i, hi, h⟩)

/-- **A read byte**: off the runtime's state. -/
theorem rd_off (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} {d : MachineData}
    (hr : RunAt c lines bl sp σc d) {p : BitVec 64} (hp : c.Rd p)
    (hm : (c.m0.dmem.get? p).isSome) : OffRt σc c.X.T c.X.tbs c.X.off lines p := by
  refine ⟨hr.rd_notOwn he hp hm, (he.rdX p hp).2, fun i hi hs ↦ hr.rd_notShared he hp hm ?_⟩
  rcases hs with h | h
  · exact Disp.shared_iff.mpr (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, h⟩))))))
  · exact Disp.shared_iff.mpr (.inr ⟨i, hi, h⟩)

end

/-! ## What the publication keeps -/

public section

variable [Host] {k : Nat} {c : Call} {K : DispSite} {g : Nat → BitVec 64} {st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {sl : List (Nat × Nat × DVal)} {m : DataMem}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}

/-- The frame byte at region `0`'s `o` is in none of the site's slots. -/
@[expose] def OffSlots (K : DispSite) (c : Call) (o : Nat) : Prop :=
  ∀ s ∈ K.slots, ¬InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 (c.base + BitVec.ofNat 64 o)

/-- A frame byte from offset `16`, off the site's slots, is none of the dispatch's writes. -/
theorem notDispW_frame (he : Entry c) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {d0 : MachineData} (hr : RunAt c lines bl sp σc d0) {o : Nat} (h16 : 16 ≤ o) (ho : o < 2016)
    (hs : OffSlots K c o) : ¬DispW K c d0 (c.base + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hst := he.frame_stack ho
  rintro (hx | hx | ⟨s, hs', hin⟩ | hx | hx)
  · exact hr.stackX _ (.inl hst) (shared_it hx)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hqn] at hx
    omega
  · exact hs s hs' hin
  · exact hr.stackX _ (.inl hst) (.inl (.inl hx))
  · have := (he.out_stack hx).2
    omega

/-- The frame bytes `[o, o + n)` from offset `16` avoid the slot of `s` bytes at `a` when they end
before it or start after it. -/
theorem offSlot_of {o a s : Nat} (he : Entry c) (ho : o < 2016) (ha : a + s ≤ 2016)
    (h : o < a ∨ a + s ≤ o) :
    ¬InRange (c.base + BitVec.ofNat 64 a) s (c.base + BitVec.ofNat 64 o) := fun hin ↦ by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hqn : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  by_cases hs0 : s = 0
  · subst hs0; exact Nat.not_lt_zero _ hin
  have han : (c.base + BitVec.ofNat 64 a).toNat = c.base.toNat + a := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [han]; omega), han, hqn] at hin
  omega

/-- **A frame byte** from offset `16`, off the slots, keeps its value. -/
theorem frame_same (he : Entry c) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {d0 : MachineData} (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) {o : Nat}
    (h16 : 16 ≤ o) (ho : o < 2016) (hs : OffSlots K c o) :
    m.get? (c.base + BitVec.ofNat 64 o) = d0.dmem.get? (c.base + BitVec.ofNat 64 o) :=
  hk.frame _ (notDispW_frame he hr h16 ho hs) (inRange_of_lt _ ho)

/-- **A byte of a block of the run** keeps its value. -/
theorem block_same (he : Entry c) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {d0 : MachineData} (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) {b : Region}
    (hb : b ∈ bl) {p : BitVec 64} (hin : InRange b.1 b.2 p) : m.get? p = d0.dmem.get? p :=
  hk.same p fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact (hr.blOff b hb p hin).1 (shared_it hx)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      exact he.block_not_stack hr hb hin (he.frame_stack hj)
    · exact (hr.blOff b hb p hin).1 (.inl (.inl hx))
    · exact he.block_not_stack hr hb hin (he.out_stack hx).1

/-- **A read byte** keeps its value. -/
theorem rd_same (he : Entry c) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {d0 : MachineData} (hr : RunAt c lines bl sp σc d0) (hk : PubKeep K c sl d0 m) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : m.get? p = d0.dmem.get? p :=
  hk.same p fun hx ↦ by
    have hnS := hr.rd_notShared he hp hm
    rcases hx with hx | hx | hx | hx
    · exact hnS (shared_it hx)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      exact (he.rd _ hp).2.1 (he.frame_stack hj)
    · exact hnS (.inl (.inl hx))
    · exact (he.rd _ hp).2.1 (he.out_stack hx).1

/-- **A frame word of the head's cut `A`** from offset `16`, off the slots, holds at `m`. -/
theorem frame_word (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH A P g st)
    (hA0 : A.rs[0]? = some (17, 2016)) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    (hr : RunAt c lines bl sp σc st.data) (hk : PubKeep K c sl st.data m) {o : Nat} {v : Sym}
    (hw : ⟨0, o, 8, v⟩ ∈ A.words) (h16 : 16 ≤ o) (ho : o + 8 ≤ 2016)
    (hs : ∀ i < 8, OffSlots K c (o + i)) :
    WordAt m (c.base + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have hb0 := region0 hA hA0
  refine ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [add_add_ofNat, frame_same he hr hk (by omega) (by omega) (hs i hi)]
  have := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  rwa [Env.base_eq hb0] at this

/-- A frame word of `A`, a region-`0` pointer: `c.base + o'`. -/
theorem frame_ptr (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH A P g st)
    (hA0 : A.rs[0]? = some (17, 2016)) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    (hr : RunAt c lines bl sp σc st.data) (hk : PubKeep K c sl st.data m) {o o' : Nat}
    (hw : ⟨0, o, 8, .ptr 0 (o' : Int)⟩ ∈ A.words) (h16 : 16 ≤ o) (ho : o + 8 ≤ 2016)
    (hs : ∀ i < 8, OffSlots K c (o + i)) :
    WordAt m (c.base + BitVec.ofNat 64 o) 8 (c.base + BitVec.ofNat 64 o').toNat := by
  have hb0 := region0 hA hA0
  have := frame_word he hA hA0 hr hk hw h16 ho hs
  rwa [show (Sym.ptr 0 (o' : Int)).eval (A.envAt k g st.data) = c.base + BitVec.ofNat 64 o' by
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 o' = _
    rw [Env.base_eq hb0, ofInt_lit]] at this

/-- A frame word of `A`, a ghost. -/
theorem frame_var (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH A P g st)
    (hA0 : A.rs[0]? = some (17, 2016)) {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    (hr : RunAt c lines bl sp σc st.data) (hk : PubKeep K c sl st.data m) {o j : Nat}
    (hw : ⟨0, o, 8, .var j⟩ ∈ A.words) (h16 : 16 ≤ o) (ho : o + 8 ≤ 2016)
    (hs : ∀ i < 8, OffSlots K c (o + i)) : WordAt m (c.base + BitVec.ofNat 64 o) 8 (g j).toNat :=
  frame_word he hA hA0 hr hk hw h16 ho hs

end

end ProverX64V3Clmul.KeccakGkr.Prove
