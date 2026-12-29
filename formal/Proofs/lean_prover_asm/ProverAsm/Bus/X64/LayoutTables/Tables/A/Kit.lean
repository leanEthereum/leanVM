module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab
import Elf.X64.Sym.Cfg.RtPost

/-!
# `tables`' phase A: its records, and a leaf, a runtime call and `malloc` over them

Phase A (directives 0 to 258) is `keccak_columns`, inlined: the columns' `Vec<String>` of capacity
`keccakColumnsRs.length` at the frame's 1176 (its capacity) and 1184 (its pointer), its length kept at the frame's
1040 until the end (`ColumnsSplitAt`), filled one name at a time; a `String` waits on the frame (`ARecs.pend`: the
`"cnt_bc"` one, a name `format!` returns) until the code pushes it. `AFacts` is `Stage` at those records; the blocks the
code is filling, which
no record holds yet (the `"cnt_bc"` block, a name's block before its `memcpy`), are `Stage`'s `pad`.

`a_leaf`, `a_call` and `a_malloc` are G's `GFacts.leafWith`, `g_callG` and `g_mallocR` over these records; a leaf may
write the columns' buffer, one of the records' blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## The records -/

/-- Phase A's records: whether the columns' buffer is there (`vec`), the names pushed (`n`, the first of
`keccakColumnsRs`), the `String`s on the frame (offset, value) the code holds for a later push, and words on the frame
(offset, value) a callee returned (`size_hint`'s). -/
structure ARecs where
  vec : Bool := true
  n : Nat := 0
  pend : List (Nat × String) := []
  ws : List (Nat × Nat) := []

/-- The records' memory: the columns' buffer, the names' buffers, the pending `String`s'. -/
structure AShape where
  cols : Buf
  names : List Buf
  pend : List Buf

/-- The records' blocks. -/
def AShape.blocks (r : ARecs) (s : AShape) : List (BitVec 64 × Nat) :=
  (if r.vec then s.cols.block 24 ++ s.names.flatMap (·.block 1) else []) ++ s.pend.flatMap (·.block 1)

/-- The records on the frame at `fr`: the columns (capacity at 1176, pointer at 1184), the pending `String`s. -/
def AAt (r : ARecs) (d : DataMem) (fr : BitVec 64) (s : AShape) : Prop :=
  (r.vec = true → ColumnsSplitAt d (off fr 1176) (off fr 1184) (keccakColumnsRs.take r.n) s.cols s.names) ∧
    s.pend.length = r.pend.length ∧
    (∀ i (h : i < r.pend.length) (h' : i < s.pend.length), StringAt d (off fr r.pend[i].1) s.pend[i] r.pend[i].2) ∧
    ∀ q ∈ r.ws, UsizeAt d (off fr q.1) q.2

/-- The frame's records (offset, bytes). -/
def ARecs.recs (r : ARecs) : List (Nat × Nat) :=
  (if r.vec then [(1176, 8), (1184, 8)] else []) ++ r.pend.map (fun q => (q.1, 24)) ++ r.ws.map fun q => (q.1, 8)

/-- **Phase A's facts** in `d`: `Stage` at the records `r`, no result's buffer yet (ghost 22 `0`), the blocks `pad`
new besides. -/
def AFacts [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (r : ARecs)
    (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Stage rt σ0 m0 (fun g => g 22 = 0) (fun _ s => s.blocks r) (AAt r) pad g d

/-- After a `malloc` of `n` bytes, its result the ghost `j`: null, or a new block of `n` bytes besides `pad`, 8-aligned
when `n` is 8 or more. -/
def AMal [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (r : ARecs)
    (pad : List (BitVec 64 × Nat)) (j n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g j = 0 ∧ AFacts rt σ0 m0 r pad g d) ∨
    (g j ≠ 0 ∧ (8 ≤ n → (g j).toNat % 8 = 0) ∧ AFacts rt σ0 m0 r (pad ++ [(g j, n)]) g d)

/-- A pending `String` of the records, by index. -/
theorem AAt.pend_get {r : ARecs} {d : DataMem} {fr : BitVec 64} {s : AShape} (h : AAt r d fr s) {i : Nat}
    {p : Nat × String} {q : Buf} (hp : r.pend[i]? = some p) (hq : s.pend[i]? = some q) :
    StringAt d (off fr p.1) q p.2 := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hq
  exact h.2.2.1 i hi hi'

theorem AAt.move {r : ARecs} {d d' : DataMem} {fr : BitVec 64} {s : AShape} (h : AAt r d fr s)
    (hb : Agree d d' (s.blocks r)) (hr : ∀ q ∈ r.recs, Same d d' (off fr q.1) (off fr q.1) q.2) :
    AAt r d' fr s := by
  obtain ⟨hc, hp⟩ := h
  refine ⟨fun hv => ?_, hp.1, ?_⟩
  · have h1 : (1176, 8) ∈ r.recs := by
      simp only [ARecs.recs, hv, ite_true]; exact List.mem_append_left _ List.mem_cons_self
    have h2 : (1184, 8) ∈ r.recs := by
      simp only [ARecs.recs, hv, ite_true]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs : ∀ x ∈ s.cols.block 24 ++ s.names.flatMap (·.block 1), x ∈ s.blocks r := fun x hx => by
      simp only [AShape.blocks, hv, ite_true]
      exact List.mem_append_left _ hx
    have e1 : Same d d' (off fr 1176) (off fr 1176) 8 := hr (1176, 8) h1
    have e2 : Same d d' (off fr 1184) (off fr 1184) 8 := hr (1184, 8) h2
    exact ColumnsSplitAt.move (hc hv) e1 e2 (hb.mono hs)
  refine ⟨fun i h h' => ?_, fun q hq => ?_⟩
  · have h1 : (r.pend[i].1, 24) ∈ r.recs := by
      simp only [ARecs.recs, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r.pend[i], List.getElem_mem h, rfl⟩)
    refine (hp.2.1 i h h').move (hr _ h1) (hb.mono fun x hx => ?_)
    simp only [AShape.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨s.pend[i], List.getElem_mem h', hx⟩
  · have h1 : (q.1, 8) ∈ r.recs := by
      simp only [ARecs.recs, List.mem_append, List.mem_map]
      exact .inr ⟨q, hq, rfl⟩
    exact UsizeAt.move (hp.2.2 q hq) (hr _ h1)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## A leaf -/

/-- **A's facts across a leaf, the records rebuilt** (`hT`): a leaf that writes the frame, the blocks it is filling
(`pad`) and the records' blocks; from the records `r` at the cut and the memory outside the leaf's writes, `hT`
gives the records `r'` after the leaf, the blocks being filled `pad'`, the same blocks in all. -/
theorem a_leaf (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {r r' : ARecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 c (fun g d => AFacts rt σ0 m0 r pad g d ∧ Q g) g st) (hc : Std0 c = true) {Sy : SState}
    {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hlim : ∀ s, AAt r st.data.dmem (fr0 m0) s → ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions (pad ++ s.blocks r) a)
    (hT : ∀ σ s, RtOk rt σ0 m0 σ st.data → σ.live.Perm ((pad ++ s.blocks r) ++ σ0.live) →
      (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st.data x.1 x.2) → AAt r st.data.dmem (fr0 m0) s →
      (∀ a, ¬InLim (c.envAt k g st.data) lim a → d1.dmem.get? a = st.data.dmem.get? a) →
      ∃ s', AAt r' d1.dmem (fr0 m0) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    AFacts rt σ0 m0 r' pad' g d1 := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  beta_reduce at hperm hnb
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  obtain ⟨s', hat', hp⟩ := hT σ s hrt hperm hnb hat fun a h => hs1 a h
  refine ⟨hm.df.trans hdf, hP, σ, s', RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ?_,
    hperm.trans (hp.append_right σ0.live), fun x hx => (hnb x (hp.symm.mem_iff.mp hx)).kept hk1, hat'⟩
  rcases hlim s hat ha with h | ⟨x, hx, hxa⟩
  · exact ⟨(frame_write hpre hS hA hc h).1.not_own hrt, (frame_write hpre hS hA hc h).2.2⟩
  · exact safe_live hrt (hperm.mem_iff.mpr (List.mem_append_left _ hx)) hxa

/-- **A's facts across a leaf that keeps the records**: it writes the frame (but not the records' bytes) and the
blocks it is filling. -/
theorem AFacts.leafKeep (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 c (fun g d => AFacts rt σ0 m0 r pad g d ∧ Q g) g st) (hc : Std0 c = true) {Sy : SState}
    {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) :
    AFacts rt σ0 m0 r pad g d1 := by
  have hs1 := hm.sameOutside_within hA.wf hw
  refine a_leaf (r' := r) (pad' := pad) hpre hS hA hc hm hw
    (fun _ _ a ha => (hlim ha).imp id fun ⟨x, hx, hxa⟩ => ⟨x, List.mem_append_left _ hx, hxa⟩)
    fun σ s hrt hperm hnb hat _ => ⟨s, hat.move (fun p hp => hs1 p fun h => ?_) fun q hq =>
      untouched_same hm (frame_region hA hc) (hrec2 q hq) (List.all_eq_true.mp hun q hq), .refl _⟩
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (s.blocks r) a := by
    intro a h hin
    obtain ⟨y, hy, hya⟩ := hin
    rcases hlim h with h | ⟨x, hx, hxa⟩
    · exact (blk_safe (S := S) hpre (L := pad ++ s.blocks r) hnb ⟨y, List.mem_append_right _ hy, hya⟩).1
        (frame_write hpre hS hA hc h).1
    · have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  exact hmiss h hp

/-- **A's facts without the callee's words**: the records but `ws`. -/
theorem AFacts.dropWs {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : AFacts rt σ0 m0 r pad g d) : AFacts rt σ0 m0 { r with ws := [] } pad g d := by
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := h
  exact ⟨hdf, hP, σ, s, hrt, hperm, hnb, ⟨hat.1, hat.2.1, hat.2.2.1, fun q hq => by cases hq⟩⟩

/-- **The columns' empty `Vec` a record**: a new block `b` of `24 * c` bytes, its capacity `c` at the frame's 1176 and
its pointer at 1184, becomes the columns' buffer. -/
theorem AFacts.toVec {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64} {c : Nat} (h : AFacts rt σ0 m0 r ((b, 24 * c) :: pad) g d) (hv : r.vec = false)
    (hc : UsizeAt d.dmem (off (fr0 m0) 1176) c) (hpt : UsizeAt d.dmem (off (fr0 m0) 1184) b.toNat)
    (hc0 : 0 < c) (hc63 : c < 2 ^ 63) (hal : b.toNat % 8 = 0) :
    AFacts rt σ0 m0 { r with vec := true, n := 0 } pad g d := by
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := h
  have hbl : (AShape.blocks { r with vec := true, n := 0 } ⟨⟨c, b⟩, [], s.pend⟩) =
      (b, 24 * c) :: s.pend.flatMap (·.block 1) := by
    simp [AShape.blocks, Buf.block, Nat.pos_iff_ne_zero.mp hc0]
  have hbr : s.blocks r = s.pend.flatMap (·.block 1) := by simp [AShape.blocks, hv]
  have hp : ((b, 24 * c) :: pad ++ s.blocks r).Perm (pad ++ AShape.blocks { r with vec := true, n := 0 }
      ⟨⟨c, b⟩, [], s.pend⟩) := by
    rw [hbl, hbr]
    exact List.perm_middle.symm
  have hnz : b ≠ 0 := (hrt.1.2.1.2.2 (b, 24 * c) (hperm.mem_iff.mpr (by simp))).2.2.1
  refine ⟨hdf, hP, σ, ⟨⟨c, b⟩, [], s.pend⟩, hrt, hperm.trans (hp.append_right _),
    fun x hx => hnb x (hp.symm.mem_iff.mp hx), fun _ => ⟨⟨hc, hpt, by simp, hc63, hnz, hal⟩, by simp,
      fun i h => by simp at h⟩, hat.2.1, hat.2.2.1, hat.2.2.2⟩

/-- **A's facts across a step that writes nothing.** -/
theorem AFacts.same {r : ARecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : AFacts rt σ0 m0 r pad g d) (hs : SameOutside d.dmem d'.dmem fun _ => False)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : AFacts rt σ0 m0 r pad g d' := by
  obtain ⟨hdf0, hP, σ, s, hrt, hperm, hnb, hat⟩ := h
  exact ⟨hdf.trans hdf0, hP, σ, s, RtOk.write hrt hs hk (HoleKept.of_sameOutside hs fun _ h => h.elim)
      fun a h => h.elim, hperm, fun x hx => (hnb x hx).kept hk,
    hat.move (fun p _ => hs p id) fun q _ i _ => hs _ id⟩

/-! ## A runtime call -/

/-- **A call into the runtime from a cut `A` of A to `B`**, the callee entered at the frame's base: `g_callG` over
A's records. -/
theorem a_call {l : Label} {Pc : RtState → AShape → MachineData → Prop}
    {Qc : RtState → AShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {r rk r' : ARecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : AFacts rt σ0 m0 r (padF g) g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46) → gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ s.blocks r) ++ σ0.live) →
      (∀ x ∈ padF g ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      AAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, AAt r st1.data.dmem (fr0 m0) s → ∃ sk gone Y, AAt rk st1.data.dmem (fr0 m0) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧
      (∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
        ∀ i < sz, InRegions (padF g ++ (Y ++ sk.blocks rk)) (b + BitVec.ofNat 64 i)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) ∨ InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem (padF g ++ Y) → AAt rk d2.dmem (fr0 m0) sk →
          ∃ s', AAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => AFacts rt σ0 m0 r' (padF g') g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := hF
  beta_reduce at hperm hnb
  obtain ⟨sk, gone, Y, hsk, hsplit, hbK, hQ'⟩ := hQ s hat
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  -- the blocks: `gone`, and the others `K`
  let K := padF g ++ (Y ++ sk.blocks rk)
  have hLK : (padF g ++ s.blocks r).Perm (gone ++ K) := List.perm_iff_count.mpr fun a => by
    have := hsplit.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hpermK : σ.live.Perm ((gone ++ K) ++ σ0.live) := hperm.trans (hLK.append_right _)
  have hnbK : ∀ x ∈ gone ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hLK.mem_iff.mpr hx)
  have hliveK : ∀ x ∈ gone ++ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (gone ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermK
  have hnw : ∀ x ∈ gone ++ K, NoWrap x.1 x.2 := fun x hx => (hnbK x hx).2.1
  have hgoneK : ∀ {a}, InRegions gone a → ¬InRegions K a := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
      (hnw y (List.mem_append_right _ hy)) hxa hya
  have hgoneB : ∀ {a}, InRegions gone a → (σ0.own a ∨ Unm m0 a) ∧ ¬Mine σ0 S m0 a := fun ⟨x, hx, hxa⟩ =>
    have h := newBlk_byte (S := S) hnbK ⟨x, List.mem_append_left _ hx, hxa⟩
    ⟨h.1, h.2.2.1⟩
  have hWr : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a →
      (rspOf m0).toNat - 2064 + w.1 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + w.1 + w.2 := fun hw h => by
    have := hws _ hw
    rwa [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at h
  have hWm : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a → Mine σ0 S m0 a :=
    fun hw h => by
      obtain ⟨h1, h2⟩ := hWr hw h
      have := hws _ hw
      exact (frame_byte hpre hS (by omega) (by omega)).1
  have hcl : ∀ a, (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) →
      InLim (A.envAt k g st.data) (ws.map fun w => (0, w.1, w.1 + w.2)) a := fun a ⟨w, hw, h⟩ => by
    obtain ⟨h1, h2⟩ := hWr hw h
    exact ⟨(0, w.1, w.1 + w.2), List.mem_map.mpr ⟨w, hw, rfl⟩, fr0 m0, 2072, hb0, by simp only; omega,
      by simp only; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ s) (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf) rfl
    (σ := σs) (res := res) (resM := [])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ InRegions gone a)
    (H' := Hp σ0 m0) (P' := fun g' d => AFacts rt σ0 m0 r' (padF g') g' d ∧ Q g') hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, G, hpost, hGw, hGo, hsw, hH, hdf2, hhk, hext⟩ := hQ' σ st2.data hq
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact (hk0.isNoneRt h')
    · by_cases hg : InRegions gone a
      · exact (hgoneB hg).1
      · exact absurd h (hGo a h' hg)
  have hKG : ∀ {a}, InRegions K a → ¬G a := fun hK hG => by
    rcases hGw _ hG with ⟨w, hw, h⟩ | h
    · obtain ⟨y, hy, hya⟩ := hK
      exact (newBlk_byte (S := S) hnbK ⟨y, List.mem_append_right _ hy, hya⟩).2.2.1 (hWm hw h)
    · exact hgoneK h hK
  have hagK : Agree st1.data.dmem st2.data.dmem K := fun a ha => hpost.2.2.2.1 a fun h => by
      obtain ⟨y, hyK, hya⟩ := ha
      have hyl := hliveK y (List.mem_append_right _ hyK)
      rcases h with h | h | h | h
      · exact (safe_live hrt hyl hya).1 h
      · exact (blk_safe (S := S) hpre hnbK ⟨y, List.mem_append_right _ hyK, hya⟩).2
          (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1
      · exact hKG ⟨y, hyK, hya⟩ h
      · have := (newBlk_byte (S := S) hnbK ⟨y, List.mem_append_right _ hyK, hya⟩).2.2.2
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hat2 : AAt rk st2.data.dmem (fr0 m0) sk := by
    refine hsk.move (hagK.mono fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
      fun q hq i hi => hpost.2.2.2.1 _ fun h => ?_
    have hq2 := hrec2 q hq
    have hmine : Mine σ0 S m0 (off (fr0 m0) q.1 + BitVec.ofNat 64 i) := by
      rw [off, addr_add]
      exact frame_mine hpre hS (by omega)
    rcases h with h | h | h | h
    · exact hmine.not_own hrt h
    · exact (callee_out hpre hSr hrsp1 h).2 hmine rfl
    · rcases hGw _ h with ⟨w, hw, h⟩ | h
      · obtain ⟨h1, h2⟩ := hWr hw h
        rw [off, addr_add, frame_off hpre hS (by omega)] at h1 h2
        rcases hrec q hq w hw with h' | h' <;> omega
      · exact (hgoneB h).2 hmine
    · have := hk0.getRt hmine.not_own0 hmine.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨s', hat', hs'⟩ := hext (hagK.mono fun x h => by
    simp only [K, List.mem_append] at h ⊢; tauto) hat2
  obtain ⟨old, new, X, hs0, hgo, hbs⟩ := hsw
  have hsw : SwapLive σ σ' gone bs := SwapLive.of_count (fun b => by
      have := (hs0.count b).1
      rw [hgo.count_eq, hbs.count_eq, List.count_append, List.count_append]
      omega) fun b => by
    rw [hpermK.count_eq, List.count_append, List.count_append]
    omega
  obtain ⟨rest, hr1, hr2⟩ := hsw
  have hrest : rest.Perm (K ++ σ0.live) :=
    (List.perm_append_left_iff gone).mp (hr1.symm.trans (hpermK.trans (List.Perm.of_eq (List.append_assoc _ _ _))))
  have hperm2 : σ'.live.Perm (padF g ++ s'.blocks r' ++ σ0.live) := by
    refine (hr2.trans ((List.Perm.refl bs).append hrest)).trans (List.perm_iff_count.mpr fun a => ?_)
    have := hs'.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hXr : ∀ (r0 : Nat) (b : BitVec 64) (sz : Nat), (A.envAt k g st.data).regions[r0]? = some (b, sz) →
      ∀ i < sz, ¬InRegions gone (b + BitVec.ofNat 64 i) := fun r0 b sz hb i hi hX => by
    have hb' : (A.regions g)[r0]? = some (b, sz) := hb
    by_cases hrb : r0 ∈ A.born
    · exact hgoneK hX (hbK r0 hrb b sz hb' i hi)
    · have hlt := regions_lt (B := A.toCut) hb'
      have := List.all_eq_true.mp hbn r0 (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      rcases this with (h | h) | h
      · exact hrb h
      · exact (hgoneB hX).2 (reg_mine hpre hS hA hA0 h hb i hi)
      · exact (hgoneB hX).2 (labG_mine hpre hA hAl hAr h hb' i hi)
  obtain ⟨hce, hfr2, hal, hbd, hcov⟩ := g_after hpre hSr hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hk1 hrsp1 hrt
    hpost hliveK hnbK (fun j hj b sz hb i hi => by
      obtain ⟨x, hx, hxa⟩ := hbK j hj b sz hb i hi
      exact ⟨x, List.mem_append_right _ hx, hxa⟩)
    (X := InRegions gone) (fun a h => (hgoneB h).1) hXr
    (fun a h => (hGw a h).imp (hcl a) id) hcv (hg st2.data 17 (by omega)) (hg st2.data 46 (by omega))
  refine ⟨hce, (fun c hc => by cases hc), hfr2, hal, hbd, hcov, ?_, hQg st2.data⟩
  show AFacts rt σ0 m0 r' (padF _) _ st2.data
  rw [hpad st2.data]
  refine ⟨hdf2, (hg st2.data 22 (by omega)).trans hP, σ', s', hrt2, hperm2, fun x hx => ?_, hat'⟩
  refine newBlk_live hrt2 (hperm2.mem_iff.mpr (List.mem_append_left _ hx)) fun i hi => ?_
  have hx' : x ∈ K ∨ x ∈ bs := by
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    have := hs'.mem_iff.mp hx
    simp only [List.mem_append] at this
    rcases this with h | h | h
    · exact .inr h
    · exact .inl (List.mem_append_right _ (List.mem_append_left _ h))
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ h))
  rcases hx' with hx' | hx'
  · exact ((hnbK x (List.mem_append_right _ hx')).2.2 i hi).1
  · rcases hH x hx' i hi with h | h | h
    · exact hrt.2 _ h
    · exact hk0.isNoneRt h
    · exact (hgoneB h).1

/-! ## `malloc` -/

/-- **`malloc(sz)` from a cut `A` of A to `B`**, its result the ghost `j` at `B`: `AMal`, the block null or a new
one besides `padF g`. The size is RDI's value at the call. -/
theorem a_malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {r : ARecs} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hF : AFacts rt σ0 m0 r (padF g) g st1.data)
    (hbl : ∀ s, AAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B A.rs.length Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi1 : (reg st1.data .rdi).toNat = sz)
    (hsz : 0 < sz) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46) → gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g' d => AMal rt σ0 m0 r (padF g') j sz g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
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
  have hL : ∀ x ∈ padF g ++ s.blocks r, x ∈ σ.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_left _ hx)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ)
    ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk0 hrt, by rw [hrdi1]; exact hsz, hdf⟩ rfl
    (σ := σs) (res := [(.rax, j)]) (resM := []) (p := A.rs.length) (lim := lim) (clim := [])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ False)
    (H' := Hp σ0 m0) (P' := fun g' d => AMal rt σ0 m0 r (padF g') j sz g' d ∧ Q g') hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  rw [hrdi1] at hal
  have hpost := hal.1
  obtain ⟨hrt2, hnb2, hag, hsame⟩ := stage_post hpre hSr hrt hrsp1 hk0 hpost hal.2.2 (fun a h => h.elim)
    (fun a h => h.elim) hnb
  have hat2 : AAt r st2.data.dmem (fr0 m0) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq =>
      hsame q.1 q.2 (hrec2 q hq) fun i hi h => h
  obtain ⟨hce, hfr, hal', hbd, hcov⟩ := g_after hpre hSr hA0 hB0 hAr (len10 hAr) (by rw [hBr, List.take_length])
    hAl hBal hBb hbn hA hk1 hrsp1 hrt hpost hL hnb (hbl s hat) (X := fun _ => False) (fun _ h => h.elim)
    (fun _ _ _ _ _ _ h => h) (clim := []) (fun a h => h.elim) hcv (hg st2.data 17 (by omega))
    (hg st2.data 46 (by omega))
  have hP' : gC σs [(.rax, j)] [] (A.envAt k g st.data) st2.data 22 = 0 := (hg st2.data 22 (by omega)).trans hP
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd, hcov, ?_, hQ st2.data⟩
  unfold AMal AFacts Stage
  simp only [hj st2.data, hpad st2.data]
  rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · exact .inl ⟨h0, hdf2, hP', σ', s, hrt2, by rw [hl2]; exact hperm, hnb2, hat2⟩
  · refine .inr ⟨h0, fun h8 => hal8 3 (by decide) h8, hdf2, hP', σ', s, hrt2, ?_, fun x hx => ?_, hat2⟩
    · rw [hl2]
      simp only [List.append_assoc, List.cons_append] at hperm ⊢
      exact (hperm.cons _).trans List.perm_middle.symm
    · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hnb2 x (List.mem_append_left _ hx)
      · exact newBlk_of_handed_rt hk0 hrt.2 hH
      · exact hnb2 x (List.mem_append_right _ hx)

/-! ## A block `malloc` handed out, as a region -/

/-- **The block `malloc` handed out, region `p` of `B`**: G's `g_blk` over A's records. -/
theorem a_blk (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) (hAl : LabsOk A = true) (hbn : BornG A = true)
    {r : ARecs} {pad : List (BitVec 64 × Nat)} {j sz : Nat}
    (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ A.rs, 0 < q.2 ∨ q = (22, 0)) (hsz : 0 < sz)
    (hBd : ∀ q ∈ A.dirty, q ∈ B.dirty) {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 A (fun g d => AMal rt σ0 m0 r pad j sz g d ∧ Q g) g st) (hnz : g j ≠ 0)
    (hbl : ∀ s, AAt r st.data.dmem (fr0 m0) s → ∀ j' ∈ A.born, ∀ b sz', (A.regions g)[j']? = some (b, sz') →
      ∀ i < sz', InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B A.rs.length Sy [] = true)
    (hw : writesWithin Sy [] = true) :
    AtT k S σ0 m0 B (fun g' d => AFacts rt σ0 m0 r (pad ++ [(g j, sz)]) g' d ∧ Q g')
      (gOf [] (A.envAt k g st.data)) st' := by
  have hF := (hA.p.1.resolve_left fun h => hnz h.1).2.2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hs' : SameOutside st.data.dmem st'.data.dmem fun _ => False := fun a _ => hs a fun ⟨q, hq, _⟩ => by cases hq
  have hF' := hF.same hs' hk hm.df
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := hF
  beta_reduce at hperm hnb
  have hpw := live_pairwise hrt hperm
  -- the result's buffer's base: `0` before it is there
  have h22 : Apart (g j) sz (g 22) 0 := by
    rw [hP]
    exact .inr (by simp)
  have hnew := hnb (g j, sz) (by simp)
  have hlen10 : 10 ≤ A.rs.length := by
    have := congrArg List.length hAr
    rw [List.length_take] at this
    have h10 : (rsGb buf).length = 10 := rfl
    omega
  have hreg : ∀ r', r' < A.rs.length → (B.regions g)[r']? = (A.regions g)[r']? := fun r' hr' => by
    rw [Cut.regions_get, Cut.regions_get, hBr, List.getElem?_append_left hr']
  have hbp : (B.regions g)[A.rs.length]? = some (g j, sz) := by
    rw [Cut.regions_get, hBr, List.getElem?_append_right (le_refl _)]
    simp
  -- the block's bytes are in none of `A`'s regions
  have hout : ∀ r2 b2 n2, (A.regions g)[r2]? = some (b2, n2) → ∀ i < sz, ∀ i2 < n2,
      g j + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 i2 := fun r2 b2 n2 hb2 i hi i2 hi2 he => by
    by_cases hrb : r2 ∈ A.born
    · obtain ⟨x, hx, hxa⟩ := hbl s hat r2 hrb b2 n2 hb2 i2 hi2
      have hp := List.pairwise_append.mp hpw
      have hap : Apart (g j) sz x.1 x.2 := by
        rcases List.mem_append.mp hx with hx | hx
        · have := (List.pairwise_append.mp hp.1).2.2 x hx (g j, sz) (List.mem_singleton_self _)
          dsimp only at this ⊢
          unfold Apart at this ⊢
          omega
        · exact hp.2.2 (g j, sz) (by simp) x hx
      exact apart_ne (x := (g j, sz)) hap hnew.2.1
        (hnb x ((List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
          (List.mem_append_right _))).2.1
        ((inRange_iff hnew.2.1).mpr (range_of_addr hnew.2.1 hi)) (he ▸ hxa)
    · have hlt := regions_lt (B := A.toCut) hb2
      have := List.all_eq_true.mp hbn r2 (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      have hmine : Mine σ0 S m0 (b2 + BitVec.ofNat 64 i2) := by
        rcases this with (h | h) | h
        · exact absurd h hrb
        · exact reg_mine (d := st.data) hpre hS hA hA0 h hb2 i2 hi2
        · exact labG_mine hpre hA hAl hAr h hb2 i2 hi2
      exact NewBlk.not_mine hnew hi (he ▸ hmine)
  have hbd := alignedG_ok (k := k) (d := st'.data) (g := gOf [] (A.envAt k g st.data)) hpre hS hB0
    (by rw [hBr, List.take_append_of_le_length hlen10]; exact hAr) (base0 hA hA0).1 (g46_label hA hAl hAr)
  refine hA.next hm hpc hok (fresh2_new (by rw [hBr]; simp) hBborn hbp (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_) (by rw [hBal]; exact fun q hq => by cases hq)
    (by rw [hBb]; exact hbd) (fun a h => ?_) ⟨hF', hA.p.2⟩
  · rw [show gOf [] (A.envAt k g st.data) = g from funext fun _ => rfl] at hb2
    have hr2 : r2 < A.rs.length := by
      have := regions_lt (B := B.toCut) hb2
      rw [hBr, List.length_append] at this
      simp at this
      omega
    rw [hreg r2 hr2] at hb2
    have hb2' := hb2
    rw [Cut.regions_get] at hb2'
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb2'
    cases hqe
    rcases hpos q (List.mem_of_getElem? hq) with hn2 | rfl
    · exact apart_of_pt hsz hn2 (hout r2 _ _ hb2)
    · exact h22
  · rcases (hnew.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rcases h with ⟨q, hq, b, sz', hb, h1, h2⟩ | h
    · refine .inl ⟨q, hBd q (by simpa using hq), b, sz', ?_, h1, h2⟩
      have hb' : (A.regions g)[q.1]? = some (b, sz') := hb
      exact (hreg q.1 (regions_lt (B := A.toCut) hb')).trans hb'
    · exact .inr h


/-! ## An edge -/

/-- **An edge from a cut `A` of A to a cut `B` that keeps `A`'s first `p` regions**, `B`'s ghosts the edge's
(`gOf σ`): G's `g_edge` over A's records. -/
theorem a_edgeS {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {r : ARecs} {pad : List (BitVec 64 × Nat)}
    (hF : AFacts rt σ0 m0 r pad g st.data)
    (hbl : ∀ s, AAt r st.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σ [] A B 10) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (gOf σ (A.envAt k g st.data)) st'.data) :
    AtT k S σ0 m0 B P (gOf σ (A.envAt k g st.data)) st' := by
  have hnew : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
      σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := by
    obtain ⟨-, -, σ, s, -, -, hnb, hat⟩ := hF
    intro j hj b sz hb i hi
    exact (newBlk_byte (S := S) hnb (hbl s hat j hj b sz hb i hi)).1
  refine hA.next hm hpc hok (fresh2_none hBl)
    (by rw [hBal]; exact fun q hq => by cases hq) hbd (fun a h => ?_) (H' := Hp σ0 m0) (P' := P) hP
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcq
    rcases hcq with ⟨⟨hpq, hborn⟩, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hlt := regions_lt (B := A.toCut) hb'
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact .inr (hnew q.1 hborn b sz hb' i hi)
    · exact .inl (covered_spec (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inr h

/-- **An edge from a cut `A` of A to a cut `B` that keeps `A`'s first `p` regions** and the ghosts: `a_edgeS`. -/
theorem a_edge {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {r : ARecs} {pad : List (BitVec 64 × Nat)}
    (hF : AFacts rt σ0 m0 r pad g st.data)
    (hbl : ∀ s, AAt r st.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ s.blocks r) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σ [] A B 10) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st'.data)
    (hg : gOf σ (A.envAt k g st.data) = g := by exact funext fun _ => rfl) : AtT k S σ0 m0 B P g st' := by
  have h := a_edgeS hBl hBal hA hF hbl hm hpc hok hcv (by rw [hg]; exact hbd) (P := P) (by rw [hg]; exact hP)
  rwa [hg] at h

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
