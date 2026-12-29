module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Tail
import Elf.X64.Sym.Cfg.RtPost

/-!
# The tail of a `Flushes` method: `pair`

`tail_pair`: from a cut that holds the frame alone, the runtime's entry state `σA` (the entry's, or that with the
blocks moved in given back), the two new rows `Vec<Form>`s on the frame: `Flushes::pair` moves them into the
`Flushes`, and `Tail` holds at the cut that it returns to. `disj_mix`: the frame's ranges, the callee's stack, regions
of the entry and blocks that the function allocated are pairwise apart.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Bus.X64.LayoutTables.Tables (live_pairwise)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- A list of regions pairwise apart, none wrapping, reordered. -/
theorem disjoint_perm {L L' : List (BitVec 64 × Nat)} (h : Statement.TranscriptTier.Disjoint L) (hp : L.Perm L') :
    Statement.TranscriptTier.Disjoint L' :=
  ⟨fun r hr => h.1 r (hp.mem_iff.mpr hr), (hp.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp h.2⟩

/-- An old buffer's first bytes, as at the entry. -/
theorem bytesOf_old {d0 d1 : DataMem} {b : Buf} {l : Nat} (hl : l ≤ b.cap)
    (hk : ∀ i < 24 * b.cap, l ≠ 0 → d1.get? (b.ptr + BitVec.ofNat 64 i) = d0.get? (b.ptr + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d1 b.ptr (24 * l) = NativeRustcX64.bytesOf d0 b.ptr (24 * l) := by
  unfold NativeRustcX64.bytesOf
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [hk i (by omega) (by omega)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 σA σ1 : RtState} {m0 d1 : MachineData} {R : Rw}

/-- **The frame's ranges, the callee's stack, regions of the entry and blocks the function allocated** are pairwise
apart, none wrapping: `callee_env` with the regions `E`, off the entry's stack, data memory then and none of them the
runtime's then. -/
theorem disj_mix (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {d0 : MachineData} (hrt : RtOk rt σ0 m0 σ1 d1) (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) {N : List (BitVec 64 × Nat)}
    (hN : ∀ x ∈ N, x ∈ σ1.live ∧ NewBlk σ0 m0 σ1 d0 x.1 x.2 ∧ 0 < x.2) (hkb : Kept d0.dmem d1.dmem)
    (hNp : N.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) {E : List (BitVec 64 × Nat)}
    (hE : ∀ e ∈ E, LabOk σ0 S m0 e ∧ 0 < e.2) (hEp : E.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    Statement.TranscriptTier.Disjoint (frameAreas F m0 ws ++ stackRegion d1 Sr :: (E ++ N)) := by
  obtain ⟨-, -, -, hD⟩ := callee_env hC hSr hrsp hrt hk hws hwp hN hkb hNp
  have hD2 := List.pairwise_append.mp hD.2
  have hsN := List.pairwise_cons.mp hD2.2.1
  -- the entry's regions against the others
  have hEF : ∀ e ∈ E, ∀ a ∈ frameAreas F m0 ws, Apart a.1 a.2 e.1 e.2 := fun e he a ha => by
    unfold frameAreas at ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    exact Tables.apart_symm (apart_frame_off hC (hE e he).1.2.1 (hws w hw).2.2 (hws w hw).2.1)
  have hES : ∀ e ∈ E, Apart (stackRegion d1 Sr).1 (stackRegion d1 Sr).2 e.1 e.2 := fun e he =>
    Tables.apart_symm (offStack_callee hC hSr hrsp (hE e he).1.2.1).2
  have hEN : ∀ e ∈ E, ∀ x ∈ N, Apart e.1 e.2 x.1 x.2 := fun e he x hx =>
    newBlk_apart_entry (hN x hx).2.1 (hN x hx).2.2 (hE e he).2 (hE e he).1.1 (hE e he).1.2.2
  refine ⟨fun r hr => ?_, List.pairwise_append.mpr ⟨hD2.1, List.pairwise_cons.mpr ⟨fun y hy => ?_,
    List.pairwise_append.mpr ⟨hEp, hNp, hEN⟩⟩, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hD.1 r (List.mem_append_left _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hD.1 _ (List.mem_append_right _ (List.mem_cons_self ..))
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hE r hr).1.2.1.1
        · exact hD.1 r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · rcases List.mem_append.mp hy with hy | hy
    · exact hES y hy
    · exact hsN.1 y hy
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hD2.2.2 a ha _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hEF b hb a ha
      · exact hD2.2.2 a ha b (List.mem_cons_of_mem _ hb)

/-- **The state `σA` that the method's cuts use before `pair`**: the entry's, or that with blocks moved in given back;
`gA` the blocks moved in that it has not given back. -/
structure Rw.Pre (R : Rw) (σ0 σA : RtState) (gA : List (BitVec 64 × Nat)) : Prop where
  up : ∀ p, σ0.own p → σA.own p
  own : ∀ p, σA.own p → σ0.own p ∨ InRegions R.gone p
  live : σA.live.Perm (R.old ++ gA ++ (R.X σ0).live)
  sub : ∀ x ∈ gA, x ∈ R.gone
  not : ∀ p, InRegions (R.old ++ gA) p → ¬σA.own p
  thr : SameThreads σ0 σA

/-- With nothing given back, the entry's state. -/
theorem Rw.Ok.pre0 (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) : R.Pre σ0 σ0 R.gone :=
  ⟨fun _ h => h, fun _ h => .inl h, hO.perm, fun _ h => h, fun _ hp => (hO.blk_byte hC hp).1.2.1, rfl, rfl⟩

omit [Host] in
/-- `σA`'s memory is in `Rw.X`'s. -/
theorem Rw.Pre.toX {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) {p : BitVec 64} (h : σA.own p) :
    (R.X σ0).own p :=
  (hP.own p h).imp id fun ⟨x, hx, hin⟩ => ⟨x, List.mem_append_right _ hx, hin⟩

/-- The frame's context for `σA`. -/
theorem Rw.Pre.ctx {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0)
    (hC : Ctx F S [] σ0 m0) : Ctx F S [] σA m0 :=
  ⟨hC.stk, fun p hs ho => (hO.ctx0 hC).own p hs (hP.toX ho), hC.got, hC.hS,
    fun _ h => (not_inRegions_nil h).elim⟩

/-- A byte of the `Flushes`, of an old buffer or of `gA` is the function's to read. -/
theorem Rw.Pre.mine {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    {p : BitVec 64} (hp : InRegions ((R.a, 48) :: (R.old ++ gA)) p) : Mine [] σA S m0 p := by
  obtain ⟨x, hx, hin⟩ := hp
  rcases List.mem_cons.mp hx with rfl | hx
  · have h := hO.self_mine hC hin
    exact ⟨h.1, fun ho => h.2.1 (hP.toX ho), h.2.2⟩
  · have h := (hO.blk_byte hC (p := p) ⟨x, by
      rcases List.mem_append.mp hx with hx | hx
      exacts [List.mem_append_left _ hx, List.mem_append_right _ (hP.sub x hx)], hin⟩).1
    exact ⟨h.1, hP.not p ⟨x, hx, hin⟩, h.2.2⟩

/-- **A cut that holds the frame alone, in the tail's outer memory.** -/
theorem at_tail {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    {c : Cut2} (hc : FrameCut F c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σA S m0) (Hp σA m0) c P g st (rtRel σA.own)) :
    AtTail k F S σ0 m0 R c P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt fun _ h => hP.toX h, hA.frame.mono fun a h => ?_,
    fun r b n hr _ i hi ho => ?_, (fun r hr => by rw [hc.born] at hr; cases hr), hA.p⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.imp_left hP.toX))
    · exact .inr (.inr (.inl (h.imp hP.toX (Or.imp_right fun h => (not_inRegions_nil h).elim))))
    · exact .inr (.inr (.inr h))
  · have hCx := hO.ctx hC
    rcases hc.region hA hO.slot hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmn⟩
    · exact (frame_ok hCx (frame_in hCx hi).1 (frame_in hCx hi).2).2.2 ho
    · exact (hmn i hi).not_out hCx ho

/-- **`pair`'s precondition** at a callee entered at the frame's base: the `Flushes` as at the entry, the two rows
24 bytes each on the frame. -/
theorem pair_pre {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0) (hk0 : KeptRel (rtRel σA.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σA m0 σ1 d1) (hkm : KeptMine σA S m0 d1) (hlive : ∀ x ∈ σA.live, x ∈ σ1.live)
    (hdf : d1.df = false) {oP oL : Nat} (hw : ∀ w ∈ [(oP, 24), (oL, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(oP, 24), (oL, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = R.a) (hrsi : reg d1 .rsi = frB F m0 + BitVec.ofNat 64 oP)
    (hrdx : reg d1 .rdx = frB F m0 + BitVec.ofNat 64 oL) : PairPre rt Sr σ1 R.bP R.bL R.lP R.lL d1 := by
  have hCA := hP.ctx hO hC
  have hF : Same m0.dmem d1.dmem R.a R.a 48 := fun i hi =>
    hkm _ (hP.mine hO hC ⟨_, List.mem_cons_self, inRange_add hi⟩)
  have hoA : ∀ {r : BitVec 64 × Nat}, LabOk σ0 S m0 r → (∀ p, InRange r.1 r.2 p → ¬σA.own p) → LabOk σA S m0 r :=
    fun h hn => ⟨h.1, h.2.1, fun i hi => hn _ (inRange_add hi)⟩
  have hE : ∀ e ∈ (R.a, 48) :: R.old, LabOk σA S m0 e ∧ 0 < e.2 := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hoA hO.self fun p hp => (hP.mine hO hC ⟨_, List.mem_cons_self, hp⟩).2.1, Nat.succ_pos 47⟩
    · exact ⟨hoA (hO.blk e (List.mem_append_left _ he)) fun p hp => hP.not p ⟨e, List.mem_append_left _ he, hp⟩,
        hO.pos e (List.mem_append_left _ he)⟩
  have hEp : ((R.a, 48) :: R.old).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    hO.pw.sublist (List.Sublist.cons_cons _ (List.sublist_append_left _ _))
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hCA hSr hrsp hrt hk0 hw hwp (bl := []) nofun (Kept.refl _)
    List.Pairwise.nil
  have hD := disj_mix hCA hSr hrsp hrt hk0 hw hwp (N := []) nofun (Kept.refl _) List.Pairwise.nil hE hEp
  have hfa : frameAreas F m0 [(oP, 24), (oL, 24)] = [(reg d1 .rsi, 24), (reg d1 .rdx, 24)] := by
    rw [hrsi, hrdx]; rfl
  rw [hfa] at hmapG hno hD
  unfold PairPre
  rw [hrdi]
  refine ⟨callee_rtPre_rt hCA hSr hrsp hk0 hrt, hdf, VecHdrAt.move hO.hdrP (hF.head (by omega)),
    VecHdrAt.move hO.hdrL (hF.sub (by omega)), hO.capP, hO.capL, fun b hb => ?_, (hmapG _ (List.mem_cons_self ..)).1,
    (hmapG _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1, ?_, fun p hp => ?_, hO.got⟩
  · have hl := hlive b (hP.live.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)))
    exact ⟨hl, (hrt.rtAt.2.1.2.2 b hl).1, (hrt.rtAt.2.1.2.2 b hl).2.1⟩
  · refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_append]
    omega
  · obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mine_not_own hrt (hP.mine hO hC ⟨_, List.mem_cons_self, hin⟩)
    · exact hno _ ⟨_, List.mem_cons_self .., hin⟩
    · exact hno _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hin⟩

/-- What `pair` writes besides the runtime's memory and its stack: the function's to read before. -/
theorem Rw.Pre.pair_mine {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0)
    (hC : Ctx F S [] σ0 m0) {p : BitVec 64} (h : InRange R.a 48 p ∨ InRegions R.old p) : Mine [] σA S m0 p :=
  hP.mine hO hC (h.elim (fun h => ⟨_, List.mem_cons_self, h⟩) fun ⟨x, hx, hin⟩ =>
    ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), hin⟩)

/-- **What `pair` keeps**: the blocks that the function allocated, `gA`, the frame. -/
theorem pair_keep {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0) (hkA : KeptRel (rtRel σA.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σA m0 σ1 d1) {N : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ N, NewBlk σA m0 σ1 d1 x.1 x.2)
    {σ2 : RtState} {d2 : MachineData} {Gr : BitVec 64 → Prop}
    (hpost : RtPostGive rt Sr σ1 σ2 (fun p => InRange R.a 48 p ∨ InRegions R.old p) Gr d1 d2) :
    Agree d1.dmem d2.dmem (N ++ gA) ∧ Same d1.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) := by
  have hCA := hP.ctx hO hC
  have hGm := fun {p} h => hP.pair_mine hO hC (p := p) h
  have keep : ∀ p, ¬σ1.own p → ¬scratch d1 Sr p → ¬(InRange R.a 48 p ∨ InRegions R.old p) →
      (d1.dmem.get? p).isSome → d2.dmem.get? p = d1.dmem.get? p := fun p h1 h2 h3 h4 =>
    hpost.frame p fun h => by
      rcases h with h | h | h | h
      exacts [h1 h, h2 h, h3 h, by rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4]
  refine ⟨fun p ⟨x, hx, hin⟩ => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hn, h1, h2, h3⟩ := newBlk_byte hCA hnb ⟨x, hx, hin⟩
      exact keep p h1 (fun h => h2 (callee_out hCA hSr hrsp h).2.2)
        (fun h => hn.elim (hGm h).2.1 (hGm h).not_unm) h3
    · have hmn := hP.mine hO hC (p := p) ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), hin⟩
      have hxg := hP.sub x hx
      have hx' : x ∈ R.old ++ R.gone := List.mem_append_right _ hxg
      have hpw := List.pairwise_cons.mp hO.pw
      refine keep p (mine_not_own hrt hmn) (fun h => hmn.2.2.1 (callee_out hCA hSr hrsp h).2.2) (fun h => ?_)
        (hkA.getRt hmn.2.1 hmn.1)
      rcases h with h | ⟨y, hy, hya⟩
      · exact Tables.apart_ne (x := (R.a, 48)) (hpw.1 x hx') hO.self.2.1.1 (hO.blk x hx').2.1.1 h hin
      · exact Tables.apart_ne ((List.pairwise_append.mp hpw.2).2.2 y hy x hxg)
          (hO.blk y (List.mem_append_left _ hy)).2.1.1 (hO.blk x hx').2.1.1 hya hin
  · have hfb := frame_byte hCA hj
    exact keep _ (frame_not_own hCA hrt (frame_in hCA hj).1 (frame_in hCA hj).2) (frame_scratch hCA hSr hrsp hj)
      (fun h => (hGm h).2.2.1 (frame_stack hCA (frame_in hCA hj).1 (frame_in hCA hj).2)) (hkA.getRt hfb.2.1 hfb.1)

/-- **The runtime after `pair`**, for the state `Rw.X`. -/
theorem pair_rt {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hkA : KeptRel (rtRel σA.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σA m0 σ1 d1) {σ2 : RtState} {d2 : MachineData}
    (hpost : RtPostGive rt Sr σ1 σ2 (fun p => InRange R.a 48 p ∨ InRegions R.old p) (InRegions R.old) d1 d2)
    (hno : NotOwned σ2 [(R.a, 48)]) (hhk : HoleKept d1 d2) : RtOk rt (R.X σ0) m0 σ2 d2 := by
  refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk, hpost.threads.1.trans (hrt.threads.1.trans hP.thr.1),
    hpost.threads.2.trans (hrt.threads.2.trans hP.thr.2)⟩
  rcases hpost.owns a h with h' | h' | h' | ⟨x, hx, hin⟩
  · exact (hrt.own a h').imp_left hP.toX
  · exact (hkA.isNoneRt h').imp_left hP.toX
  · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h'⟩)
  · exact .inl (.inr ⟨x, List.mem_append_left _ hx, hin⟩)

omit [Host] in
/-- Memory of `σA`, or none at the entry, by where it comes from. -/
theorem Rw.Pre.src {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) {p : BitVec 64} (h : σA.own p ∨ Unm m0 p) :
    σ0.own p ∨ Unm m0 p ∨ InRegions R.gone p := by
  rcases h with h | h
  · rcases hP.own _ h with h | h
    exacts [.inl h, .inr (.inr h)]
  · exact .inr (.inl h)

/-- **Where a new buffer of `pair` comes from.** -/
theorem pair_src {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hkA : KeptRel (rtRel σA.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σA m0 σ1 d1) {σ2 : RtState} {d2 : MachineData} {b : BitVec 64 × Nat}
    (hH : Handed Sr σ1 σ2 (InRegions R.old) d1 d2 b.1 b.2) : ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) ∨
        InRegions (R.old ++ R.gone) (b.1 + BitVec.ofNat 64 i) := fun i hi => by
  have up : ∀ {p}, σ0.own p ∨ Unm m0 p ∨ InRegions R.gone p →
      σ0.own p ∨ Unm m0 p ∨ InRegions (R.old ++ R.gone) p := fun h =>
    h.imp_right (Or.imp_right fun ⟨x, hx, hin⟩ => ⟨x, List.mem_append_right _ hx, hin⟩)
  rcases (hH.2.2 i hi).1 with h | h | ⟨x, hx, hin⟩
  exacts [up (hP.src (hrt.own _ h)), up (hP.src (hkA.isNoneRt h)), .inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩)]

/-- **A buffer's old rows and its new one**, from the bytes that `pair` states. -/
theorem pair_row {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    (hkA : KeptRel (rtRel σA.own) m0.dmem d1.dmem) (hkm : KeptMine σA S m0 d1) {d2 : MachineData} {b b' : Buf}
    {l o : Nat} (hb : ∀ x ∈ b.block 24, x ∈ R.old) (hl : l ≤ b.cap) (ho : o + 24 ≤ F + 8)
    (hbt : BytesAt d2.dmem b'.ptr (NativeRustcX64.bytesOf d1.dmem b.ptr (24 * l) ++
      NativeRustcX64.bytesOf d1.dmem (frB F m0 + BitVec.ofNat 64 o) 24)) {fs : List FormRs} {sh : FormsShape}
    (hf : FormsAt d1.dmem (frB F m0 + BitVec.ofNat 64 o) fs sh) (hag : Agree d1.dmem d2.dmem sh.blocks) :
    BytesAt d2.dmem b'.ptr (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l)) ∧
      FormsAt d2.dmem (off b'.ptr (24 * l)) fs sh := by
  have hCA := hP.ctx hO hC
  constructor
  · have hx : 0 < b.cap → (b.ptr, 24 * b.cap) ∈ R.old := fun h0 => hb _ (by
      simp [Buf.block, show b.cap ≠ 0 by omega])
    have hold := bytesOf_old (d0 := m0.dmem) (d1 := d1.dmem) (b := b) hl fun i hi hl0 =>
      hkm _ (hP.pair_mine hO hC (.inr ⟨(b.ptr, 24 * b.cap), hx (by omega), inRange_add hi⟩))
    rw [← hold]
    exact bytesAt_left hbt
  · refine FormsAt.move hf (fun i hi => get?_of_bytesOf hbt (fun j hj => ?_) i hi) hag
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hfb := frame_byte hCA (j := o + j) (by omega)
    exact hkA.getRt hfb.2.1 hfb.1

omit [Host] in
/-- **The live blocks after `pair`.** -/
theorem pair_live {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) {σ2 : RtState}
    {Nw Fr Br : List (BitVec 64 × Nat)} (hsw : SwapLive σ1 σ2 R.old Nw) (hperm : σ1.live.Perm (Fr ++ Br ++ σA.live)) :
    σ2.live.Perm (Nw ++ Fr ++ (Br ++ gA) ++ (R.X σ0).live) := by
  refine List.perm_iff_count.mpr fun a => ?_
  have h1 := (hsw.count a).1
  have h2 := hperm.count_eq a
  have h3 := hP.live.count_eq a
  generalize (R.X σ0).live = L at h3 ⊢
  simp only [List.count_append] at h1 h2 h3 ⊢
  omega

/-- **The tail's facts after `pair`.** -/
theorem pair_tail {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0) (hkA : KeptRel (rtRel σA.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σA m0 σ1 d1) {oP oL : Nat}
    (hoP : oP + 24 ≤ F + 8) (hoL : oL + 24 ≤ F + 8) (hrdi : reg d1 .rdi = R.a)
    (hrsi : reg d1 .rsi = frB F m0 + BitVec.ofNat 64 oP)
    (hrdx : reg d1 .rdx = frB F m0 + BitVec.ofNat 64 oL) {sP sL : FormsShape} {Br : List (BitVec 64 × Nat)}
    (hperm : σ1.live.Perm ((sP.blocks ++ sL.blocks) ++ Br ++ σA.live))
    (hnb : ∀ x ∈ (sP.blocks ++ sL.blocks) ++ Br, NewBlk σA m0 σ1 d1 x.1 x.2)
    (hfP : FormsAt d1.dmem (frB F m0 + BitVec.ofNat 64 oP) R.push sP)
    (hfL : FormsAt d1.dmem (frB F m0 + BitVec.ofNat 64 oL) R.pull sL) (hkm : KeptMine σA S m0 d1)
    {X' : MachineData → Prop} (hX' : ∀ d2 : MachineData, Agree d1.dmem d2.dmem (Br ++ gA) →
      Same d1.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) {d2 : MachineData}
    (hq : PairPost rt Sr σ1 R.bP R.bL R.lP R.lL d1 d2) :
    ∃ bP' bL' σ2, Tail rt σ0 m0 R bP' bL' sP sL (Br ++ gA) X' σ2 d2 := by
  obtain ⟨σ2, bP', bL', hpost, hvP, hvL, hcP, hcL, hbP, hbL, -, hswap, hhP, hhL, hno2, hdf2, hhk⟩ := hq
  rw [hrdi] at hvP hvL hno2 hpost
  rw [hrsi] at hbP
  rw [hrdx] at hbL
  obtain ⟨hag, hfrm⟩ := pair_keep hP hO hC hSr hrsp hkA hrt hnb hpost
  obtain ⟨hoP', hrP⟩ := pair_row hP hO hC hkA hkm (fun x hx => List.mem_append_left _ hx) hO.hdrP.2.2.2.1 hoP hbP hfP
    (hag.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  obtain ⟨hoL', hrL⟩ := pair_row hP hO hC hkA hkm (fun x hx => List.mem_append_right _ hx) hO.hdrL.2.2.2.1 hoL hbL hfL
    (hag.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  exact ⟨bP', bL', σ2,
    { rt := pair_rt hP hkA hrt hpost hno2 hhk
      df := hdf2
      hdrP := hvP
      hdrL := hvL
      capP := hcP
      capL := hcL
      oldP := hoP'
      oldL := hoL'
      rowP := hrP
      rowL := hrL
      live := pair_live hP hswap hperm
      srcP := hhP.imp_right fun h x hx => pair_src hP hkA hrt (h x hx)
      srcL := hhL.imp_right fun h x hx => pair_src hP hkA hrt (h x hx)
      srcF := fun x hx i hi => hP.src ((hnb x (List.mem_append_left _ hx)).2.2 i hi).1
      srcB := fun x hx i hi => (List.mem_append.mp hx).elim
        (fun hx => ((hnb x (List.mem_append_right _ hx)).2.2 i hi).1.imp_left hP.toX)
        fun hx => .inl (.inr ⟨x, List.mem_append_right _ (hP.sub x hx), inRange_add hi⟩)
      p := hX' _ (hag.mono fun x hx => (List.mem_append.mp hx).elim
        (fun hx => List.mem_append_left _ (List.mem_append_right _ hx)) fun hx => List.mem_append_right _ hx) hfrm }⟩

/-- **`pair`'s effect on the tail's outer memory.** -/
theorem pair_eff {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0)
    (hSr : Sr + F ≤ S) {A B : Cut2} (hAc : FrameCut F A) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtTail k F S σ0 m0 R A P0 g st)
    (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = frB F m0) (hrt : RtOk rt σA m0 σ1 d1)
    (hrdi : reg d1 .rdi = R.a) {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} {d2 : MachineData}
    (hq : PairPost rt Sr σ1 R.bP R.bL R.lP R.lL d1 d2) :
    CallEff (A.envAt k g st.data) (Out F R.xs (R.X σ0) S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ (InRange R.a 48 a ∨ InRegions R.old a) ∨ (d1.dmem.get? a).isNone) d1 d2
      (rtRel (R.X σ0).own) := by
  obtain ⟨σ2, bP', bL', hpost, -⟩ := hq
  rw [hrdi] at hpost
  have hCA := hP.ctx hO hC
  have hCx := hO.ctx hC
  refine CallEff.of_rt_give hpost (hA.kept.trans hk1) (fun a h => (hrt.own a h).imp_left hP.toX)
    (fun _ h => .inl (.inl h)) (fun a h => .inl (callee_out hCx hSr hrsp h).1) (fun a h => .inr h) (fun a h => ?_)
    (fun a h => ⟨.inr h, .inl (.inr (h.imp fun x hx => ⟨List.mem_append_left _ hx.1, hx.2⟩))⟩)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_)
  · rcases h with h | ⟨x, hx, hin⟩
    · exact .inl (.inr (.inr ⟨_, List.mem_singleton_self _, h⟩))
    · exact .inl (.inl (.inr ⟨x, List.mem_append_left _ hx, hin⟩))
  · rcases hAc.region hA hO.slot hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmn⟩
    · rcases h with h | h | h
      exacts [frame_not_own hCA hrt (frame_in hCA hi).1 (frame_in hCA hi).2 h, frame_scratch hCA hSr hrsp hi h,
        (hP.pair_mine hO hC h).2.2.1 (frame_stack hCA (frame_in hCA hi).1 (frame_in hCA hi).2)]
    · obtain ⟨h1, h2, h3, h4⟩ := hmn i hi
      rcases h with h | h | h | ⟨x, hx, hin⟩
      · exact (hrt.own _ h).elim (fun h => h2 (hP.toX h)) fun h => by
          unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1
      · exact h3 (callee_out hCx hSr hrsp h).2.2
      · exact h4 ⟨_, List.mem_singleton_self _, h⟩
      · exact h2 (.inr ⟨x, List.mem_append_left _ hx, hin⟩)

/-- **`Flushes::pair(self, &push, &pull)`**, from a cut `A` that holds the frame alone to `B`: the rows, at the frame's
`oP` and `oL`, become the `Flushes`' last ones. The method then owns `Br`, the other blocks it allocated, and `gA`. -/
theorem tail_pair (hpair : PairSpec rt Sr) {gA : List (BitVec 64 × Nat)} (hP : R.Pre σ0 σA gA) (hO : R.Ok σ0 S m0)
    (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} (hAc : FrameCut F A) (hBc : FrameCut F B) {p : Nat}
    (hBp : B.rs.length ≤ p)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σA S m0) (Hp σA m0) A P0 g st (rtRel σA.own)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call pairLabel B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true) {oP oL : Nat}
    (hw : ∀ w ∈ [(oP, 24), (oL, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(oP, 24), (oL, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrsp : rspOf st1.data = frB F m0) (hrdi : reg st1.data .rdi = R.a)
    (hrsi : reg st1.data .rsi = frB F m0 + BitVec.ofNat 64 oP)
    (hrdx : reg st1.data .rdx = frB F m0 + BitVec.ofNat 64 oL) (hdf : st1.data.df = false)
    (hrt : RtOk rt σA m0 σ1 st1.data) {sP sL : FormsShape} {Br : List (BitVec 64 × Nat)}
    (hperm : σ1.live.Perm ((sP.blocks ++ sL.blocks) ++ Br ++ σA.live))
    (hnb : ∀ x ∈ (sP.blocks ++ sL.blocks) ++ Br, NewBlk σA m0 σ1 st1.data x.1 x.2)
    (hfP : FormsAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 oP) R.push sP)
    (hfL : FormsAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 oL) R.pull sL) (hkm : KeptMine σA S m0 st1.data)
    {X' : MachineData → Prop} (hX' : ∀ d2 : MachineData, Agree st1.data.dmem d2.dmem (Br ++ gA) →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨
      ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R (Br ++ gA) X') g' st2) st1 := by
  have hAx := at_tail hP hO hC hAc hA
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkA : KeptRel (rtRel σA.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hpre := pair_pre hP hO hC hSr hrsp hkA hrt hkm (fun x hx => hperm.mem_iff.mpr (List.mem_append_right _ hx)) hdf
    hw hwp hrdi hrsi hrdx
  refine Eventually.mono (At2.callS (Stp := AtStop) hAx hm hpc (hpair σ1 R.bP R.bL R.lP R.lL) hpre rfl (σ := [])
    (res := []) (resM := []) (p := p) (lim := [(0, 0, F)]) (clim := []) (cp := []) (H' := Hp (R.X σ0) m0)
    (P' := TailP rt σ0 m0 R (Br ++ gA) X') hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (InRange R.a 48 a ∨ InRegions R.old a) ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨bP', bL', σ2, hT⟩ := pair_tail hP hO hC hSr hrsp hkA hrt (hw _ (List.mem_cons_self ..)).2.1
    (hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1 hrdi hrsi hrdx hperm hnb hfP hfL hkm hX' hq
  exact ⟨pair_eff hP hO hC hSr hAc hAx hk1 hrsp hrt hrdi hq,
    nofun, fresh2_none hBp, (by rw [hBc.al]; nofun), (by rw [hBc.bd]; nofun),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv h))
      (fun h => .inr (.inl h))), bP', bL', sP, sL, σ2, hT⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
