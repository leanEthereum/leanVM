module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
import Elf.X64.Sym.Cfg.RtPost

/-!
# A frame's records, along a function that builds them

The facts at a cut of a function with a frame of `F` bytes (`Term.Ctx`) that builds values on its frame from the
blocks it allocates and hands them to callees (`Held`): the direction flag clear, the ghosts `P`, and the runtime at
some `σ` whose live blocks are the blocks the code is filling (`pad`), those of the records `r` (`Tables.GRecs`: forms,
`Vec<Form>`s and a `Flushes` on the frame), then the entry's, each handed out during the call. This is phase G's
`Tables.Stage` for any frame: a cut's regions `0` to `N - 1` are `Term.StdCut`'s, those from `N` on the blocks the code
is filling (`BlkIn`).

The steps: a leaf that writes the frame and the blocks the code is filling (`Held.leafWith`, `Held.leaf`), an edge
that drops regions (`held_edge`), a call of `malloc` (`held_malloc`) and the block it hands out as a region
(`held_blk`), and a call that takes some of the records' blocks and writes the frame (`held_call`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

/-- The frame's base: `F` below the entry's RSP. -/
abbrev frB (F : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F

/-- **The facts at a cut**: the direction flag clear, the ghosts `P`, the blocks `pad` the code is filling nonzero
and 8-aligned, and the runtime at some `σ` whose live blocks are `pad`, the records' and the entry's, each handed out
during the call; the records `r` on the frame. -/
def Held [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (F : Nat) (P : (Nat → BitVec 64) → Prop)
    (r : GRecs) (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ P g ∧ PadOk pad ∧ ∃ σ s, RtOk rt σ0 m0 σ d ∧ σ.live.Perm (pad ++ s.blocks r ++ σ0.live) ∧
    (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ d x.1 x.2) ∧ GAt r d.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s

/-- A cut's regions from `N` on are born, and its born regions' bytes are in the blocks `L`. -/
def BlkIn (N : Nat) (c : Cut2) (g : Nat → BitVec 64) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ j, (N ≤ j ∨ j ∈ c.born) → ∀ b sz, (c.regions g)[j]? = some (b, sz) →
    j ∈ c.born ∧ ∀ i < sz, InRegions L (b + BitVec.ofNat 64 i)

/-- **A cut's regions below `N`**: region 0 the frame of `F` bytes, the others not born the function's to read
(`Mine`); a standard cut's (`StdCut.regsOk`), or one with born regions among them (phase G's result buffer). -/
structure RegsOk [Kraken.Labels] (F N : Nat) (σ0 : RtState) (S : Nat) (m0 : MachineData) (c : Cut2)
    (g : Nat → BitVec 64) : Prop where
  frame : (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8)
  mine : ∀ i b n, 0 < i → i < N → i ∉ c.born → (c.regions g)[i]? = some (b, n) →
    ∀ j < n, Mine [] σ0 S m0 (b + BitVec.ofNat 64 j)

theorem _root_.ProverAsm.Bus.X64.LayoutTables.Term.StdCut.regsOk [Kraken.Labels] {F N : Nat} {W : List Nat}
    {σ0 : RtState} {S : Nat}
    {m0 : MachineData} {c : Cut2} {g : Nat → BitVec 64} (h : StdCut F N W [] σ0 S m0 c g) :
    RegsOk F N σ0 S m0 c g :=
  ⟨h.frame, fun i b n h0 hN _ hb => (h.mine i b n h0 hN hb).2.2⟩

/-- The records' frame bytes lie in the frame. -/
def RecsIn (F : Nat) (r : GRecs) : Prop := ∀ q ∈ r.recs, q.1 + q.2 ≤ F + 8

instance (F : Nat) (r : GRecs) : Decidable (RecsIn F r) := by unfold RecsIn; infer_instance

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The frame's region at a cut. -/
theorem RegsOk.frame' {c : Cut2} {g : Nat → BitVec 64} (h : RegsOk F N σ0 S m0 c g) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) :=
  h.frame

/-- A frame pointer's value at a cut. -/
theorem RegsOk.ptr {c : Cut2} {g : Nat → BitVec 64} (h : RegsOk F N σ0 S m0 c g) {d : MachineData} (o : Nat) :
    (Sym.ptr 0 o).eval (c.envAt k g d) = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o := by
  show (c.envAt k g d).base 0 + BitVec.ofInt 64 o = _
  rw [Env.base_eq h.frame']
  rfl

/-! ## The frame's bytes -/

/-- **A frame byte**: data memory at the entry, none of the runtime's at the entry, not outer memory, in no block the
call allocates (`¬(σ0.own ∨ Unm)`), no GOT slot's byte. -/
theorem frame_byte (hC : Ctx F S [] σ0 m0) {j : Nat} (hj : j < F + 8) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) ∧
      ¬Out F [] σ0 S m0 (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) ∧
      ¬(σ0.own (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) ∨
        Unm m0 (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j)) ∧
      (∀ l ∈ runtimeSyms, ∀ t < 8, rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t) :=
          by
  obtain ⟨hm, ho, hout⟩ := frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2
  refine ⟨hm, ho, hout, fun h => h.elim ho fun h => ?_, fun l hl t ht => frame_not_got hC hj hl ht⟩
  unfold Unm at h
  rw [Option.isNone_iff_eq_none.mp h] at hm
  cases hm

/-- **A frame byte is off a callee's scratch stack**, the callee entered at the frame's base. -/
theorem frame_scratch (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {j : Nat} (hj : j < F + 8) :
    ¬scratch d1 Sr (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) := fun hs => by
  have h1 := (callee_out hC hSr hrsp hs).2.1
  have h2 := (frame_in hC hj).1
  omega

/-- A frame byte's index. -/
theorem frame_index (hC : Ctx F S [] σ0 m0) {a : BitVec 64} {o l : Nat} (hol : o + l ≤ F + 8)
    (h : InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 o) l a) :
        ∃ j, o ≤ j ∧ j < o + l ∧ a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hl : 0 < l := by unfold InRange at h; omega
  have ho := frame_toNat hC (j := o) (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at h
  refine ⟨a.toNat - ((rspOf m0).toNat - F), by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [frame_toNat hC (by omega)]
  omega

/-- A frame byte is in no block the call allocated. -/
theorem frame_not_new (hC : Ctx F S [] σ0 m0) {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2) {j : Nat} (hj : j < F + 8) :
    ¬InRegions L ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j) := by
  rintro ⟨x, hx, hin⟩
  have hnw := (hnb x hx).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨i, hi, he⟩ := addr_of_range hin.1 hin.2
  exact (frame_byte hC hj).2.2.2.1 (he ▸ ((hnb x hx).2.2 i hi).1)

/-- A byte of a new block: the runtime's at the entry or not data memory then, not the runtime's now, on no stack,
data memory now. -/
theorem newBlk_byte (hC : Ctx F S [] σ0 m0) {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2) {p : BitVec 64} (hp : InRegions L p) :
    (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ ¬scratchRet m0 S p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨x, hx, hin⟩ := hp
  have h := hnb x hx
  have hnw := h.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2, newBlk_not_stack hC h hi, h.1 i hi⟩

omit [Host] in
/-- A byte of the regions `1` to `N - 1` of a standard cut is in no block the call allocated. -/
theorem mine_not_new {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2) {a : BitVec 64} (ha : Mine [] σ0 S m0 a) : ¬InRegions L a := by
  rintro ⟨x, hx, hin⟩
  have hnw := (hnb x hx).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
  rcases ((hnb x hx).2.2 i hi).1 with h | h
  · exact ha.2.1 h
  · exact ha.not_unm h

/-- **A region of a standard cut whose regions from `N` on are in `L`**: the frame, the caller's, or bytes of `L`. -/
theorem region_cases {c : Cut2} {g : Nat → BitVec 64} (hstd : RegsOk F N σ0 S m0 c g)
    {L : List (BitVec 64 × Nat)} (hbl : BlkIn N c g L) {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g d).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (r = 0 ∧ b = (rspOf m0 - BitVec.ofNat 64 F) ∧ i < F + 8) ∨ Mine [] σ0 S m0 (b + BitVec.ofNat 64 i) ∨
      InRegions L (b + BitVec.ofNat 64 i) := by
  have hb' : (c.regions g)[r]? = some (b, n) := hb
  by_cases hr : N ≤ r ∨ r ∈ c.born
  · exact .inr (.inr ((hbl r hr b n hb').2 i hi))
  · rw [not_or] at hr
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inl ⟨rfl, rfl, hi⟩
    · exact .inr (.inl (hstd.mine r b n h0 (by omega) hr.2 hb' i hi))

/-! ## A leaf -/

/-- **The facts across a leaf, the records rebuilt** (`hT`): a leaf that writes the frame, the regions `W` below `N`
(the function's own, none born, apart from the GOT slots: the result) and the regions from `N` on (the blocks `pad`)
leaves the records' blocks alone; from the records `r` at the cut and that agreement, `hT` gives the records `r'`
after it and the blocks being filled `pad'`, the same blocks in all. -/
theorem Held.leafWithW (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {W : List Nat} (hWm : ∀ i ∈ W, 0 < i ∧ i < N ∧ i ∉ c.born)
    (hWg : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → GotApart b n)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true) (hpad : PadOk pad')
    (hT : ∀ s, GAt r st.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    Held rt σ0 m0 F P r' pad' g d1 := by
  obtain ⟨hdf, hP, -, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hlive : ∀ x ∈ pad ++ s.blocks r, x ∈ σ.live := fun x hx => hperm.mem_iff.mpr (List.mem_append_left _ hx)
  -- a byte the leaf writes: a frame byte, a byte of `W` (the function's, apart from the GOT slots), or of `pad`
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (∃ j < F + 8, a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j) ∨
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
    · exact .inr (.inr ((hbl q.1 (.inl hN) b sz hb').2 i hi))
  -- which misses the records' blocks
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨j, hj, rfl⟩ | ⟨hmn, -⟩ | ⟨x, hx, hxa⟩
    · exact frame_not_new hC (L := s.blocks r) (fun x hx => hnb x (List.mem_append_right _ hx)) hj hin
    · exact mine_not_new (fun x hx => hnb x (List.mem_append_right _ hx)) hmn hin
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  obtain ⟨s', hat', hp⟩ := hT s hat fun p hp => hs1 p fun h => hmiss h hp
  have hall : (pad' ++ s'.blocks r').Perm (pad ++ s.blocks r) := hp.symm
  refine ⟨hm.df.trans hdf, hP, hpad, σ, s',
    Tables.RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ?_,
    hperm.trans (hall.append_right σ0.live).symm, fun x hx => (hnb x (hall.mem_iff.mp hx)).kept hk1, hat'⟩
  rcases hW ha with ⟨j, hj, rfl⟩ | ⟨hmn, hgot⟩ | ⟨x, hx, hxa⟩
  · exact ⟨frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2, (frame_byte hC hj).2.2.2.2⟩
  · exact ⟨mine_not_own hrt hmn, hgot⟩
  · exact safe_live hrt (hlive x (List.mem_append_left _ hx)) hxa

/-- **`Held.leafWithW` with no region `W`.** -/
theorem Held.leafWith (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk N [] c lim = true) (hpad : PadOk pad')
    (hT : ∀ s, GAt r st.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    Held rt σ0 m0 F P r' pad' g d1 :=
  Held.leafWithW hC hA hF hstd hbl (W := []) (fun _ h => nomatch h) (fun _ h => nomatch h) hm hw hl hpad hT

/-- **The facts across a leaf** that writes the frame and the regions from `N` on (the blocks `pad`), and leaves the
records' frame bytes alone. -/
theorem Held.leaf (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk N [] c lim = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r) :
    Held rt σ0 m0 F P r pad g d1 :=
  Held.leafWith hC hA hF hstd hbl hm hw hl hF.2.2.1 fun s hat hag => ⟨s, hat.move hag fun q hq =>
    untouched_same hm hstd.frame' (hrec q hq) (List.all_eq_true.mp hun q hq), .refl _⟩

/-- **The facts across a leaf** that writes the frame, the regions `W` (`Held.leafWithW`) and the regions from `N`
on (the blocks `pad`), and leaves the records' frame bytes alone. -/
theorem Held.leafW (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {W : List Nat} (hWm : ∀ i ∈ W, 0 < i ∧ i < N ∧ i ∉ c.born)
    (hWg : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → GotApart b n)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r) :
    Held rt σ0 m0 F P r pad g d1 :=
  Held.leafWithW hC hA hF hstd hbl hWm hWg hm hw hl hF.2.2.1 fun s hat hag => ⟨s, hat.move hag fun q hq =>
    untouched_same hm hstd.frame' (hrec q hq) (List.all_eq_true.mp hun q hq), .refl _⟩

/-! ## An edge that drops regions -/

/-- **An edge from a cut `A` to a cut `B` that keeps `A`'s first `p` regions**, its regions from `N` on (the blocks
`L` the call allocated) dropped from `p` on: `B`'s facts `P` at the next state, given `B`'s bounds there. -/
theorem held_edge {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) {σ : RtState} {d0 : MachineData}
        {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d0 x.1 x.2) (hbl : BlkIn N A g L)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σs [] A B N) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B P (gOf σs (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  refine hA.next hm hpc hok (fresh2_none hBl) (by rw [hBal]; exact fun q hq => by cases hq) hbd (fun a h => ?_) hP
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
    rcases hcq with ⟨hpq, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      obtain ⟨x, hx, hxa⟩ := (hbl q.1 (.inl hpq.1) b sz hb').2 i hi
      have hnw := (hnb x hx).2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hxa
      obtain ⟨i', hi', he⟩ := addr_of_range hxa.1 hxa.2
      exact .inr (he ▸ ((hnb x hx).2.2 i' hi').1)
    · exact .inl (covered_spec (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inr h

/-! ## A call -/

/-- **A runtime call's footprint misses a cut's regions**, the callee entered at the frame's base: the regions from
`N` on lie in the live blocks `L` the function allocated; the others are the frame or the caller's. -/
theorem rc_miss (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 c g) {σ : RtState} {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = (rspOf m0 - BitVec.ofNat 64 F)) (hk : Kept st.data.dmem d1.dmem) {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) (hbl : BlkIn N c g L)
    (r : Nat) (b : BitVec 64) (n : Nat) (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (i : Nat)
    (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  have hmap : (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome := hk _ (hA.wf.mapped r b n hb i hi)
  rintro (h | h | h)
  · rcases region_cases hstd hbl hb hi with ⟨-, rfl, hj⟩ | hm | hL
    · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h
    · exact mine_not_own hrt hm h
    · exact (newBlk_byte hC hnb hL).2.1 h
  · rcases region_cases hstd hbl hb hi with ⟨-, rfl, hj⟩ | hm | hL
    · exact frame_scratch hC hSr hrsp hj h
    · exact hm.2.2.1 (callee_out hC hSr hrsp h).2.2
    · exact (newBlk_byte hC hnb hL).2.2.1 (callee_out hC hSr hrsp h).2.2
  · rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **After a runtime call from a cut `A` to `B`**, the callee entered at the frame's base and writing the caller's
bytes `G` within `clim`; `B` has `A`'s first `p` regions, the others (from `N` on, in the blocks `L`) dropped:
the call's effect on `A`'s regions and `B`'s facts but its own. -/
theorem held_after (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp1 : rspOf d1 = (rspOf m0 - BitVec.ofNat 64 F))
        {σ σ' : RtState}
    {G X : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1) (hpost : RtPostGive rt Sr σ σ' G X d1 d2)
    {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) (hbl : BlkIn N A g L)
    (hX0 : ∀ a, X a → σ0.own a ∨ Unm m0 a)
    (hXr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬X (b + BitVec.ofNat 64 i))
    {clim : List (Nat × Nat × Nat)} (hGc : ∀ a, G a → InLim (A.envAt k g st.data) clim a ∨ X a)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hcv : (A.dirty ++ lim ++ clim).all (coveredP σs (exOf res resM) A B N) = true)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2) :
    CallEff (A.envAt k g st.data) (Out F [] σ0 S m0) m0 B (gC σs res resM (A.envAt k g st.data) d2) p clim
        (fun a => σ.own a ∨ scratch d1 Sr a ∨ X a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ0.own) ∧
      Fresh2 m0 d2 (Out F [] σ0 S m0) B (gC σs res resM (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ Hp σ0 m0 g a →
        InLim (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) B.dirty a ∨
          Hp σ0 m0 (gC σs res resM (A.envAt k g st.data) d2) a ∨ Out F [] σ0 S m0 a ∨ Unm m0 a) := by
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans hk1
  have hOut : ∀ a, σ0.own a → Out F [] σ0 S m0 a ∨ Unm m0 a := fun a h => .inl (.inl h)
  refine ⟨CallEff.of_rt_give hpost hk0 hrt.2 hOut (fun a h => .inl (callee_out hC hSr hrsp1 h).1) hGc
      (fun a h => (hX0 a h).imp_left .inl) (fun a h => ⟨h, hX0 a h⟩)
      (fun r b n hb i hi => hk1 _ (hA.wf.mapped r b n hb i hi)) (fun r b n hb i hi h => ?_),
    fresh2_none hBl, (by rw [hBal]; exact fun q hq => by cases hq), hbd,
    fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h))⟩
  · have hmiss := rc_miss hC hSr hA hstd hrt hrsp1 hk1 hnb hbl r b n hb i hi
    rcases h with h | h | h
    exacts [hmiss (.inl h), hmiss (.inr (.inl h)), hXr r b n hb i hi h]
  · -- a range `B` keeps, or one of a dropped region: a byte of a block the function allocated
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
    rcases hcq with ⟨hpq, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact .inr (.inl (newBlk_byte hC hnb ((hbl q.1 (.inl hpq.1) b sz hb').2 i hi)).1)
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)

/-- **A call into the runtime from a cut `A` to `B`**, the callee entered at the frame's base. For the records `s`
before (`r`), the instance names those the call keeps (`rk`, their memory `sk`) and the blocks of the others, which
the call takes (`gone`). The contract (`Pc`, `Qc`, for each runtime state) writes the caller's bytes `G`: the frame's
ranges `ws` and bytes of `gone`; it owns none of them but `gone`'s, swaps `gone` for the blocks `bs` it hands out
(`SwapLive`, up to blocks `X` it keeps in both), and leaves the records `r'` (the instance's `hQ` builds them from
`rk` and the blocks `Y` of the other records, which the call neither takes nor writes). `B` keeps `A`'s first `p`
regions; those of `A` from `N` on are blocks the code is filling, kept or not. The call's results may be ghosts: in
registers (`res`) or words of `A`'s regions (`resM`). -/
theorem held_call {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r rk r' : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : Held rt σ0 m0 F P r pad g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ F + 8) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : RecsIn F rk)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hpad : ∀ d2, padF (gC σs res resM (A.envAt k g st.data) d2) = pad)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (pad ++ s.blocks r ++ σ0.live) →
      (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) → KeptRel
          (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → ∃ sk gone Y, GAt rk st1.data.dmem
        ((rspOf m0 - BitVec.ofNat 64 F)) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧ BlkIn N A g (pad ++ (Y ++ sk.blocks rk)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) ∨
            InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk →
          ∃ s', GAt r' d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨sk, gone, Y, hsk, hsplit, hbK, hQ'⟩ := hQ s hat
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  -- the blocks: `gone`, and the others `K`
  let K := pad ++ (Y ++ sk.blocks rk)
  have hLK : (pad ++ s.blocks r).Perm (gone ++ K) := List.perm_iff_count.mpr fun a => by
    have := hsplit.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hpermK : σ.live.Perm ((gone ++ K) ++ σ0.live) := hperm.trans (hLK.append_right _)
  have hnbK : ∀ x ∈ gone ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hLK.mem_iff.mpr hx)
  have hliveK : ∀ x ∈ gone ++ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (gone ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermK
  have hnw : ∀ x ∈ gone ++ K, NoWrap x.1 x.2 := fun x hx => (hnbK x hx).2.1
  have hnbK' : ∀ x ∈ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_right _ hx)
  have hnbG : ∀ x ∈ gone, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_left _ hx)
  -- a byte of `gone`: in no block of `K`, the runtime's at the entry or not data memory then
  have hgoneK : ∀ {a}, InRegions gone a → ¬InRegions K a := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
      (hnw y (List.mem_append_right _ hy)) hxa hya
  -- the frame's ranges `ws`
  have hWr : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a →
      ∃ j, w.1 ≤ j ∧ j < w.1 + w.2 ∧ a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j := fun hw h =>
    frame_index hC (hws _ hw) h
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hfb0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F :=
    rsp_sub (by have := hC.stack.1; have := hC.hS; omega)
  have hcl : ∀ a, (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) →
      InLim (A.envAt k g st.data) (ws.map fun w => (0, w.1, w.1 + w.2)) a := fun a ⟨w, hw, h⟩ => by
    obtain ⟨j, h1, h2, rfl⟩ := hWr hw h
    have := hws _ hw
    have ht := frame_toNat hC (j := j) (by omega)
    exact ⟨(0, w.1, w.1 + w.2), List.mem_map.mpr ⟨w, hw, rfl⟩, (rspOf m0 - BitVec.ofNat 64 F), F + 8, hb0,
      by simp only; rw [ht, hfb0]; omega, by simp only; rw [ht, hfb0]; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ s) (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf) rfl
    (σ := σs) (res := res) (resM := resM)
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions gone a ∨ (st1.data.dmem.get? a).isNone)
    (H' := Hp σ0 m0) (P' := fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d) hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, G, hpost, hGw, hGo, hsw, hH, hdf2, hhk, hext⟩ := hQ' σ st2.data hq
  -- what the runtime owns after: what it owned, what was not data memory, or `gone`
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact (hk0.isNoneRt h')
    · by_cases hg : InRegions gone a
      · exact (newBlk_byte hC hnbG hg).1
      · exact absurd h (hGo a h' hg)
  -- the kept records' blocks and frame bytes are not written
  have hKG : ∀ {a}, InRegions K a → ¬G a := fun hK hG => by
    rcases hGw _ hG with ⟨w, hw, h⟩ | h
    · obtain ⟨j, -, hj, rfl⟩ := hWr hw h
      exact frame_not_new hC hnbK' (by have := hws _ hw; omega) hK
    · exact hgoneK h hK
  have hagK : Agree st1.data.dmem st2.data.dmem (Y ++ sk.blocks rk) := fun a ha => hpost.2.2.2.1 a fun h => by
      obtain ⟨y, hy, hya⟩ := ha
      have hyK : y ∈ K := List.mem_append_right _ hy
      have hyl := hliveK y (List.mem_append_right _ hyK)
      have hyb := newBlk_byte hC hnbK' ⟨y, hyK, hya⟩
      rcases h with h | h | h | h
      · exact hyb.2.1 h
      · exact hyb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
      · exact hKG ⟨y, hyK, hya⟩ h
      · rw [Option.isNone_iff_eq_none.mp h] at hyb
        exact absurd hyb.2.2.2 (by simp)
  have hat2 : GAt rk st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk := by
    refine hsk.move (hagK.mono fun _ h => List.mem_append_right _ h) fun q hq i hi => hpost.2.2.2.1 _ fun h => ?_
    have hq2 := hrec2 q hq
    have hj : q.1 + i < F + 8 := by omega
    have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
        (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha] at h
    have hfb := frame_byte hC hj
    rcases h with h | h | h | h
    · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h
    · exact frame_scratch hC hSr hrsp1 hj h
    · rcases hGw _ h with ⟨w, hw, h⟩ | h
      · obtain ⟨j, h1, h2, he⟩ := hWr hw h
        have hj' : j < F + 8 := by have := hws _ hw; omega
        have := congrArg BitVec.toNat he
        rw [frame_toNat hC hj, frame_toNat hC hj'] at this
        rcases hrec q hq w hw with h' | h' <;> omega
      · exact frame_not_new hC hnbG hj h
    · have := hk0.getRt hfb.2.1 hfb.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨s', hat', hs'⟩ := hext (hagK.mono fun _ h => List.mem_append_left _ h) hat2
  -- the live blocks after: `bs` in `gone`'s place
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
  have hperm2 : σ'.live.Perm (pad ++ s'.blocks r' ++ σ0.live) := by
    refine (hr2.trans ((List.Perm.refl bs).append hrest)).trans (List.perm_iff_count.mpr fun a => ?_)
    have := hs'.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  -- a region's byte is not `gone`'s: one from `N` on by `hQ`, another the frame or the caller's
  have hXr : ∀ (r0 : Nat) (b : BitVec 64) (sz : Nat), (A.envAt k g st.data).regions[r0]? = some (b, sz) →
      ∀ i < sz, ¬InRegions gone (b + BitVec.ofNat 64 i) := fun r0 b sz hb i hi hX => by
    rcases region_cases hstd hbK hb hi with ⟨-, rfl, hj⟩ | hmn | hL
    · exact frame_not_new hC hnbG hj hX
    · exact mine_not_new hnbG hmn hX
    · exact hgoneK hX hL
  obtain ⟨hce, hfr2, hal, hbd', hcov⟩ := held_after hC hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := gone ++ K) hnbK (fun j hj b sz hb => ⟨(hbK j hj b sz hb).1, fun i hi => by
      obtain ⟨x, hx, hxa⟩ := (hbK j hj b sz hb).2 i hi
      exact ⟨x, List.mem_append_right _ hx, hxa⟩⟩)
    (X := InRegions gone) (fun a h => (newBlk_byte hC hnbG h).1) hXr
    (fun a h => (hGw a h).imp (hcl a) id) hcv (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr2, hal, hbd', hcov, ?_⟩
  show Held rt σ0 m0 F Q r' (padF _) _ st2.data
  rw [hpad st2.data]
  refine ⟨hdf2, hQg st2.data, hpk, σ', s', hrt2, hperm2, fun x hx => ?_, hat'⟩
  have hxl := hperm2.mem_iff.mpr (List.mem_append_left _ hx)
  refine ⟨(hrt2.1.2.1.2.2 x hxl).1, (hrt2.1.2.1.2.2 x hxl).2.1, fun i hi => ⟨?_, hrt2.1.2.1.1 x hxl i hi⟩⟩
  -- each block: one of `K`, or handed out of the runtime's memory, unmapped memory or `gone`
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
  · exact ((hnbK' x hx').2.2 i hi).1
  · rcases hH x hx' i hi with h | h | h
    · exact hrt.2 _ h
    · exact hk0.isNoneRt h
    · exact (newBlk_byte hC hnbG h).1

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
