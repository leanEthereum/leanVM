module

public import ProverAsm.Whir.X64.FoldRows.Alloc
public import ProverAsm.Field.F192Lanes

/-!
# `fold_rows`: the loops' facts and the exit

The `Vec` across a leaf that writes neither its block nor the runtime's memory (`VInv.frame`); the
challenge's limbs as the walks load them (`chal_load`); the chunks' loop head's facts (`POh`); and
the return, from a cut whose dirty ranges are the frame's, the result's or born
(`exit_frame`, `post_of`), or a stop entry (`Done`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-! ## The `Vec` across writes elsewhere -/

/-- A byte that was data memory at the entry and not the runtime's: the frame's, the result's or
one the function only reads, never the block's. -/
def Wr [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

section
variable {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {rows : List E} {w : Nat} {r : E}

theorem Wr.not_blk [Kraken.Labels] {a : BitVec 64} (h : Wr σ0 m0 a) : ¬(σ0.own a ∨ Unm m0 a) := fun h' =>
  h'.elim h.2.1 fun hu => by
    have := h.1
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **The `Vec` across writes** to bytes that were data memory and not the runtime's. -/
theorem VInv.frame [Kraken.Labels] {cap len : Nat} {p : BitVec 64} {d d' : MachineData}
    (hv : VInv rt σ0 m0 rows w r cap p len d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Wr σ0 m0 a) :
    VInv rt σ0 m0 rows w r cap p len d' := by
  obtain ⟨σ, hrt, hkl, h0, h8, hle, ⟨hnw, hby⟩, hblk⟩ := hv
  refine ⟨σ, hrt.frame hs hk (fun a ha ho => (hR a ha).not_blk (hrt.2.2 a ho))
      (fun l hl i hi h => (hR _ h).2.2 l hl i hi rfl), hkl, h0, h8, hle,
    ⟨hnw, fun i hi => ?_⟩, fun hc => ⟨(hblk hc).1, (hblk hc).2.kept hk⟩⟩
  rw [hs _ fun ha => ?_]
  · exact hby i hi
  · rw [flatMap_toBytes_length, List.length_take] at hi
    have hc : 0 < cap := by omega
    exact (hR _ ha).not_blk ((hblk hc).2.2.2 i (by omega)).1

end

/-! ## The challenge's limbs -/

theorem E_limb_bytes (x : E) (j : Fin 3) (i : Nat) (hi : i < 8) :
    x.toBytes[8 * j.val + i]'(by rw [E_toBytes_length]; omega) =
      (LeanVM.Protocol.KeccakHash.wordBytes (x.limb j).lane)[i]'(by
        simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega) := by
  match j with
  | 0 => simp [E.toBytes, K.toBytes, List.getElem_append_left, LeanVM.Protocol.KeccakHash.wordBytes, hi]
  | 1 =>
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_append_left,
      List.getElem_append_right, hi]
  | 2 =>
    simp only [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [show 16 + i - 8 - 8 = i by omega]

/-- **An element's limbs** as words at their offsets. -/
theorem eAt_limb {d : DataMem} {a : BitVec 64} {x : E} (h : EAt d a x) (j : Fin 3) :
    UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat := by
  refine ⟨(x.limb j).lane.toNat_lt, fun i hi => ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have := h (8 * j.val + i) (by rw [E_toBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, E_limb_bytes x j i hi8]
  simp

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The challenge's limb `j`** as a walk loads it from region 2. -/
theorem chal_load (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) (hd : DirtyOk c = true)
    (j : Fin 3) : (c.envAt k g st.data).load 2 (8 * j.val) 8 = (r.limb j).lane.toBitVec := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ := pre_parts hpre
  have hb := region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide)
  simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some] at hb
  have h8 : g 8 = reg m0 .r8 := (base0 hA hc).2.2.1
  have hu := eAt_limb hr j
  have hu' : UsizeAt (c.envAt k g st.data).mem0 (g 8 + BitVec.ofNat 64 (8 * j.val)) (r.limb j).lane.toNat := by
    refine ⟨hu.1, fun i hi => ?_⟩
    show st.data.dmem.get? _ = _
    rw [h8, ← hu.2 i hi, BitVec.add_assoc, ← BitVec.ofNat_add,
      mine_kept hpre hS hA hd (chal_mine hpre (i := 8 * j.val + i) (by
        simp [LeanVM.Protocol.KeccakHash.wordBytes] at hi; omega))]
  rw [load_usize hb hu']
  simp

/-- The ranges of `lim` lie on the regions every cut has, each within its region. -/
def OnStd (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => decide (q.1 < 2) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- **A byte of the regions every cut has** was data memory at the entry and not the runtime's. -/
theorem wr_of_lim (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : OnStd c lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) : Wr σ0 m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [OnStd, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hq5, hqs⟩ := hl q hq
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hqs
  have hnw := hA.wf.noWrap q.1 b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases reg0_cases hpre hA hc (by omega) hb with ⟨-, rfl, rfl⟩ | ⟨hpos, -, -, hm⟩
  · have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
    have hfr : (rspOf m0 - BitVec.ofNat 64 176 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 176 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hlo]
    obtain ⟨h1, h2, -⟩ := frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
    refine ⟨h1, h2, fun l hl j hj he => (pre_rt hpre).2.2.2.2.2 l hl j hj ?_⟩
    rw [← he]
    exact frame_stack hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
  · refine ⟨(hm i hi).1, (hm i hi).2.1, fun l hl j hj he => ?_⟩
    have hq1 : q.1 = 1 := by omega
    rw [hq1, region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
    refine (hall (reg m0 .rdi, 24) (by simp)).2.2 l hl j hj ?_
    rw [← he, ← hb1, (base0 hA hc).2.1]
    exact ProverAsm.Commit.X64.inRange_add _ (by omega)

/-! ## The chunks' loop head -/

end

/-- **At the chunks' loop head**, `c` chunks of `2w` rows done, some rows left: the rows left (ghost
28), the chunk (29), the length `wc` (26); the capacity (24), the challenge's limbs (30, 31, 34);
the `Vec` of the first `wc` outputs. -/
def POh [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 24).toNat = capOf rows.length w ∧ capOf rows.length w < lmax ∧
    g 30 = lw0 r ∧ g 31 = lw1 r ∧ g 34 = lw2 r ∧
    ∃ c, 2 * w * c < rows.length ∧ (g 28).toNat = rows.length - 2 * w * c ∧
      g 29 = reg m0 .rsi + BitVec.ofNat 64 (48 * w * c) ∧ (g 26).toNat = w * c ∧
      VInv rt σ0 m0 rows w r (capOf rows.length w) (g 25) (w * c) d

/-! ## The return -/

/-- Where a run of `fold_rows` ends: the return with `FoldRowsPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (rows : List E) (w : Nat) (r : E)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FoldRowsPost rt S σ0 rows w r m0 st.data) ∨
    AtStop st

/-- The ranges of a cut and of the exit's writes: on the frame below the return address, on the
result, or on a born region. -/
def ExOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => (q.1 == 0 && decide (q.2.2 ≤ 176)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- The outer memory is the runtime's or the scratch stack. -/
theorem out_scratch (hpre : FoldRowsPre rt S σ0 rows w r m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- **The exit's frame**: memory changes only on the runtime's memory, the scratch stack, the
result and what was not data memory. -/
theorem exit_frame (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hx : ExOk c lim = true)
    (h : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      InRange (reg m0 .rdi) 24 a ∨ (m0.dmem.get? a).isNone) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  refine h.mono fun a h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hnw := hA.wf.noWrap q.1 b sz hb
    simp only [ExOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_eq_mem] at hx
    rcases hx q hq with (⟨hq0, hqs⟩ | ⟨hq1, hqs⟩) | ⟨hborn, hqs⟩
    · rw [hq0, region_get hc (by decide)] at hb
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h17, hlo] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
      omega
    · rw [hq1, region_get hc (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5] at h1 h2 hnw
      exact .inr (.inr (.inl ((inRange_iff (by omega)).mpr
        ⟨by omega, by omega⟩)))
    · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
      rw [sizeAt_of hb'] at hqs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hborn b sz hb' i hi with h | h
      · exact (out_scratch hpre h).elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr (.inr (by rw [h]; rfl)))
  · exact h.elim .inl fun h => .inr (.inr (.inr h))
  · exact (out_scratch hpre h).elim .inl fun h => .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- **The return's postcondition**, from the `Vec` of all the outputs and its words at the
result. -/
theorem post_of (hpre : FoldRowsPre rt S σ0 rows w r m0) {m' : MachineData} {p : BitVec 64}
    (hsv : SavedRel (rtRel σ0.own) m0 m') (hdf : m'.df = false)
    (hso : SameOutside m0.dmem m'.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      InRange (reg m0 .rdi) 24 a ∨ (m0.dmem.get? a).isNone))
    (hv : VInv rt σ0 m0 rows w r (capOf rows.length w) p (capOf rows.length w) m')
    (hlt : capOf rows.length w < lmax)
    (hc : UsizeAt m'.dmem (reg m0 .rdi) (capOf rows.length w))
    (hpw : UsizeAt m'.dmem (off (reg m0 .rdi) 8) p.toNat)
    (hl : UsizeAt m'.dmem (off (reg m0 .rdi) 16) (capOf rows.length w)) :
    FoldRowsPost rt S σ0 rows w r m0 m' := by
  obtain ⟨σ, hrt, hkl, h0, h8, -, hes, hblk⟩ := hv
  have hlen := foldRows_length rows w r
  have hout : (outOf rows w r).take (capOf rows.length w) = outOf rows w r := by
    rw [List.take_of_length_le (by rw [hlen])]
  rw [hout] at hes
  refine ⟨σ, p, capOf rows.length w, ⟨rtPost_saved hsv fun _ h => h, hrt.1, hrt.2.1.1, hso, fun a h => ?_, hrt.last⟩,
    fun a h => hrt.2.2 a h, hkl, hdf,
    ⟨⟨capOf rows.length w, hc, hpw, by rw [hlen]; exact hl, by rw [hlen], by unfold lmax at hlt; omega,
      h0, h8⟩, hes⟩, hc, fun hc0 => ?_⟩
  · rcases hrt.2.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨hlive, hnb⟩ := hblk hc0
    refine ⟨⟨hnb.1, hnb.2.1, fun i hi => ⟨?_, (hnb.2.2 i hi).2, fun hs => ?_⟩⟩,
      by rw [hlive]; exact List.mem_cons_self, fun hmem => ?_⟩
    · rcases (hnb.2.2 i hi).1 with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · obtain ⟨hm, ho⟩ := stack_ok hpre hs
      rcases (hnb.2.2 i hi).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
    · have hd := hrt.2.1.1.2.1
      unfold LiveDisjoint at hd
      rw [hlive, List.pairwise_cons] at hd
      have hap := hd.1 _ hmem
      unfold Apart at hap
      omega

end

end

end ProverAsm.Whir.X64.FoldRows
