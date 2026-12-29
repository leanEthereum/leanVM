module

public import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public import ProverX64V3Clmul.Shim.DecodeHint.ModelSplit
public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.StartK.CalleeFrame

/-!
# `decode_hint`: its regions, its entry

`decode_hint`'s cuts have the regions `regs8`: the frame and the two objects it writes (`out`, 40
bytes, and `arm`, 16; `Callees.frameRs`), then the read-only ones (`ros`): the record, the two jump
tables, the pool and `free`'s GOT slot. `ros_ok`: what `DecodeHintPre` says of them; `entry_at`:
the entry cut (XMM0 the machine's).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent NoH objAddrs frameRs stack_ok frame_facts ent_of
  apart_of_disj)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat)
open ProverAsm.Model.End (fieldOf)

set_option Elab.async false

@[expose] public section

/-- The objects `decode_hint` writes: `out` and `arm`. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 40), (.r8, 16)]

/-- A label's address. -/
abbrev labAddr [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- The read-only regions: the record, the jump tables, the pool, `free`'s GOT slot. -/
def ros [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rsi, 88), (labAddr ".LJTI18_0", 64), (labAddr ".LJTI18_1", 64),
    (labAddr ".LCPI18_0", 16), (gotAddr "free", 8)]

/-- The regions of `decode_hint`'s cuts. -/
def regs8 [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  frameRs frameSize objs m0 ++ ros m0

/-- `decode_hint`'s outer memory. -/
abbrev OutD (σ0 : RtState) (S : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  Out σ0 S frameSize m0 []

/-- **The runtime at `σ1` and the hole as at the entry**: `RtAt`, and no byte of the hole that was
not data memory at the entry is now (`HoleKept`). -/
abbrev RtH [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState) (d : MachineData) :
    Prop :=
  Callees.RtAt rt σ0 m0 [] σ1 d ∧ HoleKept m0 d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData}

theorem pre_fpre (h : DecodeHintPre rt S σ0 names arms m0) : FPre rt S σ0 objs m0 := h.1

/-- **The read-only regions**: not wrapping, data memory, none of their bytes the runtime's, on
the stack with the return address, or in an object. -/
theorem ros_ok (h : DecodeHintPre rt S σ0 names arms m0) :
    ∀ x ∈ ros m0, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2,
      ¬ σ0.own (x.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (x.1 + BitVec.ofNat 64 i) ∧
      ∀ o ∈ objAddrs objs m0, ¬ InRange o.1 o.2 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hf, -, -, -, -, hrec, -, -, hlist, hpools, hjt0, hjt1⟩ := h
  have hrt := hf.2.1
  have obj : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ (reg m0 .rsi, 88) ::
      (BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .r8) 0), 8 * arms.length) ::
      ((Kraken.label! ".LJTI18_0").toBitVec, 64) :: ((Kraken.label! ".LJTI18_1").toBitVec, 64) ::
      Start.namesRegions m0.dmem (reg m0 .rdx) names.length ++
      ProverAsm.Statement.tableRegions decodeHintPools → Mapped m0.dmem a n →
      NoWrap a n ∧ Mapped m0.dmem a n ∧ ∀ i < n,
      ¬ σ0.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (a + BitVec.ofNat 64 i) ∧
      ∀ o ∈ objAddrs objs m0, ¬ InRange o.1 o.2 (a + BitVec.ofNat 64 i) := fun hm hmap ↦ by
    obtain ⟨hnw, hb⟩ := hlist _ hm
    refine ⟨hnw, hmap, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hb i hi
    refine ⟨h1, h2, fun o ho ↦ ?_⟩
    simp only [objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl
    · exact h3
    · exact h4
  have hpool := hpools (".LCPI18_0", [1, 0, 0, 0] ++ List.replicate 12 0) (List.mem_singleton_self _)
  intro x hx
  simp only [ros, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact obj (List.mem_cons_self ..) hrec
  · exact obj (by simp) hjt0.1
  · exact obj (by simp) hjt1.1
  · refine obj (by simp [ProverAsm.Statement.tableRegions, decodeHintPools]) fun i hi ↦ ?_
    have := hpool.1 i (by simpa using hi)
    rw [this]
    rfl
  · obtain ⟨hgs, -, -⟩ := hrt.2.2.2.2.1
    obtain ⟨⟨hmap, -⟩, hnw, hown⟩ := hgs "free" (by decide)
    refine ⟨hnw, hmap, fun i hi ↦ ⟨hown i hi, hrt.2.2.2.2.2 "free" (by decide) i hi, fun o ho ↦ ?_⟩⟩
    exact (hf.2.2.1 o ho).2.2.2.2 "free" (by decide) i hi

/-- The bytes of the read-only regions are the function's. -/
theorem ros_ent (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {x : BitVec 64 × Nat}
    (hx : x ∈ ros m0) {i : Nat} (hi : i < x.2) : Ent σ0 S frameSize m0 [] (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, hb⟩ := ros_ok h x hx
  obtain ⟨hown, hscr, -⟩ := hb i hi
  obtain ⟨hS0, hS1, -⟩ := h.1.2.1.1
  refine ent_of h.1 (hmap i hi) hown (fun ⟨h1, h2⟩ ↦ hscr ?_) fun r hr ↦ by cases hr
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A read-only region is apart from the frame and the objects. -/
theorem ros_apart (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    {x y : BitVec 64 × Nat} (hx : x ∈ ros m0) (hy : y ∈ frameRs frameSize objs m0) :
    Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hnw, -, hb⟩ := ros_ok h x hx
  obtain ⟨hS0, hS1, -⟩ := h.1.2.1.1
  have hpos : 0 < x.2 := by
    simp only [ros, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Nat.zero_lt_succ _
  simp only [frameRs, List.mem_cons] at hy
  rcases hy with rfl | hy
  · have hlo := rsp_sub (x := rspOf m0) (n := frameSize) (by omega)
    refine apart_of_disj (by unfold NoWrap; rw [hlo]; omega) hpos (by omega) fun i hi hin ↦ ?_
    apply (hb i hi).2.1
    rw [inRange_nat (by unfold NoWrap; rw [hlo]; omega), hlo] at hin
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · obtain ⟨-, hnwo, -⟩ := h.1.2.2.1 y hy
    have hpos' : 0 < y.2 := by
      simp only [objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl <;> exact Nat.zero_lt_succ _
    exact apart_of_disj hnwo hpos hpos' fun i hi ↦ (hb i hi).2.2 y hy

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev gE (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize labs

theorem entry_regions (m0 : MachineData) : entry.regions (gE m0) = regs8 m0 := by
  show ((17, frameSize + 8) :: (([(Reg64.rdi.idx, 40), (Reg64.r8.idx, 16), (Reg64.rsi.idx, 88)] ++
    labs.mapIdx fun j q ↦ (18 + j, q.2)))).map (fun p ↦ (gE m0 p.1, p.2)) = _
  rfl

omit [Host] in
/-- The low 32 bits of a sign extension. -/
theorem signExtend_mod (v : BitVec 32) : (v.signExtend 64).toNat % 2 ^ 32 = v.toNat := by
  have h : (v.signExtend 64).setWidth 32 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show i < 64 by omega, ite_true]
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at this

omit [Host] in
/-- A relative jump table's entry as a byte of the difference of the labels. -/
theorem jt_byte [Kraken.Labels] {t tab : BitVec 64} {v : BitVec 32} (hv : tab + v.signExtend 64 = t)
    {i : Nat} (hi : i < 4) :
    (v.toNat / 256 ^ i % 256).toUInt8 = byteOf (BinOp.apply .sub .W64 t tab) i := by
  have ht : BinOp.apply .sub .W64 t tab = v.signExtend 64 := by
    show ext .W64 (low .W64 t - low .W64 tab) = _
    rw [low_W64, low_W64, ext_W64, ← hv]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [ht]
  unfold byteOf
  apply UInt8.toNat.inj
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  have h8 : (2 : Nat) ^ (8 * i) = 256 ^ i := by rw [Nat.pow_mul]
  rw [h8, ← signExtend_mod v]
  have := ProverX64V3Clmul.Shim.DecodeOp.digit_eq (v.signExtend 64).toNat 0 i hi
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at this
  rw [this, h8]
  omega

/-- **The entry's known words**: the jump tables' entries, the pool, `free`'s GOT slot. -/
theorem entry_words (h : DecodeHintPre rt S σ0 names arms m0) {k : Nat} :
    ∀ w ∈ labWords, ∀ i < w.n,
      m0.dmem.get? ((entry0.envAt k (gE m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry0.envAt k (gE m0) m0)) i) := by
  have hb : ∀ j (hj : j < labs.length), (entry0.envAt k (gE m0) m0).base (4 + j) =
      (Kraken.label! labs[j].1).toBitVec := fun j hj ↦ by
    have := entry_label_base (fsz := frameSize)
      (rest := [(Reg64.rdi.idx, 40), (Reg64.r8.idx, 16), (Reg64.rsi.idx, 88)]) (labs := labs)
      (lw := labWords) (ret := 0) (ro := roRs) (bd := []) (m0 := m0) (k := k) hj
    exact this
  obtain ⟨-, -, -, -, -, -, -, -, -, hpools, hjt0, hjt1⟩ := id h
  have jt : ∀ (r : Nat) (tab : Label) (ts : List Label), (hr : r - 4 < labs.length) → 4 ≤ r →
      labs[r - 4].1 = tab → RelJtAt m0.dmem tab ts →
      ∀ w ∈ jtWords r tab ts, ∀ i < w.n,
        m0.dmem.get? ((entry0.envAt k (gE m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (byteOf (w.v.eval (entry0.envAt k (gE m0) m0)) i) := by
    intro r tab ts hr h4 hl hrel w hw i hi
    simp only [jtWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    obtain ⟨-, -, hent⟩ := hrel
    obtain ⟨v, hbytes, hv⟩ := hent j hj
    have hbase := hb (r - 4) hr
    rw [show 4 + (r - 4) = r by omega, hl] at hbase
    simp only at hi ⊢
    rw [hbase, BitVec.ofNat_add, ← BitVec.add_assoc, hbytes i (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg some (jt_byte hv hi)
  intro w hw i hi
  simp only [labWords, poolWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (hw | hw) | rfl | rfl | rfl
  · exact jt 4 ".LJTI18_0" jt0 (by decide) (by decide) rfl hjt0 w hw i hi
  · exact jt 5 ".LJTI18_1" jt1 (by decide) (by decide) rfl hjt1 w hw i hi
  · have hp := (hpools (".LCPI18_0", [1, 0, 0, 0] ++ List.replicate 12 0)
      (List.mem_singleton_self _)).1
    have hbase := hb 2 (by decide)
    simp only at hi ⊢
    rw [hbase, show labs[2].1 = ".LCPI18_0" from rfl, hp (0 + i) (by simp; omega)]
    simp only [Nat.zero_add]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals (simp only [Sym.eval]; rfl)
  · have hp := (hpools (".LCPI18_0", [1, 0, 0, 0] ++ List.replicate 12 0)
      (List.mem_singleton_self _)).1
    have hbase := hb 2 (by decide)
    simp only at hi ⊢
    rw [hbase, show labs[2].1 = ".LCPI18_0" from rfl, hp (8 + i) (by simp; omega)]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals (simp only [Sym.eval]; rfl)
  · have hbase := hb 3 (by decide)
    simp only at hi ⊢
    obtain ⟨hgs, -, -⟩ := h.1.2.1.2.2.2.2.1
    have hw := (hgs "free" (by decide)).1
    rw [hbase, Nat.zero_add]
    rw [show (Kraken.label! labs[3].1).toBitVec = gotAddr "free" from rfl, hw.byte hi]
    unfold byteOf
    congr 2
    rw [Nat.pow_mul]
    rfl

omit [Host] in
theorem frameRs_length (m0 : MachineData) : (frameRs frameSize objs m0).length = 3 := rfl

/-- A region of `regs8`: the frame or an object (index below `3`), or a read-only one. -/
theorem regs8_get {m0 : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (regs8 m0)[r]? = some (b, n)) :
    (r < 3 ∧ (frameRs frameSize objs m0)[r]? = some (b, n)) ∨ (3 ≤ r ∧ (b, n) ∈ ros m0) := by
  unfold regs8 at h
  by_cases hr : r < 3
  · rw [List.getElem?_append_left (by rw [frameRs_length]; exact hr)] at h
    exact .inl ⟨hr, h⟩
  · rw [List.getElem?_append_right (by rw [frameRs_length]; omega)] at h
    exact .inr ⟨by omega, List.mem_of_getElem? h⟩

/-- **The regions' bytes are the function's**, none wrapping. -/
theorem regs8_ent (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) :
    ∀ x ∈ regs8 m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S frameSize m0 [] (x.1 + BitVec.ofNat 64 i) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (frame_facts h.1 (Callees.oldOk_nil _ _ _) hS).1 x hx
  · exact ⟨(ros_ok h x hx).1, fun i hi ↦ ros_ent h hS hx hi⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {k : Nat} :
    (entry0.envAt k (gE m0) m0).WFRo := by
  have he : (entry0.envAt k (gE m0) m0).regions = regs8 m0 := entry_regions m0
  have hent := regs8_ent h hS
  have hfp := (frame_facts h.1 (Callees.oldOk_nil _ _ _) hS).2
  refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
  · rw [he] at hr
    exact (hent _ (List.mem_of_getElem? hr)).1
  · rw [he] at hr
    exact ((hent _ (List.mem_of_getElem? hr)).2 i hi).1
  · rw [he] at hr hr'
    have hr3 : r < 3 := by
      by_contra hc
      apply hro
      show r ∈ roRs
      rcases regs8_get hr with ⟨h3, -⟩ | ⟨-, hx⟩
      · omega
      · have hlt : r < 8 := by
          have := (List.getElem?_eq_some_iff.mp hr).1
          simpa [regs8, frameRs, objAddrs, ros] using this
        simp only [roRs, List.mem_cons, List.not_mem_nil, or_false]
        omega
    rcases regs8_get hr with ⟨-, hx⟩ | ⟨h3, -⟩
    · rcases regs8_get hr' with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp hy
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := List.pairwise_iff_getElem.mp hfp r r' hi hj hlt
          rw [hi', hj'] at this
          exact this
        · have := List.pairwise_iff_getElem.mp hfp r' r hj hi hlt
          rw [hi', hj'] at this
          exact this.symm
      · exact (ros_apart h hS hy (List.mem_of_getElem? hx)).symm
    · omega

theorem entry_out (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry0.regions (gE m0))[r]? = some (b, n) →
      ∀ i < n, ¬ OutD σ0 S m0 (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦ by
  rw [show entry0.regions (gE m0) = regs8 m0 from entry_regions m0] at hr
  exact ((regs8_ent h hS _ (List.mem_of_getElem? hr)).2 i hi).2

/-- **The entry**: the caller's state at `decode_hint`'s address is at `entry`. -/
theorem entry_at (h : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {k : Nat} :
    At2 k m0 frameSize (OutD σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (gE m0)
      ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) := by
  have h0 : At2 k m0 frameSize (OutD σ0 S m0) NoH entry0 (fun _ d ↦ d.df = false) (gE m0)
      ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) :=
    (At2.entry2 (entry_wf h hS) (entry_words h) (entry_out h hS) h.1.1).toRel
  refine ⟨h0.pc, h0.fixed, h0.wf, ?_, h0.kept, h0.frame, h0.outer, h0.born, h0.p⟩
  exact { regs := h0.m.regs, flags := h0.m.flags, regions := h0.m.regions, mem := h0.m.mem,
          labels := h0.m.labels, bounds := h0.m.bounds, aliases := h0.m.aliases,
          outside := h0.m.outside, known := h0.m.known, roRegions := h0.m.roRegions,
          df := h0.m.df
          vregs := fun r ls hl ↦ by
            change vlookup r [(.mm0, lanes0)] = some ls at hl
            simp only [vlookup] at hl
            split at hl
            · cases hl
              rename_i hr
              subst hr
              intro j hj
              have hj8 : j < 8 := by simp only [AvxWidth.bits] at hj; omega
              simp only [vlaneAt, lanes0, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj8, Option.map_some, Option.getD_some]
              rfl
            · cases hl }

end

end

end ProverX64V3Clmul.Shim.DecodeHint
