module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.Coarsen.Entry

/-!
# `gkr::coarsen`: the return

`post_of_rt`: at a return whose memory differs from the entry's only in the frame, the result, the
runtime's memory, the stack below the frame and what was not data memory, with the result's three
words a `Vec` of the model's runs and the runtime at a state that keeps the entry's live blocks,
`CoarsenPost` holds. `owned_of_newBlk`: a block the function allocated is the result's own.
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance

set_option Elab.async false

@[expose] public section

/-! ## A leaf's values -/

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) :
    (c.envAt k g d).vars j = g j := rfl


/-- A `usize` a leaf wrote: the word at `off` of region `r`. -/
theorem usize_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes (word_at hm hb hoff hw)

/-- A `usize` a cut knows and a leaf did not overwrite. -/
theorem usize_known [Kraken.Labels] {env : Env} {Sc Sy : SState} {d m : MachineData}
    (hc : Match env Sc d) (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n) (hw : (⟨r, off, 8, v⟩ : Write) ∈ Sc.known)
    (hn : ∀ t < 8, findWrite r (off + t) Sy.mem = none) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes fun t ht => by
    rw [addr_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hn t ht]
    have := hc.known _ hw t ht
    rw [Env.base_eq hb] at this
    exact this

/-- The word a load reads from a `usize`. -/
theorem load_usize {env : Env} {r off : Nat} {b : BitVec 64} {n v : Nat}
    (hb : env.regions[r]? = some (b, n)) (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 off) v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  have hbase : env.base r = b := Env.base_eq hb
  have hby := bytes_of_usizeAt h
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off)
      ((List.range 8).map (byteOf (BitVec.ofNat 64 v))) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbase, hby i hi, List.getElem_map, List.getElem_range]
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf (BitVec.ofNat 64 v) 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {ones : List (Nat × Nat)}
  {m0 m' : MachineData}

/-- The outer memory is the runtime's or the scratch stack. -/
theorem out_scratch (hB : Base rt S σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The frame's 96 bytes below RSP are scratch. -/
theorem frame_scratch (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **A block the function allocated was handed out** during the call. -/
theorem handed_of_newBlk (hB : Base rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hnb : NewBlk σ0 m0 σ m' b n) : Handed S σ0 σ (fun _ ↦ False) m0 m' b n := by
  refine ⟨hnb.1, hnb.2.1, fun i hi => ⟨?_, (hnb.2.2 i hi).2, fun hs => ?_⟩⟩
  · rcases (hnb.2.2 i hi).1 with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨hm, ho⟩ := stack_ok hB hs
    rcases (hnb.2.2 i hi).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A block the function allocated is the result's own.** -/
theorem owned_of_newBlk (hB : Base rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hnb : NewBlk σ0 m0 σ m' b n) (hmem : (b, n) ∈ σ.live) :
    Owned S σ0 σ (fun _ ↦ False) m0 m' b n :=
  .inr ⟨n, Nat.le_refl _, handed_of_newBlk hB hnb, hmem⟩

/-- **The live blocks after the function**: the entry's, the block it allocated (of capacity `cap`,
not `0`) first, handed out. -/
theorem live_of_newBlk (hB : Base rt S σ0 m0) {b : BitVec 64} {cap : Nat} (hc0 : cap ≠ 0)
    (hnb : NewBlk σ0 m0 σ m' b (16 * cap)) (hl : σ.live = (b, 16 * cap) :: σ0.live) :
    (cap = 0 ∧ σ.live = σ0.live) ∨
      (cap ≠ 0 ∧ Handed S σ0 σ (fun _ ↦ False) m0 m' b (16 * cap) ∧ σ.live = (b, 16 * cap) :: σ0.live) :=
  .inr ⟨hc0, handed_of_newBlk hB hnb, hl⟩

/-- `post_of` for a run that states what it keeps with `rtRel`. -/
theorem post_of_rt (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {p : BitVec 64} {cap len : Nat}
    (hsv : SavedRel (NativeRustcX64.Sym.Cfg.rtRel σ0.own) m0 m') (hdf : m'.df = false)
    (hso : SameOutside m0.dmem m'.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a))
    (hrt : RtAt rt σ0 m0 σ m') (hkl : KeepsLive σ0 σ)
    (hc : UsizeAt m'.dmem (reg m0 .rdi) cap) (hpw : UsizeAt m'.dmem (off (reg m0 .rdi) 8) p.toNat)
    (hl : UsizeAt m'.dmem (off (reg m0 .rdi) 16) len)
    (hlen : len = (ProverAsm.Model.Gkr.coarsen ones 1).length) (hle : len ≤ cap)
    (hcap : cap < 2 ^ 63) (hp0 : p ≠ 0) (hp8 : p.toNat % 8 = 0)
    (hr : RangesAt m'.dmem p (ProverAsm.Model.Gkr.coarsen ones 1))
    (how : Owned S σ0 σ (fun _ ↦ False) m0 m' p (16 * cap))
    (_hlv : (cap = 0 ∧ σ.live = σ0.live) ∨
      (cap ≠ 0 ∧ Handed S σ0 σ (fun _ ↦ False) m0 m' p (16 * cap) ∧ σ.live = (p, 16 * cap) :: σ0.live)) :
    CoarsenPost rt S σ0 ones m0 m' := by
  subst hlen
  refine ⟨σ, p, cap, hdf, ⟨NativeRustcX64.Sym.Cfg.rtPost_saved hsv fun _ h => h, hrt.1, hrt.2.1.1, hso.mono fun a h => ?_, fun a h => ?_, hrt.2.1.2⟩, fun a h => ?_, hkl,
    ⟨cap, hc, hpw, hl, hle, hcap, hp0, hp8⟩, hr, hc, how⟩
  · rcases h with h | h | h | h | h
    · exact .inr (.inl (frame_scratch hpre.base hS h))
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · rcases out_scratch hpre.base h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · rcases hrt.2.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact hrt.2.2 a h

/-- The number of runs read at a cut: from the next run's address, ghost 20. -/
def jOf (m0 : MachineData) (g : Nat → BitVec 64) : Nat := (g 20 - reg m0 .rsi).toNat / 16

theorem jOf_eq (hpre : CoarsenPre rt S σ0 ones m0) {g : Nat → BitVec 64} {j : Nat}
    (hj : j ≤ ones.length) (h20 : g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j)) : jOf m0 g = j := by
  have := len16 hpre
  unfold jOf
  rw [h20, add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Where a run of `coarsen` ends: the return with `CoarsenPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (ones : List (Nat × Nat)) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CoarsenPost rt S σ0 ones m0 st.data) ∨
    AtStop st

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 96 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hB hS h1 h2
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The ranges a leaf may write and the exit's: the frame's 96 bytes, the result's 24. -/
def FrRes (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q == (0, 0, 96) || q == (1, 0, 24)

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState}

/-- **A byte of the frame's or the result's range.** -/
theorem inLim_fr {rel : Option (BitVec 64 → Prop)}
    (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) (hrs0 : c.rs[0]? = some (17, 104))
    (hrs1 : c.rs[1]? = some (5, 24)) {lim : List (Nat × Nat × Nat)} (hl : FrRes lim = true)
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) lim a) :
    InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 b sz hb
  simp only [FrRes, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl q hq with rfl | rfl
  · rw [Cut.regions_get, hrs0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA] at h1 h2 hnw
    have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
    dsimp only at h1 h2
    exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · rw [Cut.regions_get, hrs1] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    rw [h5] at h1 h2 hnw
    dsimp only at h1 h2
    exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

/-- A byte of the result's range is the function's to read until the exit. -/
theorem res_mine' (hB : Base rt S σ0 m0) {a : BitVec 64}
    (h : InRange (reg m0 .rdi) 24 a) : Mine σ0 S m0 a := by
  obtain ⟨⟨hnw, -⟩, -⟩ := hB.2.2.1 (reg m0 .rdi, 24) (by simp)
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 24) h.1 h.2
  exact res_mine hB hi

/-- **The runtime across a leaf** that writes the frame or the result only. -/
theorem rtAt_leaf (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 104))
    (hrs1 : c.rs[1]? = some (5, 24)) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrRes lim = true)
    (hrt : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  refine hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => ?_)
    fun l hsym i hi ha => ?_
  · rcases inLim_fr hB hS hA hrs0 hrs1 hl ha with h | h
    · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
      exact frame_not_own hB hS hrt (by omega) (by omega)
    · exact mine_not_own hrt (res_mine' hB h)
  · obtain ⟨hg, hgr⟩ := got_mine hB hsym hi
    rcases inLim_fr hB hS hA hrs0 hrs1 hl ha with h | h
    · rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
      exact hg.2.2 (frame_stack hB hS (by omega) (by omega))
    · exact hgr h

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf (hm : Match (c.envAt k g st.data) Sy st'.data) : st'.data.df = st.data.df :=
  hm.df

/-- **The exit's frame**: a return from a cut whose dirty ranges and the exit's writes are the
frame's and the result's. -/
theorem exit_frame {rel : Option (BitVec 64 → Prop)}
    (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) (hrs0 : c.rs[0]? = some (17, 104))
    (hrs1 : c.rs[1]? = some (5, 24)) {lim : List (Nat × Nat × Nat)}
    (hl : FrRes (c.dirty ++ lim) = true)
    (h : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a) :=
  h.mono fun a h => by
    rcases h with h | h | h | h
    · exact (inLim_fr hB hS hA hrs0 hrs1 hl h).elim .inl fun h => .inr (.inl h)
    · exact h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl h)))

end

end

end ProverAsm.Bus.X64.Coarsen
