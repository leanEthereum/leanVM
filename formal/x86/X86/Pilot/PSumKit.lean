module

public import X86.Pilot.PSumCuts
public import X86.Cfg.Tac2

/-!
# `sumcheck::product_sumcheck`: the frame's geometry, ranges kept, congruences

Region 0 of every walk starts at `r0 m`, 16 below the body's RSP `B m`. The written ranges (`wrL`) miss the entry's
blocks (`notBlk0`), so data memory there is kept (`mapped_wr`).
-/

namespace X86.Pilot.PSumKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.PSumDefs X86.Pilot.PSumCuts
open X86.Pilot.StackOpenDefs (PSOk at')
open X86.Pilot.ADCallees (Sep InAny blkR)

@[expose] public section

/-- Region 0's base. -/
def r0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 216

theorem b_r0 (m : MachineData) : B m = r0 m + BitVec.ofNat 64 16 := by
  unfold B r0
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

section
variable [AllocModel]

/-- **The geometry**: RSP, `B`, region 0 and the stack range as numbers. -/
structure Geo (m : MachineData) : Prop where
  sp : stack + KS ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 16 ≤ 2 ^ 64
  b : (B m).toNat = (rspOf m).toNat - 200
  r : (r0 m).toNat = (rspOf m).toNat - 216
  s : (Stack m).1.toNat = (rspOf m).toNat - (stack + KS)
  sz : (Stack m).2 = stack + KS + 16
  al : (rspOf m).toNat % 16 = 8

variable [XHostV]

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hsp := hpre.sp
  have hn := hpre.sN
  have hs : (Stack m).1.toNat = (rspOf m).toNat - (stack + KS) := toNat_below hsp
  unfold NoWrap at hn
  rw [hs] at hn
  have hk : KS = 856 := rfl
  exact ⟨hsp, by simp only [Stack] at hn; omega, toNat_below (by omega), toNat_below (by omega), hs, rfl, hpre.al⟩

omit [XHostV] in
/-- A vector's block does not wrap. -/
theorem blk_nw {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) : NoWrap (blkR d v 16).1 (blkR d v 16).2 := by
  simp only [blkR, blkAt]
  split
  · unfold NoWrap; have := (ptrAt d v).isLt; omega
  · rename_i h0
    exact (h.own h0).2.2.2.1

/-- The written ranges do not wrap. -/
theorem wr_nw {m : MachineData} (hpre : Pre m) : ∀ r ∈ wrL m, NoWrap r.1 r.2 := by
  intro r hr
  simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩⟩ := hw
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpre.sN
  · exact h1
  · exact h2.mono (show 256 ≤ 280 by decide)
  · exact h3
  · exact h4
  · exact base_nw

/-- The entry's blocks do not wrap. -/
theorem blk0_nw {m : MachineData} (hpre : Pre m) : ∀ r ∈ blk0L m, NoWrap r.1 r.2 := by
  intro r hr
  simp only [blk0L, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hv := hpre.vec
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  rcases hr with rfl | rfl | rfl
  · exact blk_nw hv.1
  · exact blk_nw hv.2
  · exact blk_nw hpre.psOk.stream

omit [AllocModel] [XHostV] in
/-- No common byte of two apart ranges that do not wrap. -/
theorem notIn_of_apart {a b q : BitVec 64} {n k : Nat} (h : n ≠ 0 → k ≠ 0 → Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange a n q) : ¬InRange b k q := by
  intro hq'
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hq
  rw [inRange_iff hb] at hq'
  have := h (by omega) (by omega)
  unfold Apart at this
  omega

/-- **The written ranges miss the entry's blocks.** -/
theorem notBlk0 {m : MachineData} (hpre : Pre m) {r : BitVec 64 × Nat} (hr : r ∈ wrL m) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬Blk0 m q := by
  rintro ⟨b, hb, hqb⟩
  have hs := hpre.sep
  unfold X86.Pilot.ADCallees.Sep at hs
  rw [List.pairwise_append] at hs
  exact notIn_of_apart (hs.2.2 r hr b hb) (wr_nw hpre r hr) (blk0_nw hpre b hb) hq hqb

/-- **A written range mapped at the entry is mapped at every cut.** -/
theorem mapped_wr {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) {r : BitVec 64 × Nat}
    (hr : r ∈ wrL m) (hmap : Mapped m.dmem r.1 r.2) : Mapped st.data.dmem r.1 r.2 := by
  intro i hi
  have hnw := wr_nw hpre r hr
  unfold NoWrap at hnw
  refine bd.ko _ (notBlk0 hpre hr ?_) (hmap i hi)
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The stack mapped at every cut. -/
theorem stack_ok {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) :
    Mapped st.data.dmem (Stack m).1 (Stack m).2 ∧ NoWrap (Stack m).1 (Stack m).2 :=
  ⟨mapped_wr hpre bd (r := Stack m) (by simp [wrL]) hpre.sM, hpre.sN⟩

/-- Region 0 mapped at every cut. -/
theorem r0_ok {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) :
    Mapped st.data.dmem (r0 m) 232 ∧ NoWrap (r0 m) 232 := by
  obtain ⟨hm, hn⟩ := stack_ok hpre bd
  obtain ⟨hsp, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  exact part_ok hm hn (Kept.refl _) (by omega_only [hsp, hr, hs, hk]) (by omega_only [hsp, hr, hs, hsz, hk])

/-- Region 0's base is 16-byte aligned. -/
theorem r0_al {m : MachineData} (hpre : Pre m) : (r0 m).toNat % 2 ^ 4 = 0 := by
  obtain ⟨hsp, -, -, hr, -, -, hal⟩ := geo hpre
  have hk : KS = 856 := rfl
  rw [hr]
  omega_only [hsp, hal, hk]

/-! ## Congruences -/

omit [XHostV] in
theorem _root_.X86.Pilot.PSumCuts.Body.congr {m : MachineData} {st st' : MachineState} (h : Body m st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data)
    (hdf : st'.data.df = st.data.df) : Body m st' :=
  ⟨hsp.trans h.rsp, hd ▸ h.ws, hdf.trans h.df, hd ▸ h.fr, hd ▸ h.ko, hd ▸ h.lv⟩

omit [XHostV] in
theorem _root_.X86.Pilot.PSumCuts.Rd.congr {m : MachineData} {g : G} {st st' : MachineState} (h : Rd m g st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df)
    (h14 : reg st'.data .r14 = reg st.data .r14) : Rd m g st' :=
  ⟨h.bd.congr hd hsp hdf, hd ▸ h.mem, h.gk, hd ▸ h.ea, hd ▸ h.eb, hd ▸ h.ep, hd ▸ h.lp, hd ▸ h.pcap, h14.trans h.r14⟩

end

end

end X86.Pilot.PSumKit
