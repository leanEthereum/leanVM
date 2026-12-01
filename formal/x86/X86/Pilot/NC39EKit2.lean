module

public import X86.Pilot.NC39EKit
public import X86.Pilot.NC39EWalks

/-!
# `eq_sums`' fold block task: the term loop's cut and kit

The reduction's head (`R196`, the cut between the term loop and `field::mul`), and what a row's points keep through
frame writes (`hc_keepF`, `sv_keepF`, `vt_keepF`).
-/

namespace X86.Pilot.NC39EKit2

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39EKit
open X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The words a row's point keeps past a fold index's. -/
def hcO : List Nat := [168, 184, 192, 200, 208]
/-- The words saved across `field::mul`, `8 z0` and `lo`'s pointer. -/
def svO : List Nat := [216, 224, 232, 240, 248, 256]

omit [AllocModel] in
theorem avoid_one {lim : List (Nat × Nat)} {offs : List Nat} (h : avoidL offs lim = true) {o : Nat} (ho : o ∈ offs) :
    avoidL [o] lim = true := by
  simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
  exact List.all_eq_true.mp h o ho

variable [XHostV]

/-- At the reduction's head (196): every term of column `t`'s row `h` summed. -/
structure R196 (k : Nat) (m : MachineData) (b i h t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 196)
  hc : Hc m b i h p st.data
  sv : Sv m h st.data
  w216 : fwd m st.data 216 = z0W m h <<< 3
  t2 : t < nz m
  hit : z0 m h < clt m t
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 t
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (t + 1)
  rdx : st.data.regs.get64 .rdx = uw m h t (cnt m h t) 0 0
  r9 : st.data.regs.get64 .r9 = uw m h t (cnt m h t) 0 1
  rax : st.data.regs.get64 .rax = uw m h t (cnt m h t) 1 0
  r8 : st.data.regs.get64 .r8 = uw m h t (cnt m h t) 1 1
  vals : VT m b i h t p st.data.dmem

/-- **A row's point, through frame writes** that miss its words. -/
theorem hc_keepF {m : MachineData} (hpre : Pre m) {b i h : Nat} {p : BitVec 64} {d d' : MachineData}
    (hh : Hc m b i h p d) {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim))
    (hin : inFr lim = true) (hav : avoidL wsO lim = true) (hav2 : avoidL bkO lim = true)
    (hav3 : avoidL hcO lim = true) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') :
    Hc m b i h p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  exact ⟨rw_keepF hpre hh.rw hf hin hav hav2 hdf hk hrg, hh.i1, hh.i2,
    (word_keepL hg hf (avoid_one hav3 (o := 168) (by simp [hcO])) (by decide)).trans hh.w168,
    (word_keepL hg hf (avoid_one hav3 (o := 184) (by simp [hcO])) (by decide)).trans hh.w184,
    (word_keepL hg hf (avoid_one hav3 (o := 192) (by simp [hcO])) (by decide)).trans hh.w192,
    (word_keepL hg hf (avoid_one hav3 (o := 200) (by simp [hcO])) (by decide)).trans hh.w200,
    (word_keepL hg hf (avoid_one hav3 (o := 208) (by simp [hcO])) (by decide)).trans hh.w208, hh.hge, hh.hlt⟩

/-- **The saved words, through frame writes** that miss them. -/
theorem sv_keepF {m : MachineData} (hpre : Pre m) {h : Nat} {d d' : MachineData} (hs : Sv m h d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hav : avoidL svO lim = true) :
    Sv m h d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  exact ⟨(word_keepL hg hf (avoid_one hav (o := 224) (by simp [svO])) (by decide)).trans hs.w224,
    (word_keepL hg hf (avoid_one hav (o := 232) (by simp [svO])) (by decide)).trans hs.w232,
    (word_keepL hg hf (avoid_one hav (o := 240) (by simp [svO])) (by decide)).trans hs.w240,
    (word_keepL hg hf (avoid_one hav (o := 248) (by simp [svO])) (by decide)).trans hs.w248⟩

/-- A frame word through frame writes that miss it. -/
theorem fwd_keepF {m : MachineData} (hpre : Pre m) {d d' : MachineData} {lim : List (Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (FrL m lim)) {o : Nat} (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 336) :
    fwd m d' o = fwd m d o :=
  word_keepL (gp hpre).2.2.2 hf hav ho

/-- **The vector's slots, through frame writes.** -/
theorem vt_keepF {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {d d' : DataMem}
    (hblk : nA m ≠ 0 → Blk m d p (16 * nA m)) (hv : VT m b i h t p d) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : VT m b i h t p d' := fun t' ht => by
  have hB := hblk (by omega)
  have hn := hB.nw
  unfold NoWrap at hn
  have h16 : 16 * t' + 16 ≤ 16 * nA m := by omega
  rw [w128_keep hf fun j hj hx => T_notBlk hpre hB (frL_T hpre hin hx) (by
    rw [add_off, inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
    omega)]
  exact hv t' ht

end

end X86.Pilot.NC39EKit2
