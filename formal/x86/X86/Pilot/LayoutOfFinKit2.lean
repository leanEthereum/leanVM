module

public import X86.Pilot.LayoutOfFinKit
public import X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: `FSk` through a frame walk

A walk writing frame offsets below the headers or above them, missing the caller's words, the body's words, the
frame's word 64 and the vector's header, keeps `FSk` (`FSk.walk`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- The frame words `FSk` reads: 64 and the vector's header. -/
def fsWk (d : DataMem) (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, word d (F m + 64#64)), (144, word d (F m + 144#64)), (152, word d (F m + 152#64)),
    (160, word d (F m + 160#64))]

variable [XHostV] [AllocModel]

/-- **`FSk` through a frame walk.** -/
theorem FSk.walk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q : BitVec 64} {cs : List (BitVec 64)}
    {st st1 : MachineState} (h : FSk m d0 q cs st) {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {R : List (BitVec 64 × Nat)} (hR : R[0]? = some (Fb m, 960))
    (hm : Match (Env.ofMachine st.data R vars ret) S st1.data) (hwf : (Env.ofMachine st.data R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : limOk lim = true)
    (hl9 : lim.all (fun q => decide (q.2.2 ≤ 960)) = true)
    (hav : wordsAvoid (wsh (ws m)) 0 960 lim = true) (hav2 : wordsAvoid (wsh (fws m)) 0 960 lim = true)
    (hav3 : wordsAvoid (wsh (fsWk st.data.dmem m)) 0 960 lim = true) (hrsp : rspOf st1.data = F m)
    (h12 : reg st1.data .r12 = reg st.data .r12) (hbp : reg st1.data .rbp = reg st.data .rbp)
    (h15 : reg st1.data .r15 = reg st.data .r15) : FSk m d0 q cs st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := h.fx.k0
  have f0 := frR hm hwf hw (r := 0) hR (limOk_r hl)
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f0 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp, h1, h2⟩ := hx
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases this.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  have htb : WordsAt st.data.dmem (F m) (fsWk st.data.dmem m) := fun p hp => by
    simp only [fsWk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have htb1 := of_wsh (WordsAt.walk1 (wsh_of htb) hm hwf hw hR hav3 (limOk_r hl))
  have e64 := htb1 _ (show (64, word st.data.dmem (F m + 64#64)) ∈ fsWk st.data.dmem m by simp [fsWk])
  have e144 := htb1 _ (show (144, word st.data.dmem (F m + 144#64)) ∈ fsWk st.data.dmem m by simp [fsWk])
  have e152 := htb1 _ (show (152, word st.data.dmem (F m + 152#64)) ∈ fsWk st.data.dmem m by simp [fsWk])
  have e160 := htb1 _ (show (160, word st.data.dmem (F m + 160#64)) ∈ fsWk st.data.dmem m by simp [fsWk])
  have hcap : capAt st1.data.dmem (F m + 144#64) = capAt st.data.dmem (F m + 144#64) := by
    unfold capAt; rw [e144]
  have hptr : PushKit.ptrAt st1.data.dmem (F m + 144#64) = PushKit.ptrAt st.data.dmem (F m + 144#64) := by
    unfold PushKit.ptrAt; rw [off2]; exact e152
  have hlen : lenAt st1.data.dmem (F m + 144#64) = lenAt st.data.dmem (F m + 144#64) := by
    unfold lenAt; rw [off2]; rw [show F m + BitVec.ofNat 64 (144 + 16) = F m + 160#64 from rfl, e160]
  have hmiss : ∀ {p : BitVec 64} {n : Nat}, (∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) →
      ∀ i < n, ¬∃ x ∈ lim, (Fb m).toNat + x.2.1 ≤ (p + BitVec.ofNat 64 i).toNat ∧
        (p + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 := fun hp i hi => lim_miss hpre hk0 hl9 (hp i hi)
  have hkl : 16 * (ksOf m).length = 16 * nCols := by rw [ks_len]
  refine ⟨hrsp, KFix.walkR hpre h.fx hR hm hwf hw hl hav hav2, h.q0, e64.trans h.w64,
    h.kb.keep f0 (hmiss h.q0) (hlv _), h.ks.keep f0 (by rw [hkl]; exact hmiss h.q0), ?_, hlen.trans h.len,
    h12.trans h.r12, hbp.trans h.rbp, h15.trans h.r15⟩
  rw [hcap, hptr]
  exact h.cv.keep f0 (fun hc => hmiss (h.cv.own hc).2.2.2.2.2.1) (fun _ => hlv _)

end

end X86.Pilot.LayoutOf
