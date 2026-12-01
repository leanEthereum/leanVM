module

public import X86.Pilot.WhirCommitPDTXDefs
public import X86.Pilot.WhirCommitPDTXWalks
public import X86.Pilot.WhirCommitPDTKit5
public import X86.Pilot.WhirCommitPDMTDefs

/-!
# `commit_words`: `XR` through a change

`NotXR`: a byte off `XR`'s frame words (`xrW`), the leaves' block and the codeword's. `XR.keep`: `XR` through a change
in `Xf` off those, the caller's words, data memory and the registry's entries at data memory kept. `notXR_lim`: a
walk's region-0 byte off `xrW`; `notXR_lo`: a callee's `LoW` byte. `XR.walk`: through a walk writing region 0.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `XR`'s frame words. -/
def xrW : List Nat := [176, 184, 272, 40, 96, 192, 280]

section
variable [XHostV] [AllocModel]

/-- A byte off what `XR` reads. -/
structure NotXR (m : MachineData) (p : BitVec 64) (d : DataMem) (x : BitVec 64) : Prop where
  fws : ∀ o ∈ xrW, ¬((B0 m).toNat + 16 + o ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 16 + o + 8)
  lb : ¬InRange (fw m d 176) (32 * 2 ^ (argsOf m).ld) x
  cb : ¬InRange p (32768 * (argsOf m).items) x

omit [XHostV] [AllocModel] in
theorem xrW_le {o : Nat} (h : o ∈ xrW) : o + 8 ≤ 1152 := by
  simp only [xrW, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **`XR` through a change** in `Xf` off what it reads. -/
theorem XR.keep {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XR SX m p d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hX : ∀ x, X x → Xf SX m x ∧ NotXR m p d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) : XR SX m p d' := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have fK : ∀ o ∈ xrW, fw m d'.dmem o = fw m d.dmem o := fun o ho => by
    have hol := xrW_le ho
    exact hf.word fun j hj hx => (hX _ hx).2.fws o ho (by rw [frame_word_nat hBn hol hj]; omega)
  have e176 := fK 176 (by simp [xrW])
  have cn := cwN hpre
  have hit := cn.it
  have hc0 := cn.c0
  have hfx := h.fx
  have l0 : ∀ {a : BitVec 64} {n : Nat}, Blk m.dmem d.dmem a n → 0 < n → live d'.dmem a = live d.dmem a :=
    fun hb hn => by
      have hm0 := hb.map 0 hn
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
      exact hlv _ hm0
  have hpos : 0 < 32 * 2 ^ (argsOf m).ld := by have := Nat.two_pow_pos (argsOf m).ld; omega
  refine ⟨⟨hcf, (hfx.fr.trans hf).mono fun x hx => hx.elim id fun hx => (hX x hx).1,
    fun x hx => (hlv x (hfx.cf.kept x hx)).trans (hfx.lv x hx), ?_, ?_, hrg ∘ hfx.rg⟩, ?_, ?_, ?_, ?_, ?_,
    fun w hw => ?_,
    fun t ht j hj => ?_, ?_, ?_⟩
  · rw [fK 192 (by simp [xrW])]; exact hfx.w192
  · rw [fK 280 (by simp [xrW])]; exact hfx.w280
  · rw [e176]; exact h.lb.keep hk (l0 h.lb hpos)
  · rw [fK 184 (by simp [xrW])]; exact h.ln
  · rw [fK 272 (by simp [xrW])]; exact h.lw
  · exact h.db.keep hk (l0 h.db (by omega))
  · rw [e176]; exact h.aL
  · rw [← h.cw w hw]
    exact hf.word fun j hj hx => (hX _ hx).2.cb (by rw [← add_ofNat_add]; exact inRange_add h.db.nw (by omega))
  · rw [e176, ← h.lv t ht j hj]
    exact hf.word fun i hi hx => (hX _ hx).2.lb (by
      rw [← add_ofNat_add]; exact inRange_add h.lb.nw (by omega))
  · rw [fK 40 (by simp [xrW])]; exact h.w40
  · rw [fK 96 (by simp [xrW])]; exact h.w96

/-- **A walk's region-0 byte** is in `Xf` and off what `XR` reads. -/
theorem notXR_lim {SX : Nat} {m : MachineData} {p : BitVec 64} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : XR SX m p d) {lim : List (Nat × Nat × Nat)} (hl : limW xrW lim = true) {x : BitVec 64}
    (hx : ∃ r ∈ lim, (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) :
    Xf SX m x ∧ NotXR m p d.dmem x := by
  have cn := cwN hpre
  obtain ⟨r, hr, h1, h2⟩ := hx
  have hall := List.all_eq_true.mp hl r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hall
  refine ⟨xf_of_fr hpre hSX (by omega) (by omega), fun o ho hx => ?_,
    lim_notBlk hpre hSX h.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) hl ⟨r, hr, h1, h2⟩,
    lim_notBlk hpre hSX h.db (by have := cn.c0; have := cn.it; omega) hl ⟨r, hr, h1, h2⟩⟩
  rcases hall.2 o ho with h3 | h3 <;> omega

/-- **A callee's `LoW` byte** is in `Xf` and off what `XR` reads. -/
theorem notXR_lo {SX : Nat} {m : MachineData} {p : BitVec 64} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : XR SX m p d) {x : BitVec 64} (hx : LoW SX m d.dmem x) : Xf SX m x ∧ NotXR m p d.dmem x := by
  have cn := cwN hpre
  have hk := h.fx.cf.kept
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX hk
  refine ⟨lo_xf hpre hSX hk hx, fun o ho h2 => ?_,
    lo_notBlk hpre hSX h.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) hx,
    lo_notBlk hpre hSX h.db (by have := cn.c0; have := cn.it; omega) hx⟩
  have hol := xrW_le ho
  have hj : x.toNat - ((B0 m).toNat + 16 + o) < 8 := by omega
  have e := frame_word_nat hBn hol hj
  have hxe : G m + BitVec.ofNat 64 o + BitVec.ofNat 64 (x.toNat - ((B0 m).toNat + 16 + o)) = x :=
    BitVec.eq_of_toNat_eq (by rw [e]; omega)
  exact lo_fw hpre hSX hk hol _ hj (by rw [hxe]; exact hx)

/-- **`XR` through a walk** writing region 0 off the caller's words and `XR`'s frame words. -/
theorem XR.walk [Labels] {SX : Nat} {m : MachineData} {p : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XR SX m p d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw : limW xrW lim = true) :
    XR SX m p st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  have hf := frR hm hwf hww hr hl
  have hcf := cf_walk0 h.fx.cf hm hwf hww hr hl hav
  exact ⟨h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => live_lim hpre hSX hw hf x)
    (fun x hx => notXR_lim hpre hSX h hw hx) (rgOf (live_lim hpre hSX hw hf) (hm.kept hwf)), hf⟩

end

end

end X86.Pilot.WhirCommit
