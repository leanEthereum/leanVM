module

public import X86.Pilot.NC35TurnDefs
public import X86.Pilot.NC35BodyPre9

/-!
# `Terms::project`'s pool task (`New_call_35`): the turn's kit

What the turn's cuts keep through a change of the stack below the saves (a walk's writes, a callee's frame): `Body`
(`bd_stk`), `Tk` (`tk_stk`), the model's state in the heap (`ps_stk`), a frame word outside the change (`fwd_keep`).
-/

namespace X86.Pilot.NC35TurnKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs

@[expose] public section

variable [AllocModel]

/-- The frame table's offsets. -/
def tblO : List Nat := [24, 32, 56, 64, 72, 80, 88, 312, 336, 368, 1112, 1120, 1128, 1136, 1144, 1152, 1160, 1168,
  1176]

omit [AllocModel] in
theorem tbl_o (m : MachineData) (t : Nat) (A : Alc) : (tbl m t A).map Prod.fst = tblO := rfl

/-- The windows a change of the frame writes miss the constants' and the table's words (decided). -/
def winOk (lim : List (Nat × Nat)) : Bool :=
  ([16, 48, 320, 328, 344, 352, 360] ++ tblO).all fun o => decide (o + 8 ≤ 5888) &&
    lim.all fun w => decide (o + 8 ≤ w.1) || decide (w.2 ≤ o)

/-- **A frame word** outside a change below `G + lo` and from `G + hi`. -/
theorem fwd_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {lo hi o : Nat} (hhi : hi ≤ 5888)
    (hX : ∀ q, X q → q.toNat < (G m).toNat + lo ∨ (G m).toNat + hi ≤ q.toNat) (h1 : lo ≤ o)
    (h2 : o + 8 ≤ hi) :
    fwd m d' o = fwd m d o := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold fwd
  refine hf.word fun i hi' hx => ?_
  have e : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
    rw [add_off, toNat_add_ofNat _ _ (by omega_only [h2, hhi, hi', g4, g0, g1, g5])]; omega_only []
  rcases hX _ hx with a | a <;> rw [e] at a <;> omega_only [a, h1, h2, hi']

/-- A frame byte outside a change. -/
theorem fbyte_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) {o : Nat} (ho : o < 5888)
    (hX : ∀ q, X q → q.toNat < (G m).toNat + o ∨ (G m).toNat + o + 1 ≤ q.toNat) :
    d'.get? (G m + BitVec.ofNat 64 o) = d.get? (G m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine hf _ fun hx => ?_
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o :=
    toNat_add_ofNat _ _ (by omega_only [ho, g4, g0, g1, g5])
  rcases hX _ hx with a | a <;> rw [e] at a <;> omega_only [a]


/-- **`Body` through a change** of the stack below the saves, missing the constants' and the table's words. -/
theorem bd_stk {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hB : Body m t d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hd : winOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : Body m t d0 A st' := by
  unfold winOk at hd
  rw [List.all_append, Bool.and_eq_true] at hd
  exact ⟨hB.lo, hB.hi, h15, hsp, hbp,
    hB.cf.keep hf (sv_safe hpre hB.cf.kept fun q h => .inl (hX q h).2) hdf hk,
    ws_cst (ws_keep hpre (cst_ws hB.cst) hf lim hw _ rfl hd.1), ws_keep hpre hB.ws hf lim hw _ (tbl_o m t A) hd.2,
    heap_stk hpre hf hX hB.heap hk, (hB.fr.trans hf).mono fun q h => h.elim id fun h => .inl (stk_z hpre hX h),
    hB.kp.trans hk, fun q hq => (live_stk hpre hf hX q).trans (hB.lv q hq), hB.k0, hB.h0⟩

/-- **The model's state through a change** of the stack below the saves. -/
theorem ps_stk {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} {A : Alc} (hk0 : Kept m.dmem d0)
    (hH : Heap m t d0 d A) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) {s : PSt} (hs : PsMem m t d A s) :
    PsMem m t d' A s := by
  have rx : ∀ r < rgN m, ∀ o < 3136, ¬X (runA A r + BitVec.ofNat 64 o) := fun r hr o ho h => by
    have hb := hH.rb (by omega_only [hr])
    refine nb_out hpre hk0 hb (.inl (stk_z hpre hX h)) ?_
    unfold runA
    rw [add_off]
    exact in_at hb.nw (by omega_only [hr, ho])
  have rw8 : ∀ r < rgN m, ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr o ho =>
    hf.word fun i hi => by rw [add_off]; exact rx r hr (o + i) (by omega_only [ho, hi])
  refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr ht i hi => ?_, fun r hr i hi => ?_, fun r hr i hi => ?_⟩
  · have hcap := hH.qcap
    have h0 : A.qc ≠ 0 := fun h => by
      have : A.qc.toNat = 0 := by rw [h]; rfl
      omega_only [hcap, this, hi]
    rw [nb_word (hH.qb h0) hf (fun q h => nb_out hpre hk0 (hH.qb h0) (.inl (stk_z hpre hX h)))
      (by omega_only [hcap, hi])]
    exact hs.q i hi
  · rw [hf _ (by have := rx r hr 0 (by decide); rwa [BitVec.add_zero] at this)]
    exact hs.tag r hr
  · rw [rw8 r hr _ (by omega_only [hi])]; exact hs.fold r hr ht i hi
  · rw [rw8 r hr _ (by omega_only [hi])]; exact hs.mass r hr i hi
  · rw [rw8 r hr _ (by omega_only [hi])]; exact hs.sig r hr i hi

/-- **`Tk` through a change** of the stack below the saves, missing the constants', the table's and `last`'s tag's
words, R12 `h`. -/
theorem tk_stk {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hT : Tk m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hd : winOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (h12 : st'.data.regs.get64 .r12 = BitVec.ofNat 64 h)
    (h592 : ∀ q, X q → q.toNat < (G m).toNat + 592 ∨ (G m).toNat + 600 ≤ q.toNat) : Tk m t h d0 A st' := by
  exact ⟨bd_stk hpre hT.bd hf hX lim hw hd hk hdf hsp hbp h15, hT.lo, hT.hi, h12,
    (fwd_keep hpre hf (lo := 592) (hi := 600) (by decide) h592 (Nat.le_refl _) (Nat.le_refl _)).trans hT.w592⟩

/-- A change's windows miss the frame words `Fd` keeps (decided): 44, 168, `last`'s tag and words (592 to 1112),
`words` (1184 to 1696). -/
def fdOk (lim : List (Nat × Nat)) : Bool :=
  lim.all fun w => (decide (w.2 ≤ 44) || decide (45 ≤ w.1)) && (decide (w.2 ≤ 168) || decide (176 ≤ w.1)) &&
    (decide (w.2 ≤ 592) || decide (1112 ≤ w.1)) && (decide (w.2 ≤ 1184) || decide (1696 ≤ w.1))

/-- A frame word in a window `[lo, hi)` a change's windows miss. -/
theorem fwd_win {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {lim : List (Nat × Nat)}
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) {lo hi : Nat}
    (hl : ∀ w ∈ lim, w.2 ≤ lo ∨ hi ≤ w.1) (hhi : hi ≤ 5888) {o : Nat} (h1 : lo ≤ o) (h2 : o + 8 ≤ hi) :
    fwd m d' o = fwd m d o := by
  refine fwd_keep hpre hf hhi (fun q h => ?_) h1 h2
  rcases hw q h with ⟨w, hwl, a, b⟩ | a | a
  · rcases hl w hwl with c | c
    · exact .inl (by omega_only [b, c])
    · exact .inr (by omega_only [a, c])
  · exact .inl (by omega_only [a])
  · exact .inr (by omega_only [a, hhi])

omit [AllocModel] in
theorem fdOk_win {lim : List (Nat × Nat)} (h : fdOk lim = true) :
    (∀ w ∈ lim, w.2 ≤ 44 ∨ 45 ≤ w.1) ∧ (∀ w ∈ lim, w.2 ≤ 168 ∨ 176 ≤ w.1) ∧
      (∀ w ∈ lim, w.2 ≤ 592 ∨ 1112 ≤ w.1) ∧ (∀ w ∈ lim, w.2 ≤ 1184 ∨ 1696 ≤ w.1) := by
  unfold fdOk at h
  rw [List.all_eq_true] at h
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;> have := h w hw <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this <;> omega_only [this]

variable [XHostV] in
/-- **`Fd` through a change** of the stack below the saves, missing the constants', the table's and `Fd`'s words,
R12 `h`. -/
theorem fd_stk {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hD : Fd m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (h12 : st'.data.regs.get64 .r12 = BitVec.ofNat 64 h) : Fd m t h d0 A st' := by
  obtain ⟨w44, w168, w592, w1184⟩ := fdOk_win hd'
  refine ⟨tk_stk hpre hD.tk hf hX lim hw hd hk hdf hsp hbp h15 h12 fun q hq => ?_, ?_,
    (fwd_win hpre hf hw w168 (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hD.w168,
    fun x hx => (fwd_win hpre hf hw w1184 (by decide) (by omega_only []) (by omega_only [hx])).trans (hD.wd x hx),
    fun x hx => (fwd_win hpre hf hw w592 (by decide) (by omega_only []) (by omega_only [hx])).trans (hD.wl x hx)⟩
  · rcases hw q hq with ⟨w, hwl, a, b⟩ | a | a
    · rcases w592 w hwl with c | c
      · exact .inl (by omega_only [b, c])
      · exact .inr (by omega_only [a, c])
    · exact .inl (by omega_only [a])
    · exact .inr (by omega_only [a])
  · rw [fbyte_keep hpre hf (o := 44) (by decide) fun q hq => ?_]
    · exact hD.b44
    rcases hw q hq with ⟨w, hwl, a, b⟩ | a | a
    · rcases w44 w hwl with c | c
      · exact .inl (by omega_only [b, c])
      · exact .inr (by omega_only [a, c])
    · exact .inl (by omega_only [a])
    · exact .inr (by omega_only [a])

omit [AllocModel] in
/-- `VK` with the vector registers and R11 kept. -/
theorem vk_keep {m : MachineData} {st st' : MachineState} (hv : VK m st)
    (h : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st'.data.zmms.get512 r = st.data.zmms.get512 r)
    (h11 : st'.data.regs.get64 .r11 = st.data.regs.get64 .r11) : VK m st' :=
  ⟨(h _ (.head _)).trans hv.v4, (h _ (.tail _ (.head _))).trans hv.v5,
    (h _ (.tail _ (.tail _ (.head _)))).trans hv.v6,
    (h _ (.tail _ (.tail _ (.tail _ (.head _))))).trans hv.v7, h11.trans hv.r11⟩

variable [XHostV] in
/-- A read-only object's word, at the entry's value, at any cut. -/
theorem ro_w {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {t : Nat} {d0 : DataMem} {A : Alc}
    {st : MachineState} (hB : Body m t d0 A st) {j : Nat} (hj : j + 8 ≤ (oAt m o).2) :
    word st.data.dmem ((oAt m o).1 + BitVec.ofNat 64 j) = word m.dmem ((oAt m o).1 + BitVec.ofNat 64 j) :=
  ro_word hpre hP ho hB.k0 hB.hi hB.h0 hB.fr hj

end

end X86.Pilot.NC35TurnKit
