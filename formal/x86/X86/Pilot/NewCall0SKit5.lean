module

public import X86.Pilot.NewCall0SKit4

/-!
# `__aggregate_with`'s witness task (`New_call`): the layers' cuts through a walk, fresh blocks

A frame walk missing their words keeps `LF`, `KF` and `PK` (`lf_walk`, `kf_walk`, `pk_walk`, by `pkLim`); bytes fresh
since the head (`fresh_walk`), so a fresh block (`fb_walk`) and the words in it (`elV_walk`), stay.
-/

namespace X86.Pilot.NewCall0SKit5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SKit4

@[expose] public section

/-- A walk's ranges miss `PK`'s words and bytes. -/
def pkLim (lim : List (Nat × Nat × Nat)) : Bool :=
  ([56, 64, 80, 128, 248, 424, 440, 448, 456].all fun o => offLim o 8 lim) && offLim 16 8 lim && offLim 72 4 lim &&
    offLim 88 4 lim && offLim 144 16 lim && offLim 784 16 lim && offLim 1216 64 lim

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem dg_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o : Nat} {e : List UInt8} (hl : offLim o 64 lim = true) (h : DgAt d (SP m + BitVec.ofNat 64 o) e) :
    DgAt d' (SP m + BitVec.ofNat 64 o) e := fun j hj => (hf _ (off_walk hpre hl j hj)).trans (h j hj)

variable [XHost]

theorem pk_walk (hpre : Pre m) {l : Nat} {d d' : MachineData} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (WY m lim)) (hl : pkLim lim = true) (h : PK m i l d)
    (rbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (r12 : d'.regs.get64 .r12 = d.regs.get64 .r12) : PK m i l d' := by
  simp only [pkLim, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨hw, h16⟩, h72⟩, h88⟩, h144⟩, h784⟩, h1216⟩ := hl
  have hw' := fun o (ho : o ∈ [56, 64, 80, 128, 248, 424, 440, 448, 456]) => List.all_eq_true.mp hw o ho
  exact ⟨⟨h.lf.lt, h.lf.ok, ws_walk' hpre hf h.lf.ws (by simp [hw']),
      by rw [bytes_walk hpre hf h784]; exact h.lf.sg⟩,
    ⟨by rw [bytes_walk hpre hf h16]; exact h.kf.tr, by rw [bytes_walk hpre hf h72]; exact h.kf.ly,
      by rw [bytes_walk hpre hf h88]; exact h.kf.lf, ws_walk' hpre hf h.kf.ws (by simp [hw'])⟩,
    h.cw, ws_walk' hpre hf h.ws (by simp [hw']), by rw [bytes_walk hpre hf h144]; exact h.leaf,
    dg_walk hpre hf h1216 h.dg, rbp.trans h.rbp, r12.trans h.r12⟩

omit [XHost] in
/-- A byte fresh since the head through a frame walk. -/
theorem fresh_walk (hpre : Pre m) {st : MachineState} (hB : SB m i d0 st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (WY m lim)) (hl : inF lim = true)
    {q : BitVec 64} (hq : d0.get? q = none) : d'.get? q = st.data.dmem.get? q :=
  hf q fun ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    have h0 := STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre (q := q) (by omega) (by omega))
    rw [hq] at h0
    exact absurd h0 (by decide)

omit [XHost] in
/-- **A block fresh since the head through a frame walk**. -/
theorem fb_walk (hpre : Pre m) {st : MachineState} {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (WY m lim)) (hl : inF lim = true)
    (hk : Kept st.data.dmem d') {p : BitVec 64} {n : Nat} (h : FB d0 st.data.dmem p n) : FB d0 d' p n :=
  ⟨h.pos, h.nw, h.map.of_kept hk, h.rg, h.fresh, by rw [live_walk hpre hf hl]; exact h.lv⟩

omit [XHost] in
/-- **Words in a fresh block through a frame walk**. -/
theorem elV_walk (hpre : Pre m) {st : MachineState} (hB : SB m i d0 st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (WY m lim)) (hl : inF lim = true)
    {p : BitVec 64} {n k : Nat} (h : FB d0 st.data.dmem p n) (hk : 16 * k ≤ n) :
    elV d' p k = elV st.data.dmem p k :=
  List.map_congr_left fun t ht => by
    have ht' := List.mem_range.mp ht
    refine word128_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fresh_walk hpre hB hf hl (h.fresh _ (by omega))

end

end X86.Pilot.NewCall0SKit5
