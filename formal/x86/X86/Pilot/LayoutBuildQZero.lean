module

public import X86.Pilot.LayoutBuildQAlloc

/-!
# `cpu::layout::build`: `QAllocOk`, the memory and the zero length

What a step that writes only the frame keeps (`memStep`: `g_powers`' words, `Keep`, the registry); `committed_len` in
block 7's environment (`q_eval`); the walk's start (`hm7`); a frame word's bytes against `__rust_alloc`'s window
(`frameByteR`); a zero length: `wQ` straight to block 13 with the dangling 8 (`zeroPath`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildQWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem mapAt {d : DataMem} {p a : BitVec 64} {n : Nat} (hm : Mapped d p n) (h : InRange p n a) :
    (d.get? a).isSome := by
  have := hm _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem inR_eq {p a : BitVec 64} : a = p + BitVec.ofNat 64 (a - p).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [AllocModel]

/-- A temporary buffer through a step that keeps its registry entry and its bytes mapped. -/
theorem Own.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Own m d p n)
    (hl : n ≠ 0 → live d' p = live d p) (hk : Kept d d') : Own m d' p n :=
  ⟨h.1, fun hn => by
    obtain ⟨a, b, c, e, f, g⟩ := h.2 hn
    exact ⟨a, (hl hn).trans b, c.of_kept hk, e, f, g⟩⟩

/-- **A step writing only bytes of data memory at the entry inside the window**: `g_powers`' words, `Keep`, the
registry. -/
theorem memStep [XHost] {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G : BitVec 64}
    {d d' : DataMem} {X : BitVec 64 → Prop} (gB : Own m d G (8 * gpn m)) (gV : GpAt m d G) (kp : Keep D m d)
    (hf : SameOutside d d' X) (hX : ∀ a, X a → (m.dmem.get? a).isSome ∧ InRange (W D m) (wN D) a) :
    GpAt m d' G ∧ Keep D m d' ∧ ∀ q, live d' q = live d q := by
  have hN := nums h
  have wnw : NoWrap (W D m) (wN D) := h.wNw.mono (by omega)
  have gw : Apart base size (W D m) (wN D) := (h.wG.mono (by omega) (Nat.le_refl _)).symm
  have hl : ∀ q, live d' q = live d q :=
    live_eq hf fun i hi hx => not_inRange_of_apart gw base_nw wnw hi (hX _ hx).2
  refine ⟨fun i hi => ?_, ⟨(kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => .inl (hX a hx).2,
    fun q hq => (hl q).trans (kp.lv q hq)⟩, hl⟩
  rw [hf.word fun j hj hx => ?_]
  · exact gV i hi
  · have := (hX _ hx).1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (gB.2 (by omega)).2.2.2.2.2 _ (by omega)] at this
    exact absurd this (by decide)

/-- Frame-only writes: data memory at the entry, inside the window. -/
theorem b0X {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {a : BitVec 64}
    (ha : InRange (B0 m) 752 a) : (m.dmem.get? a).isSome ∧ InRange (W D m) (wN D) a :=
  ⟨mapAt ((reg0 h).1.mono (by decide)) ha, b0W h ha⟩

/-- A frame word's byte: data memory at the entry, off the registry and `__rust_alloc`'s window. -/
theorem frameByteR {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {o i : Nat}
    (ho : 16 ≤ o ∧ o ≤ 744) (hi : i < 8) :
    (m.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (WR 752 m) (stack + 32) (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have e : F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = B0 m + BitVec.ofNat 64 (o + i + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, f_b0]
  have hj : o + i + 8 < 760 := by omega
  rw [e]
  refine ⟨b0m _ hj, not_inRange_of_apart b0g b0n base_nw hj, fun hx => ?_⟩
  have r0 := hN.r0
  have big : stack + 784 + 8 ≤ wN D := by unfold wN; omega
  have top := hN.top
  have hb := hN.b0
  have wt : (WR 752 m).toNat = (rspOf m).toNat - (stack + 32 + 752) := by
    unfold WR
    exact toNat_below (by omega_only [r0, big])
  have nw : (WR 752 m).toNat + (stack + 32) ≤ 2 ^ 64 := by rw [wt]; omega_only [r0, big, top]
  have hx' := (inRange_iff nw).mp hx
  rw [wt, toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top, hj]), hb] at hx'
  have h2 := hx'.2
  omega_only [h2, r0, big]

variable [XHost]

/-- **`committed_len`** in block 7's environment. -/
theorem q_eval {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hkp : Keep D m d.dmem)
    (ret : BitVec 64) : qS.eval (E7 m d ret) = BitVec.ofNat 64 (qn m) := by
  obtain ⟨hL, hM⟩ := e7_loads h hkp ret
  have qs := h.ck.qSz
  have hmu : (BitVec.ofNat 64 (mu m)).toNat = mu m :=
    Nat.mod_eq_of_lt (by unfold mu; exact BitVec.isLt _)
  have e : (lw m 104).toNat * 2 ^ (((BitVec.ofNat 64 (mu m)).toNat % 256 + 58) % 64) = qn m := by
    rw [hmu, show (mu m % 256 + 58) % 64 = (mu m + 58) % 64 by omega]
    rfl
  rw [qS_eval hL hM (by rw [e]; omega), e]

/-- Block 7's walk starts. -/
theorem hm7 {D k : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G : BitVec 64}
    {st : MachineState} (h7 : At7 D k m G st) (ret : BitVec 64) : Match (E7 m st.data ret) SQ st.data := by
  have hN := nums h
  exact match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨h7.rsp.trans ((fB hN).symm.trans (eval_ptr rfl 8).symm), h7.r13.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial

/-- The words block 7 keeps. -/
def L7 (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, progP m), (368, BitVec.ofNat 64 (gpn m)), (376, G), (592, BitVec.ofNat 64 (cells m))]

theorem cf7 {D k : Nat} {m : MachineData} {G : BitVec 64} {st : MachineState} (h7 : At7 D k m G st) :
    CallFrame m (F m) (ws m ++ L7 m G) st.data :=
  ⟨fun p hp => (List.mem_append.mp hp).elim (h7.cf.words p) (h7.fw p), h7.cf.df, h7.cf.kept⟩

omit [AllocModel] in
/-- A word of region 0 after a walk, at a frame offset. -/
theorem fword {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {d' : MachineData}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S d') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hr : R[0]? = some (B0 m, 760)) (hS : S.regions[0]? = some 760) {o : Nat} (ho : o + 16 ≤ 760) :
    word d'.dmem (F m + BitVec.ofNat 64 o) = (loadSym S.mem 0 (o + 8) 8).eval (Env.ofMachine d R (fun _ => 0) ret) := by
  rw [f_b0]
  exact hm.word hwf (r := 0) (sz := 760) hS hr (by omega)

/-- **A zero length**: `wQ` to block 13, `q` the dangling 8. -/
theorem zeroPath {D k : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G : BitVec 64}
    {st st1 : MachineState} (h7 : At7 D k m G st) {ret : BitVec 64}
    (hm1 : Match (E7 m st.data ret) wQ.S1 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 68)) (hz : qn m = 0) :
    At13 D k m G 8#64 st1 := by
  have hN := nums h
  have hwf := e7_wf h h7.cf.kept ret
  ok_split wQ_ok with e_bp e_12 e_sp e_13 e_k e240 e392 e440 e_ww e_rg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have hrg : wQ.S1.regions[0]? = some 760 := by rw [e_rg]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf e_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      ((reg0 h).2.1.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  obtain ⟨gV, kp, hl⟩ := memStep h h7.gB h7.gV h7.kp hf fun a ha => b0X h ha
  have cf := cfW (cf7 h7) hm1 hwf e_ww rfl (by simp [wordsAvoid, sh, ws, L7]) (by decide)
  have kk : ∀ q ∈ [Reg64.rbx, .r14, .r15], reg st1.data q = reg st.data q := fun q hq => keepR' hm1 e_k hq
  have w240 := fword hm1 hwf rfl hrg (o := 232) (by decide)
  have w392 := fword hm1 hwf rfl hrg (o := 384) (by decide)
  have w440 := fword hm1 hwf rfl hrg (o := 432) (by decide)
  rw [e240] at w240
  rw [e392] at w392
  rw [e440] at w440
  refine ⟨hpc1, (hm1.regs .rsp _ e_sp).trans ((eval_ptr rfl 8).trans (fB hN)), hm1.regs .rbp _ e_bp,
    (hm1.regs .r12 _ e_12).trans (q_eval h h7.kp ret), (hm1.regs .r13 _ e_13).trans (ptr0 rfl),
    (kk .r14 (by simp)).trans h7.r14, (kk .r15 (by simp)).trans h7.r15,
    ⟨fun p hp => cf.words p (List.mem_append_left _ hp), cf.df, cf.kept⟩, fun p hp => ?_,
    h7.gB.keep (fun _ => hl G) (hm1.kept hwf), gV, ⟨fun _ => rfl, fun h0 => absurd (by rw [hz]) h0⟩,
    List.pairwise_pair.mpr fun _ h2 => absurd (by rw [hz]) h2, kp, fun q hq => ?_⟩
  · have hw : ∀ p ∈ L7 m G, word st1.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 :=
      fun p hp => cf.words p (List.mem_append_right _ hp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw _ (by simp [L7])
    · rw [w240, hz]; rfl
    · exact hw _ (by simp [L7])
    · exact hw _ (by simp [L7])
    · rw [w392]; exact h7.rbx
    · rw [w440]; rfl
    · exact hw _ (by simp [L7])
  · have := h7.lv q (by rwa [← hl q])
    simp only [List.mem_singleton] at this
    simp [this]

end

end

end X86.Pilot.LayoutBuild
