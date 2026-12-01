module

public import X86.Pilot.GrpOrdRuns7

/-!
# `child::group_order`: the return

`MemE`: what the return needs (`runs`' block and words, the registry kept or gone, the frame). `exitE`: a return
leaf moves `runs` to `out`, pops the saves and returns with `Post`.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- What the return needs. -/
structure MemE (m : MachineData) (rb : BitVec 64) (d : MachineData) : Prop where
  rz : gN m = 0 → rb = 8#64
  rnz : gN m ≠ 0 → rb ≠ 0 ∧ Fresh m.dmem d.dmem rb (16 * gN m) ∧ live d.dmem rb = some (16 * gN m)
  lv : ∀ q, (gN m = 0 ∨ q ≠ rb) → live d.dmem q = live m.dmem q ∨ live d.dmem q = none
  f : SameOutside m.dmem d.dmem (Fr m)
  cf : CallFrame m (B m) (ws m) d
  vec : WordsAt d.dmem (B m) [(16, BitVec.ofNat 64 (gN m)), (32, BitVec.ofNat 64 (gN m)), (40, rb),
    (48, BitVec.ofNat 64 (gN m))]
  done : RunsAt m d.dmem rb (gN m)

/-- The return's environment: the frame, `out`. -/
abbrev E180 (k : Nat) (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 185)).toBitVec

theorem wf180 {k : Nat} {m d : MachineData} (h : Pre m) (hk : Kept m.dmem d.dmem) : (E180 k m d).WF := by
  have fo := h.frame.2.2.2.2
  have on := h.oNw
  have fn := h.frame.2.1
  unfold Apart at fo
  unfold NoWrap at on fn
  env_with [⟨h.frame.1.of_kept hk, h.frame.2.1⟩, ⟨h.oMap.of_kept hk, h.oNw⟩] [fo, on, fn]

theorem match180 {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 16) (hcf : CallFrame m (B m) (ws m) st.data) :
    Match (E180 k m st.data) S180 st.data := by
  have h0 : Match (E180 k m st.data) (init [160, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)).withAlias ?_
  have hb : (E180 k m st.data).base 1 = outOf m := Env.base_eq (n := 24) rfl
  have hw : word st.data.dmem (B m + BitVec.ofNat 64 80) = reg m .rdi := hcf.word_at (by simp [ws])
  show (E180 k m st.data).load 0 80 8 = _
  rw [load_eq (r := 0) rfl ((wf180 (k := k) h hk).mapped 0 _ _ rfl) (by decide), hw, hb, show BitVec.ofInt 64 0 = 0
      from rfl]
  exact (BitVec.add_zero _).symm

omit [AllocModel] [XHostV] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hM : Mapped d a n) (hN : NoWrap a n)
    (hx : InRange a n q) : (d.get? q).isSome := by
  have hn := hN
  unfold NoWrap at hn
  rw [inRange_iff hN] at hx
  have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact hM _ (by omega)

/-- **A return leaf**: `Post`. -/
theorem exitE {k : Nat} {m : MachineData} (h : Pre m) {rb : BitVec 64} {d : MachineData} (hE : MemE m rb d)
    {S : SState} (hS : retOk S = true) {st : MachineState} (hm : Match (E180 k m d) S st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 152 8).eval (E180 k m d))) : Ret m st := by
  have hwf := wf180 (k := k) h hE.cf.kept
  unfold retOk at hS
  ok_split hS with hsp hpops s0 s8 s16 hww hr
  have hf : SameOutside d.dmem st.data.dmem (InRange (outOf m) (24 - 0)) := by
    have := hm.sameOutside_range hwf hww (r := 1) (b := outOf m) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw
      (by decide)
    simpa using this
  have hk := hm.kept hwf
  have bnw := base_nw (self := ‹AllocModel›)
  have hlv : ∀ q, live st.data.dmem q = live d.dmem q := live_eq hf fun i hi hx =>
    not_inRange_of_apart h.oG.symm bnw h.oNw hi hx
  have hl0 : ∀ o, o + 8 ≤ 160 → (E180 k m d).load 0 o 8 = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have hw1 : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval (E180 k m
      d) :=
    fun o ho => hm.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl ho
  have o0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (gN m) := by
    have := hw1 0 (by decide)
    rw [BitVec.add_zero, s0] at this
    exact this.trans ((hl0 32 (by decide)).trans (hE.vec (32, BitVec.ofNat 64 (gN m)) (by simp)))
  have o8 : rbOf m st.data = rb := by
    unfold rbOf
    rw [hw1 8 (by decide), s8]
    exact (hl0 40 (by decide)).trans (hE.vec (40, rb) (by simp))
  have rbk : gN m ≠ 0 → ∀ j < 16 * gN m, st.data.dmem.get? (rb + BitVec.ofNat 64 j) =
      d.dmem.get? (rb + BitVec.ofNat 64 j) := fun hg j hj => hf _ fun hx => by
    obtain ⟨-, hF, -⟩ := hE.rnz hg
    have := mapped_in h.oMap h.oNw hx
    rw [hF.2.1 j hj] at this
    exact absurd this (by decide)
  have hmap : Mapped d.dmem (B m) 160 := h.frame.1.of_kept hE.cf.kept
  refine ⟨exit_ret (r := 0) (o := 152) rfl hmap (by decide) (hE.cf.word_at (by simp [ws])) hpc,
    exit_rsp hm (r := 0) (k := 160) rfl hsp ?_, o0, ?_, fun hg => by rw [o8]; exact hE.rz hg, fun hg => ?_,
    fun q hq => ?_, (hE.f.trans hf).mono fun q hq => hq.elim .inr fun hx => .inl hx, ?_, hE.cf.kept.trans hk,
    hm.df.trans hE.cf.df⟩
  · rw [show (160 : Nat) = 152 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, B_add]
  · rw [hw1 16 (by decide), s16]
    exact (hl0 48 (by decide)).trans (hE.vec (48, BitVec.ofNat 64 (gN m)) (by simp))
  · rw [o8]
    obtain ⟨r0, hF, hlvr⟩ := hE.rnz hg
    refine ⟨r0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, by rw [hlv]; exact hlvr, fun r hr => ?_⟩
    have kw : ∀ o, o + 8 ≤ 16 → word st.data.dmem (rb + BitVec.ofNat 64 (16 * r + o)) =
        word d.dmem (rb + BitVec.ofNat 64 (16 * r + o)) := fun o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rbk hg _ (by omega)
    exact ⟨(kw 0 (by decide)).trans (hE.done r hr).1, (kw 8 (by decide)).trans (hE.done r hr).2⟩
  · rw [o8] at hq
    rw [hlv]
    exact hE.lv q hq
  · refine exit_saved hm rfl hmap hpops (fun p hp => ?_) (fun q hq hq' => ?_)
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hE.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hq'

end

end

end X86.Pilot.GrpOrd
