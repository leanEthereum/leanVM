module

public import X86.Pilot.LayoutOfFinScan
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: the scan's push

At 392 with room: column `j`'s kappa stored at the vector's slot `len`, the length and `placed` updated
(`stepP392`, to the scan's head at `j + 1`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **The push.** -/
theorem stepP392 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q : BitVec 64}
    {j : Nat} {kk : BitVec 64} (st : MachineState) (h : P392 k m d0 q j kk st) :
    Eventually (stepX) (SC k m d0 q (j + 1)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hsf := h.sf
  have hk := hsf.fx.cf.kept
  have hk0 := hsf.fx.k0
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hroom := h.room
  have hcv := hsf.cv
  have hrax : st.data.regs.get64 .rax = PushKit.ptrAt st.data.dmem (F m + 144#64) := h.rax
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cmt (ksOf m) j).length := h.r13
  generalize hn : (cmt (ksOf m) j).length = n at hroom hr13
  generalize hc : capAt st.data.dmem (F m + 144#64) = c at hroom hcv
  generalize hpd : PushKit.ptrAt st.data.dmem (F m + 144#64) = p at hrax hcv
  have hc0 : c ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc0
  have hc63 := hcv.c63
  unfold NoWrap at o4 hFn
  have hsl : (p + BitVec.ofNat 64 (8 * n)).toNat = p.toNat + 8 * n := toNat_add_ofNat _ _ (by omega)
  have hms : Mapped st.data.dmem (p + BitVec.ofNat 64 (8 * n)) 8 := o3.shift (by omega)
  have hns : NoWrap (p + BitVec.ofNat 64 (8 * n)) 8 := by unfold NoWrap; omega
  have a2 := fresh_ap o6 (by unfold NoWrap; omega) (by omega) (frameM hpre hk0).1 (by decide)
  unfold Apart at a2
  let E := Env.ofMachine st.data [(Fb m, 960), (p + BitVec.ofNat 64 (8 * n), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hms, hns⟩] [hsl, a2, hroom, hc63, o4, hFn]
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hsf.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E S392 st.data := by match_with using [S392] [hrsp, hrax, hr13] [hal]
  walk_open hp f392 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split f392_ok with a1kp a1cx a1dx a1r13 a1r14 a1sp a1w176 a1w0 a1ww a1rg
  have hbw := AllocModel.base_nw
  have hwG := hpre.wG
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG o5
  unfold NoWrap at hbw hwn
  have hF160 : (F m + 160#64).toNat = (F m).toNat + 160 := toNat_add_ofNat _ _ (by omega)
  let X : BitVec 64 → Prop := fun a => InRange (F m + 160#64) 8 a ∨ InRange (p + BitVec.ofNat 64 (8 * n)) 8 a
  have hf : SameOutside st.data.dmem st1.data.dmem X := (hm1.sameOutside_within hwf a1ww).mono
    fun a ⟨x, hx, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl (by rw [inRange_iff (by omega), hF160]; dsimp only at h1 h2; omega)
      · simp only at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (by rw [inRange_iff (by omega)]; dsimp only at h1 h2; omega)
  -- What the writes miss.
  have fr160 : ∀ a, InRange (F m + 160#64) 8 a → (d0.get? a).isSome ∧ Xk m d0 a ∧ ¬InRange base size a := by
    intro a ha
    rw [inRange_iff (by omega), hF160] at ha
    have he : a = F m + BitVec.ofNat 64 (a.toNat - (F m).toNat) + BitVec.ofNat 64 0 := by
      rw [BitVec.add_zero]; exact BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    refine ⟨by rw [he]; exact frame_some hpre hk0 (by omega), .inl (by rw [inRange_iff (by omega)]; omega),
      fun hg => by rw [inRange_iff hbw] at hg; omega⟩
  have slotF : ∀ a, InRange (p + BitVec.ofNat 64 (8 * n)) 8 a → d0.get? a = none ∧ ¬InRange base size a ∧
      ¬InRange q (16 * nCols) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := in_off' ha
    rw [off2]
    have hqn := hsf.kb.nw
    unfold NoWrap at hqn
    unfold Apart at o7
    refine ⟨o6 _ (by omega), fun hg => ?_, fun hq => ?_⟩
    · rw [inRange_iff hbw, toNat_add_ofNat _ _ (by omega)] at hg; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq; omega
  have hXd : ∀ a, X a → (d0.get? a).isSome → InRange (F m + 160#64) 8 a := fun a ha hs =>
    ha.elim id fun hs' => by rw [(slotF a hs').1] at hs; exact absurd hs (by decide)
  have hXw : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 160 ∨ 168 ≤ o) → ∀ i < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho hoo i hi hx => by
      have hr := hXd _ hx (frame_some hpre hk0 (by omega))
      rw [inRange_iff (by omega), hF160, off2, toNat_add_ofNat _ _ (by omega)] at hr
      omega
  have hXq : ∀ i < 16 * nCols, ¬X (q + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hx with hx | hx
    · have := (fr160 _ hx).1; rw [hsf.q0 i hi] at this; exact absurd this (by decide)
    · exact (slotF _ hx).2.2 (inRange_add hsf.kb.nw hi)
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq hf fun i hi hx => by
    rcases hx with hx | hx
    · exact (fr160 _ hx).2.2 (inRange_add (by unfold NoWrap; omega) hi)
    · exact (slotF _ hx).2.1 (inRange_add (by unfold NoWrap; omega) hi)
  have hkp := a1kp
  have hcf : CallFrame m (F m) (ws m) st1.data :=
    hsf.fx.cf.keep hf (fun x hx => hXw x.1 (ws_off m x hx).2 (.inr (by have := ws_off m x hx; omega))) hm1.df
      (hm1.kept hwf)
  have hfw : WordsAt st1.data.dmem (F m) (fws m) := hsf.fx.fw.keep hf fun x hx =>
    hXw x.1 (by have := fws_off m x hx; omega) (by have := fws_off m x hx; omega)
  have hfx : KFix m d0 st1 := KFix.step hpre hsf.fx hcf hfw hf
    (fun a ha => ha.elim (fun h => .inl (fr160 a h).2.1) fun h => .inl (.inr (.inr (.inr (slotF a h).1))))
    (fun x _ => hlv x) (hsf.fx.kd.trans (hm1.kept hwf))
  have w144 := hf.word (hXw 144 (by omega) (.inl (by omega)))
  have w152 := hf.word (hXw 152 (by omega) (.inl (by omega)))
  have w64 := hf.word (hXw 64 (by omega) (.inl (by omega)))
  have hcap1 : capAt st1.data.dmem (F m + 144#64) = c := by rw [← hc]; unfold capAt; rw [← w144]
  have hptr1 : PushKit.ptrAt st1.data.dmem (F m + 144#64) = p := by
    rw [← hpd]; unfold PushKit.ptrAt; rw [off2]; exact w152
  have hjl : j < (ksOf m).length := by rw [ks_len]; exact h.jlt
  have hcm := cmt_some h.ent hjl
  have hn1 : (cmt (ksOf m) (j + 1)).length = n + 1 := by rw [hcm, List.length_append, hn]; rfl
  have hn64 : n + 1 < 2 ^ 64 := by omega
  have hwE : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 0) rfl hFm (by omega), Fb_add]
  have hlen1 : word st1.data.dmem (F m + 160#64) = BitVec.ofNat 64 (n + 1) := by
    rw [show F m + 160#64 = F m + BitVec.ofNat 64 160 from rfl, ← Fb_add,
      hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega), a1w176]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hr13, addN]
  have hslot : word st1.data.dmem (p + BitVec.ofNat 64 (8 * n)) = kk := by
    have := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [a1rg]; rfl) rfl (by omega)
    rw [BitVec.add_zero, a1w0] at this
    exact this.trans h.r14
  refine .done _ ⟨hpc1, by have := h.jlt; omega, ⟨((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m), hfx,
    hsf.q0, w64.trans hsf.w64, hsf.kb.keep hf hXq (hlv _), hsf.ks.keep hf (by rw [ks_len]; exact hXq), ?_, ?_,
    (reg_all hm1 hkp (by simp)).trans hsf.r12, (reg_all hm1 hkp (by simp)).trans hsf.rbp,
    (reg_all hm1 hkp (by simp)).trans hsf.r15⟩, (reg_of hm1 a1cx).trans h.rbx,
    (reg_all hm1 hkp (by simp)).trans h.rbx, ?_, (reg_all hm1 hkp (by simp)).trans h.rsi, ?_, ?_, ?_⟩
  · rw [hcap1, hptr1, hcm]
    refine ⟨by rw [List.length_append, hn]; simp; omega, hc63, hcv.dang, fun _ => ?_, fun i hi => ?_⟩
    · exact ⟨o1, (hlv p).trans o2, o3.of_kept (hm1.kept hwf), by unfold NoWrap; omega, by unfold Apart; omega,
        o6, o7⟩
    · rw [List.length_append, hn] at hi
      simp only [List.length_singleton] at hi
      rcases Nat.lt_or_ge i n with hin | hin
      · rw [List.getElem_append_left (by rw [hn]; exact hin)]
        rw [hf.word fun x hx hX => by
          rcases hX with hX | hX
          · have := (fr160 _ hX).1
            rw [off2, o6 _ (by omega)] at this; exact absurd this (by decide)
          · rw [inRange_iff (by omega), hsl, off2, toNat_add_ofNat _ _ (by omega)] at hX; omega]
        exact hcv.val i (by rw [hn]; exact hin)
      · obtain rfl : i = n := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [hn, Nat.sub_self, List.getElem_cons_zero]
        exact hslot
  · unfold lenAt; rw [off2, show F m + BitVec.ofNat 64 (144 + 16) = F m + 160#64 from rfl, hlen1, hcm,
      List.length_append, hn, lt64 hn64]; rfl
  · refine (reg_of hm1 a1r14).trans ?_
    exact (hwE 24 (by omega)).trans h.w24
  · refine (reg_of hm1 a1dx).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .r14))
      (st.data.regs.get64 .rdx) = _
    rw [show st.data.regs.get64 .rsi = 1#64 from h.rsi, show st.data.regs.get64 .r14 = kk from h.r14,
      show st.data.regs.get64 .rdx = _ from h.rdx, Mso.shl_one, hcm, placed_append]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · refine (reg_of hm1 a1r13).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hr13, addN, hn1]
  · exact ((reg_all hm1 hkp (q := .rax) (by simp)).trans hrax).trans hptr1.symm

end

end X86.Pilot.LayoutOf
