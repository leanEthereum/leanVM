module

public import X86.Pilot.LayoutOfTurnKit6

/-!
# `cpu::layout::layout_of`: the swap, the walk

From after the last flush (185) to the count columns' `__rust_alloc(24 n, 8)` (`walk185`): the push side's header
copied to frame 32, the pulled side's to 80 (through the scratch at 368), the count `n` from the switch tables.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (T185 ok185 t185_ok kE kS kE_ok kS_ok famW nCc ccE ccS ralL tc3)
open X86.Code.F.Layout_layout_of (code jumps)

@[expose] public section

variable [XHost] [AllocModel]

/-- What the swap's walk writes: below the frame, 32 to 56, 80 to 104, 368 to 416. -/
def X185 (m : MachineData) (a : BitVec 64) : Prop :=
  ((F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat) ∨
    ((F m).toNat + 32 ≤ a.toNat ∧ a.toNat < (F m).toNat + 56) ∨
    ((F m).toNat + 80 ≤ a.toNat ∧ a.toNat < (F m).toNat + 104) ∨
    ((F m).toNat + 368 ≤ a.toNat ∧ a.toNat < (F m).toNat + 416)

/-- **The swap, the walk** to `__rust_alloc`. -/
theorem walk185 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    (st : MachineState) (h : B185 k m t d0 st) {Q : MachineState → Prop}
    (cont : ∀ st1 (env : Env), Stop.Ok env k st1 (.call ralL 227) →
      TFix m t d0 st1 → rspOf st1.data = F m - 8#64 → reg st1.data .rdi = BitVec.ofNat 64 (24 * nCc t) →
      reg st1.data .rsi = BitVec.ofNat 64 8 → reg st1.data .rbx = BitVec.ofNat 64 (nCc t) →
      reg st1.data .rbp = BitVec.ofNat 64 (nCc t) → reg st1.data .r12 = BitVec.ofNat 64 (ccE t) →
      reg st1.data .r15 = BitVec.ofNat 64 (ccS t) → reg st1.data .r13 = F m + 160#64 →
      (∀ o, o = 0 ∨ o = 8 ∨ o = 16 →
        word st1.data.dmem (F m + BitVec.ofNat 64 (32 + o)) = word st.data.dmem (F m + BitVec.ofNat 64 (104 + o)) ∧
        word st1.data.dmem (F m + BitVec.ofNat 64 (80 + o)) = word st.data.dmem (F m + BitVec.ofNat 64 (32 + o))) →
      SameOutside st.data.dmem st1.data.dmem (X185 m) → Kept st.data.dmem st1.data.dmem →
      (∀ q, live st1.data.dmem q = live st.data.dmem q) → Eventually stepX Q st1) : Eventually stepX Q st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hk := h.fs.fx.cf.kept
  obtain ⟨⟨c, S, s⟩, hw, hok⟩ := famW (n := 6) (f := fun t => run code jumps tc3 185 (T185 t)) (P := ok185) t185_ok ht6
  ok_split (show _ from by unfold ok185 at hok; exact hok) with a0c a0s a1bx a1bp a1di a1si a1sp a1r12 a1r13
    a1r15 a1ra a1m48 a1m56 a1m64 a1m96 a1m104 a1m112 a1ww a1rg
  change c = [] at a0c
  change s = _ at a0s
  subst a0c a0s
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fs.fx.bd.fr.trans h.fs.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fs.fx.bd h.fs.fx.k0 a hx).2.2.2
  have hem : Mapped st.data.dmem (lab swEndL) 6 := (hpre.obMap .swEnd trivial).of_kept hk
  have hen : NoWrap (lab swEndL) 6 := hpre.obNw .swEnd trivial
  have hsm : Mapped st.data.dmem (lab swStartL) 6 := (hpre.obMap .swStart trivial).of_kept hk
  have hsn : NoWrap (lab swStartL) 6 := hpre.obNw .swStart trivial
  have a1 : Apart (lab swEndL) 6 (W m) (wN + 8) := hpre.obW .swEnd trivial
  have a2 : Apart (lab swStartL) 6 (W m) (wN + 8) := hpre.obW .swStart trivial
  have a3 : Apart (lab swEndL) 6 (lab swStartL) 6 := hpre.obAp .swEnd .swStart trivial trivial (by decide)
  have hFn' := hFn
  have hen' := hen
  have hsn' := hsn
  unfold Apart at a1 a2 a3
  unfold NoWrap at hFn' hen' hsn'
  let E := Env.ofMachine st.data [(Fb m, 960), (lab swEndL, 6), (lab swStartL, 6)] (fun _ => 0)
    (Host.addrOf (k + 227)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hem, hen⟩, ⟨hsm, hsn⟩] [a1, a2, a3, g0, g2, g3, g5, hFn', hen', hsn']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hal := fb_al hpre
  have h24 : word st.data.dmem (F m + BitVec.ofNat 64 24) = BitVec.ofNat 64 t :=
    h.fs.tw (24, BitVec.ofNat 64 t) (by simp [twS])
  have hbE : BytesAt E.mem0 (E.base 1) swEndBytes := by
    rw [Env.base_eq (b := lab swEndL) (n := 6) rfl]
    exact ob_bytes hpre hfr (o := .swEnd) trivial rfl hpre.swEndAt
  have hbS : BytesAt E.mem0 (E.base 2) swStartBytes := by
    rw [Env.base_eq (b := lab swStartL) (n := 6) rfl]
    exact ob_bytes hpre hfr (o := .swStart) trivial rfl hpre.swStartAt
  have hm : Match E (T185 t) st.data := by
    refine ((Match.withKnownBytes ?_ fun b hb => ?_).withKnownTable hbE kE_ok).withKnownTable hbS kS_ok
    · match_with using [] [hrsp, hr13] [hal]
      · exact (Env.base_eq rfl).trans rfl
      · exact (Env.base_eq rfl).trans rfl
    · show st.data.dmem.get? (Fb m + BitVec.ofNat 64 (40 + b)) = _
      have hm24 : Mapped st.data.dmem (F m + BitVec.ofNat 64 24) 8 := by
        rw [← Fb_add]; exact hFm.shift (by omega)
      rw [show 40 + b = (24 + b) + 16 by omega, Fb_add, ← off2, get?_of_word hm24 hb, h24]
      rfl
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hL : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq rfl hFm (by omega), Fb_add]
  refine cont st1 E hpc1 hfx1 (((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre))
    (reg_of hm1 a1di) (reg_of hm1 a1si) (reg_of hm1 a1bx) (reg_of hm1 a1bp) (reg_of hm1 a1r12) (reg_of hm1 a1r15)
    (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)) ?_ ?_ (hm1.kept hwf) ?_
  · intro o ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨(hW 32 (by omega)).trans (by rw [a1m48]; exact hL 104 (by omega)),
        (hW 80 (by omega)).trans (by rw [a1m96]; exact hL 32 (by omega))⟩
    · exact ⟨(hW 40 (by omega)).trans (by rw [a1m56]; exact hL 112 (by omega)),
        (hW 88 (by omega)).trans (by rw [a1m104]; exact hL 40 (by omega))⟩
    · exact ⟨(hW 48 (by omega)).trans (by rw [a1m64]; exact hL 120 (by omega)),
        (hW 96 (by omega)).trans (by rw [a1m112]; exact hL 48 (by omega))⟩
  · refine f1.mono fun a ⟨p, hp', h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp only at h1 h2
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (by omega)))
  · refine MallocKit.live_eq f1 fun i hi hx => ?_
    obtain ⟨p, hp', h1, h2⟩ := hx
    have := hpre.wG
    unfold Apart at this
    have hbw := AllocModel.base_nw
    unfold NoWrap at hbw
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega

end

end X86.Pilot.LayoutOf
