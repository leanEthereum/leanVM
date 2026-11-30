module

public import X86.Pilot.NewCall0CSteps31
public import X86.Pilot.NewCall0CTqK
import all X86.Pilot.NewCall0CW1788
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the tables' sumcheck's return (1788)

`s1788`: on `Ok` the tables' widths (`twL`) copied to frame 608 and R15 two, to the columns' loop (1820, `TQ` with
the tables' sumcheck's state); else to 1790 (`nr_tq`).
-/

namespace X86.Pilot.NewCall0CSteps32

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1788 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

variable [AllocModel] [XHost]

/-- **Back from the tables' sumcheck** (1788 to 1820 or 1790). -/
theorem s1788 {k : Nat} (hp : Placed code k) : S1788 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨r, w, hq, hns, hV, h14, hbp, h56, hok, her⟩ := hX.ly
  have hTQ : TQ m i d0 r w st := ⟨hq, hns, hV, h14, hbp, h56, hX.y4, hX.dp, hX.hs.toQ⟩
  have hkm : Kept m.dmem st.data.dmem := hX.cb.cf.kept
  have hfK := hc.tw.K (by decide)
  unfold Apart at hfK
  let E := Env.ofMachine st.data [(R m, 3392), (KeccakF.tbl twL, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hc.tw.M.of_kept hkm, hc.tw.N⟩] [hfK, g0, g2, g3, g4, hK]
  have hm : Match E S1788c st.data := by
    have h0' : Match E (init [3392, 48] [(.rsp, .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.9", 1)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1788c_ok with kp0 ax0 r150 sp0 f0 f1 f2 f3 f4 f5 rg0 ww0 kp1 sp1 mem1 rg1
  walk_open hp w1788c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `Ok`: the widths, R15 two
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = true at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, tq0 m i w = some y := by
      cases e : tq0 m i w with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hT := (hok y hy).2
    have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 608, 656)]) (by decide) hf1
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hr0 : w1788c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
    have hl : ∀ t, t + 8 ≤ 48 → (Sym.load 1 t 8).eval E = word m.dmem (KeccakF.tbl twL + BitVec.ofNat 64 t) :=
      fun t ht => (load_eq (r := 1) rfl (hc.tw.M.of_kept hkm) ht).trans (rc_word hpre hX.cb.fr h0.2 h0.1 hc.tw ht)
    have htw := tw_word hc.img
    refine .done _ (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww0 rfl (by decide) hsp, by decide,
      (reg_all hm1 kp0 (q := .r13) (by simp)).trans hX.r13, by decide, (reg_of hm1 r150).trans rfl,
      ⟨r, w, y, hTQ.keep hpre hX.cb hf1 (fun q hq => .inl (tqok_lim hpre (lim := [(0, 608, 656)]) (by decide) hq))
        hk1 hlv1 (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r14) (by simp))
        (reg_all hm1 kp0 (q := .rbp) (by simp)), by rw [show 2 - 2 = 0 from rfl, tqW_zero]; exact hy,
        hT.keep hpre hf1 fun q hq => .inl (by have := limL_in (lim := [(0, 608, 656)]) (by decide) hq; omega)⟩,
      fun j hj => ?_⟩)
    rw [Sym.Match.word hm1 hwf hr0 rfl (by omega)]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0]; exact (hl 0 (by decide)).trans (htw 0 (by decide))
    · rw [f1]; exact (hl 8 (by decide)).trans (htw 1 (by decide))
    · rw [f2]; exact (hl 16 (by decide)).trans (htw 2 (by decide))
    · rw [f3]; exact (hl 24 (by decide)).trans (htw 3 (by decide))
    · rw [f4]; exact (hl 32 (by decide)).trans (htw 4 (by decide))
    · rw [f5]; exact (hl 40 (by decide)).trans (htw 5 (by decide))
  · -- an error
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = false at h
    have hax := neM h
    have hn : tq0 m i w = none := by
      cases e : tq0 m i w with
      | none => rfl
      | some y => exact absurd (hok y e).1 hax
    have he := hm1.dmem_eq hwf mem1
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    exact .done _ (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16)),
      nr_tq hTQ (tqW_none (n := 0) (by rw [tqW_zero]; exact hn) (by decide)),
      by rw [he, hbx]; exact hX.hs.blk, by rw [he]; exact hX.hs.hb, by rw [he, hbx]; exact hX.hs.ap,
      ⟨r.1.length, hV.toVH.same he hbx⟩,
      by rw [he, (reg_all hm1 kp1 (q := .r14) (by simp))]; exact h14, by rw [he]; exact h56⟩)

end

end X86.Pilot.NewCall0CSteps32
