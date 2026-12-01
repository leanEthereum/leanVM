module

public import X86.Pilot.NC39BE79

/-!
# `eq_sums`' fold block task: the store of `out[b]`

What every point keeps past the store (`bs_store`), then the next block's head or the return (`o254Ok`).
-/

namespace X86.Pilot.NC39BO254

open X86.Sym X86.Model X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel

@[expose] public section

/-- `out[b]`'s address, as the binary computes it. -/
theorem oA_val (x i : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 i (BinOp.apply .mul .W64 i
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (24 * i.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

variable [AllocModel] [XHostV]

/-- **What every point keeps, past the store of slot `b`**: the slot's words the block's vector. -/
theorem bs_store {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (hBk : Bk m b p d)
    (hv : ∀ t < nA m, word128 d.dmem (p + BitVec.ofNat 64 (16 * t)) = slotV m b t)
    (hf : SameOutside d.dmem d'.dmem (InRange (outE m b) 24))
    (h0 : word d'.dmem (outE m b) = nW m) (h8 : word d'.dmem (outE m b + BitVec.ofNat 64 8) = p)
    (h16 : word d'.dmem (outE m b + BitVec.ofNat 64 16) = nW m) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) :
    Bs m (b + 1) d' := by
  obtain ⟨_, g2, _, g4⟩ := gp hpre
  have hs := hBk.ge
  have hb := hBk.lt
  have oK := hpre.oK
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have kG := hpre.kG
  have oG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oK kG oG
  unfold NoWrap at o0 k0 b0
  have hO := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hX : ∀ q, InRange (outE m b) 24 q → WOk m b q := fun q h => .inr h
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hq => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hO] at hq
    omega
  have hD := done_keep hpre hs hb hBk.bs.done hf hX hk hlv
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d'.dmem b' = slotP m d.dmem b' := fun b' h1 h2 =>
    out_keep hpre h1 h2 hb hf hX (o := 8) (by decide)
  have hSP : slotP m d'.dmem b = p := h8
  have hS : Slot m d'.dmem b := by
    refine ⟨h0, h16, fun hw => hSP ▸ hBk.acc.z hw, fun hw => hSP ▸ Blk.keep (hBk.acc.blk hw) hk (hlv p),
      fun t ht => ?_⟩
    have hB := hBk.acc.blk (by omega)
    rw [hSP, blk_keep128 hpre hs hb hB hf hX (by omega)]
    exact hv t ht
  refine ⟨hBk.bs.cf.keep hf (fun q hq j hj hx => ?_) hdf hk, ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hw => ?_⟩,
    (hBk.bs.frame.trans hf).mono fun q hq => ?_⟩
  · have hq8 : q.1 + 8 ≤ 336 := by
      have : q.1 ∈ wsO := by rw [← ws_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
      simp only [wsO, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    rw [add_off, inRange_iff (by omega), hO, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rcases Nat.lt_or_ge b' b with h | h
    · exact hD.slot b' h1 h
    · obtain rfl : b' = b := by omega
      exact hS
  · rcases Nat.lt_or_ge b2 b with h | h
    · exact hD.ap b1 b2 h1 h2 h hw
    · obtain rfl : b2 = b := by omega
      rw [hP b1 h1 h2, hSP]
      exact hBk.acc.ap b1 h1 h2 hw
  · rcases hq with (hq | hq) | hq
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hq ⊢
      omega
    · exact .inr hq
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hq ⊢
      rw [hO] at hq
      omega

/-- The registry through the store of slot `b`. -/
theorem store_lv {m : MachineData} (hpre : Pre m) {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (outE m b) 24)) : ∀ q, live d' q = live d q := by
  have o0 := hpre.oNw
  have oG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oG
  unfold NoWrap at o0 b0
  have hO := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  exact MallocKit.live_eq hf fun i hi hq => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hO] at hq
    omega

/-- **The store of `out[b]`**: the next block's head, or the return. -/
theorem o254Ok {k : Nat} (hp : Placed code k) : NC39Iface.O254Ok k := by
  intro m hpre b p st hO
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hO.bk
  have hs := hBk.ge
  have hb := hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have o0 := hpre.oNw
  have oK := hpre.oK
  have k0 := hpre.kNw
  unfold NoWrap at o0 k0
  unfold Apart at oK
  have hO0 := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO0
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m b) 24 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m b) (n' := 24) (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m b) 24 := by unfold NoWrap; omega
  have aGO : Apart (G m) 336 (outE m b) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 336), (outE m b, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aGO)
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hb64 : b < 2 ^ 64 := by omega
  have hm : Match E S254 st.data := by
    have h0 : Match E (init [336, 24] ptrs) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ (ptrs_ok rfl hBk.rg)
      trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])).withAlias ?_
    rw [Env.base_eq (b := outE m b) (n := 24) rfl]
    show BinOp.apply .add .W64 (E.load 0 104 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 0 112 8)
      (BinOp.apply .mul .W64 (E.load 0 112 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hld 104 (by decide), hld 112 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 104) = _ from
      hBk.w104, show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from hO.w112, oA_val,
      ofNat_toNat_lt hb64]
    simp [outE]
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 112 8) (.lit 1)) (.load 0 120 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, hld 112 (by decide), hld 120 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from
      hO.w112, show word st.data.dmem (G m + BitVec.ofNat 64 120) = _ from hBk.w120, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega)] at this
  have after : ∀ (S : SState) (st1 : MachineState), Match E S st1.data →
      writesWithin S [(1, 0, 24)] = true → S.regions = [336, 24] → memIs S 1 outW = true →
      Bs m (b + 1) st1.data ∧ NC39Iface.Lv m st.data.dmem st1.data.dmem := by
    intro S st1 hm1 hww hrr hmi
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (outE m b) 24) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        subst hw'
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        rw [inRange_iff hnO]
        simp only at h1 h2
        omega
    have hw1 : ∀ o v, o + 8 ≤ 24 → (o, v) ∈ outW →
        word st1.data.dmem (outE m b + BitVec.ofNat 64 o) = v.eval E := fun o v ho hov => by
      rw [hm1.word hwf (r := 1) (o := o) (sz := 24) (by rw [hrr]; rfl) rfl ho, mem_of hmi hov]
    refine ⟨bs_store hpre hBk hO.vals hf ?_ ?_ ?_ hm1.df (hm1.kept hwf), NC39Iface.Lv.all (store_lv hpre hs hb hf)⟩
    · have := hw1 0 (.load 0 32 8) (by decide) (by simp [outW])
      rw [BitVec.add_zero] at this
      rw [this]
      exact (hld 32 (by decide)).trans hBk.acc.cap
    · rw [hw1 8 (.load 0 16 8) (by decide) (by simp [outW])]
      exact (hld 16 (by decide)).trans hBk.acc.ptr
    · rw [hw1 16 (.reg .rsi) (by decide) (by simp [outW])]
      exact hO.rsi
  refine walk_then hp w254 hwf (by walk_ret) hO.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_, trivial⟩
  · ok_split w254_0 with hpt hrg hmi hww hrr
    have hne := (hcond _ hc.1).mp rfl
    obtain ⟨hBs, hL⟩ := after _ st1 hm1 hww hrr hmi
    refine ⟨.inl ⟨hpc1, by omega, by omega, hBs, rg_of hm1 rfl hpt, ?_, ?_, ?_, ?_, ?_⟩, hL⟩
    · rw [hm1.regs .r14 _ (regs_of hrg (s := .bin .add .W64 (.load 0 112 8) (.lit 1)) (by simp))]
      show BinOp.apply .add .W64 (E.load 0 112 8) (BitVec.ofNat 64 1) = _
      rw [hld 112 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from hO.w112]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 128 8) (by simp))]
      exact (hld 128 (by decide)).trans hBk.w128
    · rw [hm1.regs .rdx _ (regs_of hrg (s := .load 0 120 8) (by simp))]
      exact (hld 120 (by decide)).trans hBk.w120
    · rw [hm1.regs .r15 _ (regs_of hrg (s := .load 0 104 8) (by simp))]
      exact (hld 104 (by decide)).trans hBk.w104
    · rw [hm1.regs .rcx _ (regs_of hrg (s := .lit 9223372036854775801) (by simp))]
      rfl
  · ok_split w254_1 with hsp1 hpop hmi1 hww1 hrr1
    have he : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hBs, hL⟩ := after _ st1 hm1 hww1 hrr1 hmi1
    refine ⟨.inr ?_, hL⟩
    rw [he] at hBs
    refine ⟨exit_ret (r := 0) rfl hmG (o := 328) (by decide)
      (hB.cf.word_at (o := 328) (v := word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 336) (by rw [← g_add m, BitVec.add_assoc]; rfl), hBs.done, hBs.frame,
      exit_saved hm1 rfl hmG hpop (fun q hq => ?_) (fun q hq hn => ?_), hBs.cf.kept, hBs.cf.df⟩
    · simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushL]) hn

end

end X86.Pilot.NC39BO254
