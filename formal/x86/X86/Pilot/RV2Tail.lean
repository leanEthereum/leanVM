module

public import X86.Pilot.RV2Pt
public import X86.Pilot.DropVec2
public import X86.Code.F.Ptr_drop_glue_93b5a979

/-!
# `whir::replay_whir`: the return and the configuration's drop

`exitRet`: a return through the pops is `Ret`. `DropIn m c st`: at the entry of `WhirConfig`'s drop glue from the
frame's base, `self` the configuration's copy at 160. `dropPre`: its precondition (each block owned, apart from the
stack since it was not data memory at the entry). `dropErr` and `dropOk`: the drop, then the walk to the return
(`w192`, the error word in RBP; `w150`, `Ok`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def dropL : Label := X86.Code.F.Ptr_drop_glue_93b5a979.sym

/-- No common byte gives `Apart` for nonempty ranges. -/
theorem apart_notIn {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    unfold InRange
    rw [show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega]
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    exact hk
  · refine h 0 hn ?_
    unfold InRange
    rw [BitVec.add_zero, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hab)]
    omega

/-- A range that was not data memory is apart from one that was. -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n N : Nat} (hn : 0 < n) (hN : 0 < N) (hpn : NoWrap p n)
    (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hm : Mapped d a N) : Apart p n a N :=
  apart_notIn hn hN hpn fun i hi h => by
    obtain ⟨j, hj, he⟩ := in_split h
    have h1 := hm j hj
    rw [← he, hf i hi] at h1
    exact absurd h1 (by decide)

variable [AllocModel] [XHostV]

/-- **The return** through the pops: `Ret`. -/
theorem exitRet {m : MachineData} (hpre : Pre m) {st st' : MachineState} {ret : BitVec 64} {S : SState}
    (hw : WordsAt st.data.dmem (B m) (ws0 m)) (hdf : st.data.df = m.df) (hfr : SameOutside m.dmem st.data.dmem (Fr m))
    (hko : Kept m.dmem st.data.dmem) (hlv : Lv m st.data.dmem) (hm' : Match (E1 m st.data ret) S st'.data)
    (hok : retOk S = true) (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 272 8).eval (E1 m st.data ret)))
    (hrax : reg st'.data .rax = resWord (runOf m))
    (hfin : ∀ x, runOf m = .ok x → spongeOf st.data.dmem (selfOf m) = x.1 ∧
      X86.word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2.1 ∧
      X86.word st.data.dmem (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 x.2.2 ∧
      X86.word st.data.dmem (selfOf m) = 0) : Ret m st' := by
  have hwf := E1_wf hpre hko ret
  obtain ⟨hBm, -⟩ := B_ok hpre hko
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpops, hsp⟩, hmem⟩ := hok
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret (R := [(B m, 280)]) rfl hBm (o := 272) (by decide) (hw (272,
      X86.word m.dmem (rspOf m)) (by simp [ws0])) hpc,
    exit_rsp hm' rfl hsp (k := 280) (B_ret8 m), hrax, fun x hx => by rw [hd]; exact hfin x hx, by rw [hd]; exact hfr,
    by rw [hd]; exact hlv, exit_saved hm' rfl hBm hpops (fun p hp => ?_) (fun q hq hn => ?_), by rw [hd]; exact hko,
    hm'.df.trans hdf⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (224, reg m .rbx) (by simp [ws0])⟩
    · exact ⟨by decide, hw (232, reg m .r12) (by simp [ws0])⟩
    · exact ⟨by decide, hw (240, reg m .r13) (by simp [ws0])⟩
    · exact ⟨by decide, hw (248, reg m .r14) (by simp [ws0])⟩
    · exact ⟨by decide, hw (256, reg m .r15) (by simp [ws0])⟩
    · exact ⟨by decide, hw (264, reg m .rbp) (by simp [ws0])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn

omit [AllocModel] in
/-- The configuration's copy in the frame. -/
theorem ws_cfg {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 160) = BitVec.ofNat 64 c.cL ∧ X86.word d (B m + BitVec.ofNat 64 168) = c.pL ∧
      X86.word d (B m + BitVec.ofNat 64 184) = BitVec.ofNat 64 c.cF ∧
      X86.word d (B m + BitVec.ofNat 64 192) = c.pF :=
  ⟨h (160, BitVec.ofNat 64 c.cL) (m7 _ _), h (168, c.pL) (m8 _ _), h (184, BitVec.ofNat 64 c.cF) (m10 _ _),
    h (192, c.pF) (m11 _ _)⟩
where
  m7 (m : MachineData) (c : Cfg) : (160, BitVec.ofNat 64 c.cL) ∈ ws m c := (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.head _)))))))))
  m8 (m : MachineData) (c : Cfg) : (168, c.pL) ∈ ws m c := (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  m10 (m : MachineData) (c : Cfg) : (184, BitVec.ofNat 64 c.cF) ∈ ws m c := (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  m11 (m : MachineData) (c : Cfg) : (192, c.pF) ∈ ws m c := (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

/-! ## The configuration's drop -/

/-- **At the drop glue's entry** from the frame's base. -/
structure DropIn (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  rdi : reg st.data .rdi = B m + BitVec.ofNat 64 160
  words : WordsAt st.data.dmem (B m) (ws m c)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  ko : Kept m.dmem st.data.dmem
  lv : Lv m st.data.dmem
  cfg : CfgB m c st.data.dmem

/-- The call slot written by a walk from a point. -/
theorem slot_of {m : MachineData} (hpre : Pre m) {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (hko : Kept m.dmem st.data.dmem) (hm1 : Match (E1 m st.data ret) S st1.data)
    (hww : writesWithin S [(0, 0, 8)] = true) :
    SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
  have hh := hm1.sameOutside_range (E1_wf hpre hko ret) hww (r := 0) (sz := 280) (lo := 0) (hi := 8) rfl
    ((B_ok hpre hko).2.mono (by decide)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hh
  exact hh

/-- **A point through a walk writing only the call slot.** -/
theorem PtB.slot {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 : MachineState} (h : PtB m c st)
    (hf : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8)) (hk : Kept st.data.dmem st1.data.dmem) :
    WordsAt st1.data.dmem (B m) (ws m c) ∧ SameOutside m.dmem st1.data.dmem (Fr m) ∧
      Kept m.dmem st1.data.dmem ∧ Lv m st1.data.dmem ∧ CfgB m c st1.data.dmem :=
  ⟨words_xt hpre (ws_off m c) h.words hf fun _ => slot_xt hpre,
    (h.fr.trans hf).mono fun _ hq => hq.elim id fun hq => xt_fr hpre (slot_xt hpre hq), h.ko.trans hk,
    fun q hq => ((xt_keep hpre hf fun _ => slot_xt hpre).2 q).trans (h.lv q hq),
    h.cfg.xt hpre hf (fun _ => slot_xt hpre) hk⟩

theorem dropIn_of {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (h : PtB m c st) (hm1 : Match (E1 m st.data ret) S st1.data) (hok : dropOk S = true) : DropIn m c st1 := by
  simp only [dropOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hdi, hsp⟩, hww⟩, -⟩, -⟩ := hok
  have hf := slot_of hpre h.ko hm1 hww
  obtain ⟨hw, hfr, hko, hlv, hcf⟩ := h.slot hpre hf (hm1.kept (E1_wf hpre h.ko ret))
  exact ⟨(reg_of hm1 hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (reg_of hm1 hdi).trans (eval_ptr rfl 160),
    hw, hm1.df.trans h.df, hfr, hko, hlv, hcf⟩

omit [XHostV] in
/-- A block's bytes miss what was data memory at the entry. -/
theorem blk_notData {m : MachineData} {d : DataMem} {p : BitVec 64} {cp : Nat} (hb : WdcModel.Blk m d p cp)
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) : ¬InRange p (cp * 8) q := fun h => by
  obtain ⟨j, hj, rfl⟩ := in_split h
  rw [hb.fr j hj] at hq
  exact absurd hq (by decide)

theorem dropPre {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} (hd : DropIn m c st) :
    DropVec2.Pre st.data := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hs : DropVec2.selfOf st.data = B m + BitVec.ofNat 64 160 := hd.rdi
  have hWd : (DropVec2.W st.data).toNat = (rspOf m).toNat - 288 - stack := by
    show (rspOf st.data - BitVec.ofNat 64 16 - BitVec.ofNat 64 stack).toNat = _
    rw [hd.rsp, toNat_below (by rw [toNat_below (by rw [hB]; omega_only [h0])]; rw [hB]; omega_only [h0]),
      toNat_below (by rw [hB]; omega_only [h0]), hB]
    omega_only [h0]
  have hsn : (B m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 112 := by
    rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW]), hB]; omega_only [h0]
  obtain ⟨bM, bN⟩ := B_ok hpre hd.ko
  have wm : Mapped st.data.dmem (DropVec2.W st.data) (stack + 24) ∧ NoWrap (DropVec2.W st.data) (stack + 24) :=
    part_ok (wMap hpre.stk) (wNw hpre.stk) hd.ko (by rw [hWd, hW]; omega_only [h0])
      (by rw [hWd, hW]; omega_only [h0, w0])
  have sA : Apart (B m + BitVec.ofNat 64 160) 40 (DropVec2.W st.data) (stack + 24) := by
    unfold Apart; rw [hsn, hWd]; omega_only [h0]
  have sG : Apart (B m + BitVec.ofNat 64 160) 40 base size := by
    have g := wG hpre.stk
    unfold Apart at g ⊢
    rw [hsn]
    omega_only [g, hW, h0]
  obtain ⟨c160, c168, c184, c192⟩ := ws_cfg hd.words
  have w0' : DropVec2.wOf st.data 0 = BitVec.ofNat 64 c.cL := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_zero]; exact c160
  have w8 : DropVec2.wOf st.data 8 = c.pL := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c168
  have w24 : DropVec2.wOf st.data 24 = BitVec.ofNat 64 c.cF := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c184
  have w32 : DropVec2.wOf st.data 32 = c.pF := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c192
  have wmM : Mapped m.dmem (DropVec2.W st.data) (stack + 24) :=
    (part_ok (wMap hpre.stk) (wNw hpre.stk) (Kept.refl _) (by rw [hWd, hW]; omega_only [h0])
      (by rw [hWd, hW]; omega_only [h0, w0])).1
  have smM : Mapped m.dmem (B m + BitVec.ofNat 64 160) 40 :=
    (part_ok (wMap hpre.stk) (wNw hpre.stk) (Kept.refl _) (by rw [hsn, hW]; omega_only [h0])
      (by rw [hsn, hW]; omega_only [h0, w0])).1
  have own : ∀ {p : BitVec 64} {cp : Nat}, WdcModel.Blk m st.data.dmem p cp → 0 < cp → DropVec2.Own st.data p :=
    fun {p cp} hb hcp => ⟨hb.nz, cp * 8, hb.live, hb.map, hb.nw, hb.ag,
      apart_fresh (by omega) (by omega) hb.nw hb.fr wmM,
      by rw [hs]; exact apart_fresh (by omega) (by decide) hb.nw hb.fr smM⟩
  have hL := hd.cfg.hL
  have hF := hd.cfg.hF
  have hL1 : 1 ≤ LOf m := by unfold LOf; omega
  have szL : DropVec2.sz st.data c.pL = c.cL * 8 := by unfold DropVec2.sz; rw [hd.cfg.bL.live]; rfl
  have szF : DropVec2.sz st.data c.pF = c.cF * 8 := by unfold DropVec2.sz; rw [hd.cfg.bF.live]; rfl
  refine { sMap := by rw [hs]; exact bM.shift (o := 160) (n' := 40) (by decide)
           sNw := by rw [hs]; exact bN.shift (o := 160) (n' := 40) (by decide) (by decide)
           sp := by rw [hd.rsp, hB]; omega_only [h0]
           wMap := wm.1
           wNw := wm.2
           wG := by
             have g := wG hpre.stk
             unfold Apart at g ⊢
             rw [hWd]
             omega_only [g, hW, h0, w0]
           sW := by rw [hs]; exact sA
           sG := by rw [hs]; exact sG
           df := hd.df.trans hpre.stk.df
           own1 := fun _ => by rw [w8]; exact own hd.cfg.bL (by omega)
           own2 := fun _ => by rw [w32]; exact own hd.cfg.bF (by omega)
           dist := fun _ _ => by
             rw [w8, w32, szL, szF]
             refine ⟨fun he => ?_, hd.cfg.ap⟩
             have a := hd.cfg.ap
             rw [he] at a
             unfold Apart at a
             omega }

/-- The blocks the drop frees: the two configuration blocks. -/
theorem blocks_eq {m : MachineData} {c : Cfg} {st1 : MachineState} (hd : DropIn m c st1) :
    DropVec2.blocks st1.data = [(c.pL, c.cL * 8), (c.pF, c.cF * 8)] := by
  have hs : DropVec2.selfOf st1.data = B m + BitVec.ofNat 64 160 := hd.rdi
  obtain ⟨c160, c168, c184, c192⟩ := ws_cfg hd.words
  have e0 : DropVec2.wOf st1.data 0 = BitVec.ofNat 64 c.cL := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_zero]; exact c160
  have e8 : DropVec2.wOf st1.data 8 = c.pL := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c168
  have e24 : DropVec2.wOf st1.data 24 = BitVec.ofNat 64 c.cF := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c184
  have e32 : DropVec2.wOf st1.data 32 = c.pF := by
    unfold DropVec2.wOf; rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]; exact c192
  have szL : DropVec2.sz st1.data c.pL = c.cL * 8 := by unfold DropVec2.sz; rw [hd.cfg.bL.live]; rfl
  have szF : DropVec2.sz st1.data c.pF = c.cF * 8 := by unfold DropVec2.sz; rw [hd.cfg.bF.live]; rfl
  have hL := hd.cfg.hL
  have hF := hd.cfg.hF
  have ⟨l1, l2⟩ := hd.cfg.clt
  have n0 : BitVec.ofNat 64 c.cL ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1] at this
    unfold LOf at hL
    simp at this
    omega
  have n1 : BitVec.ofNat 64 c.cF ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l2] at this
    unfold LOf at hF
    simp at this
    omega
  unfold DropVec2.blocks
  rw [e0, e8, e24, e32, szL, szF]
  simp only [n0, n1, ↓reduceIte, List.cons_append, List.nil_append]

/-- What the drop keeps: every byte that was data memory at the entry, off the registry and its window. -/
theorem drop_keep {m : MachineData} (hpre : Pre m) {c : Cfg} {st1 : MachineState} {d2 : MachineData}
    (hd : DropIn m c st1) (hq : DropVec2.Post st1.data d2) :
    (∀ q, (m.dmem.get? q).isSome → ¬InRange base size q → ¬InRange (DropVec2.W st1.data) (stack + 16) q →
      d2.dmem.get? q = st1.data.dmem.get? q) ∧ SameOutside m.dmem d2.dmem (Fr m) ∧ Kept m.dmem d2.dmem ∧
      Lv m d2.dmem ∧ d2.df = m.df := by
  obtain ⟨⟨-, hl, hfr, hko, hdf⟩, -⟩ := hq
  have hnb : ∀ q, (m.dmem.get? q).isSome → ¬∃ b ∈ DropVec2.blocks st1.data, InRange b.1 b.2 q := by
    intro q hq ⟨b, hb, hin⟩
    rw [blocks_eq hd] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact blk_notData hd.cfg.bL hq hin
    · exact blk_notData hd.cfg.bF hq hin
  have hWin : ∀ q, InRange (DropVec2.W st1.data) (stack + 16) q → InRange (W m) (stack + 1400) q := fun q h => by
    obtain ⟨hB, hW, h0, w0⟩ := geo hpre
    have hWd : (DropVec2.W st1.data).toNat = (rspOf m).toNat - 288 - stack := by
      show (rspOf st1.data - BitVec.ofNat 64 16 - BitVec.ofNat 64 stack).toNat = _
      rw [hd.rsp, toNat_below (by rw [toNat_below (by rw [hB]; omega_only [h0])]; rw [hB]; omega_only [h0]),
        toNat_below (by rw [hB]; omega_only [h0]), hB]
      omega_only [h0]
    unfold InRange at h ⊢
    rw [BitVec.toNat_sub] at h ⊢
    rw [hWd] at h
    have := q.isLt
    omega_only [h, hWd, hW, h0, w0, this]
  refine ⟨fun q hq hb hw => hfr q fun h => h.elim (hnb q hq) fun h => h.elim hb hw, ?_, fun q hq =>
    hko q (hnb q hq) (hd.ko q hq), fun q hq => ?_, hdf.trans hd.df⟩
  · refine (hd.fr.trans hfr).mono fun q h => h.elim id fun h => ?_
    rcases h with ⟨b, hb, hin⟩ | h | h
    · by_cases hq : (m.dmem.get? q).isSome
      · exact absurd ⟨b, hb, hin⟩ (hnb q hq)
      · exact .inr (.inr (.inr (.inr (by cases h' : m.dmem.get? q <;> simp_all))))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inl (hWin q h)))
  · refine (hl q fun b hb he => ?_).trans (hd.lv q hq)
    rw [blocks_eq hd] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    have hL := hd.cfg.hL
    have hF := hd.cfg.hF
    rcases hb with rfl | rfl
    · have := hd.cfg.bL.fr 0 (by unfold LOf at hL; omega)
      rw [BitVec.add_zero] at this
      rw [show q = c.pL from he, this] at hq
      exact absurd hq (by decide)
    · have := hd.cfg.bF.fr 0 (by unfold LOf at hF; omega)
      rw [BitVec.add_zero] at this
      rw [show q = c.pF from he, this] at hq
      exact absurd hq (by decide)

/-- The transcript's bytes through the drop. -/
theorem drop_self {m : MachineData} (hpre : Pre m) {c : Cfg} {st1 : MachineState} {d2 : MachineData}
    (hd : DropIn m c st1) (hq : DropVec2.Post st1.data d2) :
    ∀ i < 360, d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) = st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hWd : (DropVec2.W st1.data).toNat = (rspOf m).toNat - 288 - stack := by
    show (rspOf st1.data - BitVec.ofNat 64 16 - BitVec.ofNat 64 stack).toNat = _
    rw [hd.rsp, toNat_below (by rw [toNat_below (by rw [hB]; omega_only [h0])]; rw [hB]; omega_only [h0]),
      toNat_below (by rw [hB]; omega_only [h0]), hB]
    omega_only [h0]
  intro i hi
  refine (drop_keep hpre hd hq).1 _ (hpre.sM i hi) (nin0 hpre.sN base_nw hpre.sG (Nat.le_refl _) hi) fun h => ?_
  have a := hpre.sW
  have s0 := hpre.sN
  unfold Apart at a
  unfold NoWrap at s0
  rw [inRange_iff (by rw [hWd]; omega_only [h0, w0, hW]), hWd, toNat_add_ofNat _ _ (by omega_only [s0, hi])] at h
  omega_only [h, a, hW, h0, s0, hi]

/-- The frame's pushes and return address through the drop. -/
theorem drop_ws0 {m : MachineData} (hpre : Pre m) {c : Cfg} {st1 : MachineState} {d2 : MachineData}
    (hd : DropIn m c st1) (hq : DropVec2.Post st1.data d2) : WordsAt d2.dmem (B m) (ws0 m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hWd : (DropVec2.W st1.data).toNat = (rspOf m).toNat - 288 - stack := by
    show (rspOf st1.data - BitVec.ofNat 64 16 - BitVec.ofNat 64 stack).toNat = _
    rw [hd.rsp, toNat_below (by rw [toNat_below (by rw [hB]; omega_only [h0])]; rw [hB]; omega_only [h0]),
      toNat_below (by rw [hB]; omega_only [h0]), hB]
    omega_only [h0]
  obtain ⟨bM, bN⟩ := B_ok hpre (Kept.refl m.dmem)
  have g := wG hpre.stk
  unfold Apart at g
  intro p hp
  have hle : 224 ≤ p.1 ∧ p.1 ≤ 272 := by
    simp only [ws0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hw := hd.words p (List.mem_append_left _ hp)
  rw [← hw]
  refine word_congr fun i hi => ?_
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 272 + p.1 + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, hle, hi]), hB,
      Nat.add_assoc]
  refine (drop_keep hpre hd hq).1 _ ?_ ?_ ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact bM _ (by omega)
  · rw [inRange_iff base_nw, e]
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    omega_only [g, hW, h0, w0, hle, hi, b0]
  · rw [inRange_iff (by rw [hWd]; omega_only [h0, w0, hW]), hWd, e]
    omega_only [hle, hi, h0]

/-- **The drop**, then a continuation from its return. -/
theorem dropThen {k : Nat} (hdr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post) {m : MachineData}
    (hpre : Pre m) {c : Cfg} {st1 : MachineState} {env : Env} {j : Nat} (hpc : Stop.Ok env k st1 (.call dropL j))
    (hd : DropIn m c st1) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + j) → rspOf st2.data = B m + BitVec.ofNat 64 8 →
      WordsAt st2.data.dmem (B m) (ws0 m) → st2.data.df = m.df → SameOutside m.dmem st2.data.dmem (Fr m) →
      Kept m.dmem st2.data.dmem → Lv m st2.data.dmem →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ i < 360, st2.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i)) → Eventually stepX Q st2) :
    Eventually stepX Q st1 :=
  call_leaf hpc hdr (dropPre hpre hd) fun st2 hpc2 hsp2 hq => by
    obtain ⟨-, hfr, hko, hlv, hdf⟩ := drop_keep hpre hd hq
    exact cont st2 hpc2 (by rw [hsp2, hd.rsp]) (drop_ws0 hpre hd hq) hdf hfr hko hlv hq.2
      (drop_self hpre hd hq)

end

end X86.Pilot.RV2
