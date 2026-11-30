module

public import X86.Pilot.NC35BodyPre5
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a turn of the runs' initialization loop

From the loop's head at run `r` (91): run `r`'s tag byte zeroed, `memset` of its sums and mass (2064 bytes from 1056),
the counters stepped, to the next run's head or past the last run to 104 (`lturn`).
-/

namespace X86.Pilot.NC35BodyPre6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre5

@[expose] public section

theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

variable [AllocModel]

/-- The saves and the return address miss a change below them or apart from the stack. -/
theorem sv_safe' {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → q.toNat < (SA m).toNat ∨ ¬InRange (Z m) (stack + 8200) q) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj h
  obtain ⟨i1, i2⟩ := sv_in hpre p hp j hj
  rcases hX _ h with h | h
  · omega_only [h, i1]
  · exact h (by rw [inRange_iff (by omega_only [h5])]; omega_only [i1, i2, h0, h1])

variable [Host]

/-- **A turn of the initialization loop.** -/
theorem lturn {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {r : Nat} (st : MachineState)
    (hL : L91 k m t d0 A r st) :
    Eventually (step1 Host.exe) (fun st' => L91 k m t d0 A (r + 1) st' ∨ C104 k m t d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hL.fx
  have hk := hF.k0.trans hF.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hlt := hL.lt
  have hrb := hL.heap.rb (by omega_only [hlt])
  have hbn := hrb.nw
  unfold NoWrap at hbn
  have hRt : (runA A r).toNat = A.rp.toNat + 3136 * r := toNat_add_ofNat _ _ (by omega_only [hbn, hlt])
  have hmR : Mapped st.data.dmem (runA A r) 3136 :=
    mapped_sub hrb.map hrb.nw (by omega_only [hRt]) (by omega_only [hRt, hlt])
  have hnR : NoWrap (runA A r) 3136 := by unfold NoWrap; omega_only [hRt, hbn, hlt]
  have aZB : Apart (Z m) (stack + 8200) A.rp (3136 * rgN m) :=
    apart_fresh (hpre.kMap.of_kept hF.k0) hpre.kNw (by omega_only []) hrb.fresh hrb.nw (by omega_only [hlt])
  have rgB := hrb.rg
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at aZB rgB kG
  unfold NoWrap at hbw
  let E := Env.ofMachine st.data [(F m, 5920), (runA A r, 3136)] (fun _ => 0) (Host.addrOf (k + 97)).toBitVec
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hmR, hnR⟩] [aZB, hRt, f1, f2, g0, g1, hlt]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S91 st.data := by match_with using [S91] [hrsp, hL.r14] [hal]
  ok_split w91_ok with hdi hdx hsi hsp hcs hfw hww hrg
  walk_open hp w91 hwf hL.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hX1 := hm1.sameOutside_within hwf hww
  let Xn : BitVec 64 → Prop := fun q => ((Z m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 32) ∨
    ((runA A r).toNat ≤ q.toNat ∧ q.toNat < (runA A r).toNat + 3136)
  have hx1 : ∀ q, (∃ p ∈ [(0, 24, 32), (1, 0, 1)], ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → Xn q := by
    intro q ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [show E.regions = [(F m, 5920), (runA A r, 3136)] from rfl] at hb
    rcases hp with rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by omega_only [h1, f1], by omega_only [h2]⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by omega_only [h1], by omega_only [h2]⟩
  have xnZ : ∀ q, Xn q → q.toNat < (SA m).toNat ∨ ¬InRange (Z m) (stack + 8200) q := fun q h => by
    rcases h with h | h
    · exact .inl (by omega_only [h, f2])
    · exact .inr (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, aZB, hRt, hlt])
  have hcf1 := hF.cf.keep hX1 (sv_safe' hpre fun q h => xnZ q (hx1 q h)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = runA A r + BitVec.ofNat 64 1056 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 hdi]
    show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1056) = _
    rw [show E.regs .r14 = runA A r from hL.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hlen : Memset.len st1.data = 2064 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 hdx]; rfl
  have hSl := (SA m).isLt
  have hzt : (Memset.zone st1.data).toNat = (F m).toNat - 16 := by
    unfold Memset.zone
    rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hDt : (runA A r + BitVec.ofNat 64 1056).toNat = (runA A r).toNat + 1056 :=
    toNat_add_ofNat _ _ (by omega_only [hRt, hbn, hlt])
  have hk01 := hk.trans hk1
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hF.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]
      exact (mapped_sub hmR hnR (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only [])).of_kept hk1
    · rw [hdst, hlen]; unfold NoWrap; rw [hDt]; omega_only [hRt, hbn, hlt]
    · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hzt]; omega_only [f1]) (by rw [hzt]; omega_only [f1, f2, g0,
        g1])).of_kept hk01
    · unfold NoWrap; rw [hzt]; omega_only [f1, f2, hSl]
    · unfold Apart; rw [hdst, hlen, hDt, hzt]; omega_only [aZB, hRt, hlt, f1, f2, g0, g1]
    · rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g2, g3]
  have hxm : ∀ q, (InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q) →
      Xn q := by
    intro q h
    rcases h with h | h
    · rw [hdst, hlen, inRange_iff (by omega_only [hDt, hRt, hbn, hlt]), hDt] at h
      exact .inr ⟨by omega_only [h], by omega_only [h]⟩
    · rw [inRange_iff (by omega_only [hzt, f1, f2, hSl]), hzt] at h
      exact .inl ⟨by omega_only [h, f1], by omega_only [h, f1]⟩
  refine CallFrame.step hcf1 hpc1 hms hP (X := fun q => InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨
    InRange (Memset.zone st1.data) 40 q) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (sv_safe' hpre fun q h => xnZ q (hxm q h)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.1
  have hk02 := hk01.trans hk2
  obtain ⟨hmF2, hnF2⟩ := mapF hpre hk02
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
  have h12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (rgN m - r) := by
    rw [hcs2 .r12 rfl, reg_cs hm1 hcs rfl]; exact hL.r12
  have hrgl : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  -- What the turn wrote, its consequences.
  have hfs2 : SameOutside st.data.dmem st2.data.dmem Xn :=
    (hX1.trans hq.2.2.1).mono fun q h => h.elim (hx1 q) (hxm q)
  have hrun : ∀ q, (runA A r).toNat ≤ q.toNat → q.toNat < (runA A r).toNat + 3136 →
      q = A.rp + BitVec.ofNat 64 (q.toNat - A.rp.toNat) ∧ q.toNat - A.rp.toNat < 3136 * rgN m := fun q h1 h2 =>
    ⟨BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, hRt, hbn, hlt])]; omega_only [h1,
      hRt]), by omega_only [h1, h2, hRt, hlt]⟩
  have hW0 : ∀ q, Xn q → W0 m d0 q := fun q h => by
    rcases h with h | h
    · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, f2, g0, g1])
    · obtain ⟨e, hi⟩ := hrun q h.1 h.2
      exact .inr (.inr (by rw [e]; exact hrb.fresh _ hi))
  have hfr : ∀ q, Xn q → (∃ w ∈ ([] : List (Nat × Nat)), (G m).toNat + w.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    rcases h with h | h
    · exact .inr (.inl (by omega_only [h, f0, g3]))
    · exact .inr (by omega_only [h, aZB, hRt, hlt, g3, g4, g0, g1])
  have hreg : ∀ i < size, ¬Xn (base + BitVec.ofNat 64 i) := fun i hi h => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [hbw, hi])
    rcases h with h | h
    · rw [e] at h; omega_only [h, kG, hi, f1, f2, g0, g1]
    · rw [e] at h; omega_only [h, rgB, hi, hRt, hlt]
  have hlv2 : ∀ p, live st2.data.dmem p = live st.data.dmem p := MallocKit.live_eq hfs2 hreg
  have hqx : A.qc ≠ 0 → ∀ q, Xn q → ¬InRange A.qp (16 * A.qc.toNat) q := fun hqc q h => by
    rcases h with h | h
    · exact nb_out hpre hF.k0 (hL.qh.qb hqc) (.inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, f2,
        g0, g1]))
    · have ap := hL.heap.qr hqc (by omega_only [hlt])
      have qn := (hL.qh.qb hqc).nw
      unfold Apart at ap
      unfold NoWrap at qn
      rw [inRange_iff qn]
      omega_only [h, ap, hRt, hlt]
  have hq2 : QH m t d0 st2.data.dmem A.qc A.qp := by
    refine ⟨hL.qh.qcap, hL.qh.q63, fun h0 => nb_keep (hL.qh.qb h0) (hk1.trans hk2) (hlv2 _), fun i hi => ?_⟩
    by_cases h0 : A.qc = 0
    · have hz : A.qc.toNat = 0 := by rw [h0]; rfl
      have := hL.qh.qcap
      exfalso
      omega_only [hi, this, hz]
    · rw [nb_word (hL.qh.qb h0) hfs2 (hqx h0) (by have := hL.qh.qcap; omega_only [this, hi])]
      exact hL.qh.qz i hi
  have co : (cstT m).map Prod.fst = [16, 48, 320, 328, 344, 352, 360] := rfl
  have tag1 : st1.data.dmem.get? (runA A r) = some 0 := by
    have hb := hm1.bytesAt_write (r := 1) (o := 0) (n := 1) rfl (by decide) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hfw)
    have := hb 0 (by simp)
    simp only [BitVec.add_zero, List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero] at this
    rw [this]
    simp [Sym.eval, byteOf]
  have hnot : ¬(InRange (Memset.dst st1.data) (Memset.len st1.data) (runA A r) ∨
      InRange (Memset.zone st1.data) 40 (runA A r)) := by
    rintro (h | h)
    · rw [hdst, hlen, inRange_iff (by omega_only [hDt, hRt, hbn, hlt]), hDt] at h; omega_only [h]
    · rw [inRange_iff (by omega_only [hzt, f1, f2, hSl]), hzt] at h
      omega_only [h, aZB, hRt, hlt, f1, f2, g0, g1]
  have hz2 : ∀ i < 258, word st2.data.dmem (A.rp + BitVec.ofNat 64 (3136 * r) + BitVec.ofNat 64 (1056 + 8 * i)) =
      0 := by
    intro i hi
    have hz := hq.1
    rw [hdst, hlen, show Memset.byte st1.data = 0 by
      unfold Memset.byte reg; rw [reg_of hm1 hsi]; simp [Sym.eval, byteOf]] at hz
    have hmd : Mapped st2.data.dmem (runA A r + BitVec.ofNat 64 1056) 2064 :=
      (mapped_sub hmR hnR (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only [])).of_kept (hk1.trans hk2)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact word_zero_of hz hmd (o := 8 * i) (by omega_only [hi])
  have common : ∀ st3 : MachineState, st3.data.dmem = st2.data.dmem → st3.data.df = st2.data.df →
      rspOf st3.data = G m →
      (∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st3.data.regs.get64 q = st2.data.regs.get64 q) →
      Fx m t d0 st3 ∧ WordsAt st3.data.dmem (G m) (T104 m t A) ∧ QH m t d0 st3.data.dmem A.qc A.qp ∧
        st3.data.regs.get64 .rbx = ew m (tmP m) 64 ∧ Heap m t d0 st3.data.dmem A ∧
        RunsInit st3.data.dmem A.rp (r + 1) := by
    intro st3 hd3 hdf3 hsp3 hrg
    have hfs : SameOutside st.data.dmem st3.data.dmem Xn := by rw [hd3]; exact hfs2
    have hk3 : Kept st.data.dmem st3.data.dmem := by rw [hd3]; exact hk1.trans hk2
    have hr : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbx, .rbp, .r13, .r15] →
        st3.data.regs.get64 q = st.data.regs.get64 q := fun q hc hq => by
      rw [hrg q hq, hcs2 q hc, reg_cs hm1 hcs hc]; rfl
    refine ⟨fx_of hF hsp3 ((hr .rbp rfl (.tail _ (.head _))).trans hF.rbp)
      ((hr .r13 rfl (.tail _ (.tail _ (.head _)))).trans hF.r13) ?_
      ⟨by rw [hd3]; exact hcf2.words, hdf3.trans hcf2.df, by rw [hd3]; exact hcf2.kept⟩
      (ws_cst (ws_keep hpre (cst_ws hF.cst) hfs [] hfr _ co (by decide))) hfs hW0 hk3
      (fun q _ => by rw [hd3]; exact hlv2 q),
      ws_keep hpre hL.ws hfs [] hfr [64, 72, 80, 336, 368, 1112, 1120, 1128, 1696, 1704, 1712] rfl (by decide),
      by rw [hd3]; exact hq2, (hr .rbx rfl (.head _)).trans hL.rbx,
      ⟨hq2.qcap, hq2.q63, by rw [hd3]; exact hq2.qb,
        fun h => nb_keep (hL.heap.rb h) hk3 (by rw [hd3]; exact hlv2 _),
        hL.heap.ral, hL.heap.qr, hL.heap.rp0⟩, fun r' hr' => ?_⟩
    · exact (hr .r15 rfl (.tail _ (.tail _ (.tail _ (.head _))))).trans hF.r15
    by_cases hrr : r' < r
    · obtain ⟨h1, h2⟩ := hL.init r' hrr
      have hR' : (A.rp + BitVec.ofNat 64 (3136 * r')).toNat = A.rp.toNat + 3136 * r' :=
        toNat_add_ofNat _ _ (by omega_only [hbn, hlt, hrr])
      have nx : ∀ j < 3136, ¬Xn (A.rp + BitVec.ofNat 64 (3136 * r') + BitVec.ofNat 64 j) := fun j hj h => by
        have e : (A.rp + BitVec.ofNat 64 (3136 * r') + BitVec.ofNat 64 j).toNat = A.rp.toNat + 3136 * r' + j := by
          rw [toNat_add_ofNat _ _ (by omega_only [hR', hbn, hlt, hrr, hj]), hR']
        rcases h with h | h
        · rw [e] at h; omega_only [h, aZB, hlt, hrr, hj, f1, f2, g0, g1]
        · rw [e] at h; omega_only [h, hRt, hrr, hj]
      refine ⟨by rw [hfs _ (by rw [← BitVec.add_zero (A.rp + _)]; exact nx 0 (by decide))]; exact h1,
        fun i hi => ?_⟩
      rw [hfs.word fun j hj => by rw [add_off]; exact nx _ (by omega_only [hi, hj])]
      exact h2 i hi
    · obtain rfl : r' = r := by omega_only [hr', hrr]
      refine ⟨by rw [hd3]; exact (hq.2.2.1 _ hnot).trans tag1, fun i hi => by rw [hd3]; exact hz2 i hi⟩
  ok_split w97_ok with b0r12 b0r14 b0sp b0kp b0mem b1cx b1sp b1kp b1mem
  walk_open hp w97 hwf2 hpc2 hm2 [h12] [hlt, hrgl] as st3 hm3 hc3 hpc3
  · have hlt1 : r + 1 < rgN m := by leaf_only hc3 [h12] [hlt, hrgl]
    obtain ⟨hF3, hws3, hq3, hbx3, hh3, hin3⟩ := common st3 (hm3.dmem_eq hwf2 b0mem) hm3.df
      ((reg_of hm3 b0sp).trans ((eval_ptr rfl 32).trans (f32 m))) fun q hq => reg_all hm3 b0kp hq
    have h14 : st2.data.regs.get64 .r14 = runA A r := by rw [hcs2 .r14 rfl, reg_cs hm1 hcs rfl]; exact hL.r14
    refine .done _ (.inl ⟨hpc3, hF3, hws3, hq3, hbx3, ?_, ?_, hlt1, hh3, hin3⟩)
    · rw [reg_of hm3 b0r12]
      show BinOp.apply .sub .W64 (E2.regs .r12) (BitVec.ofNat 64 1) = _
      rw [show E2.regs .r12 = _ from h12, subN (by omega_only [hlt]), Nat.sub_sub]
    · rw [reg_of hm3 b0r14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 3136) (E2.regs .r14) = _
      rw [show E2.regs .r14 = _ from h14]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold runA
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · have heq : r + 1 = rgN m := by leaf_only hc3 [h12] [hlt, hrgl]
    have hd3 := hm3.dmem_eq hwf2 b1mem
    obtain ⟨hF3, hws3, hq3, hbx3, hh3, hin3⟩ := common st3 hd3 hm3.df
      ((reg_of hm3 b1sp).trans ((eval_ptr rfl 32).trans (f32 m))) fun q hq => reg_all hm3 b1kp hq
    refine .done _ (.inr ⟨hpc3, hF3, hws3, hq3, hbx3, ?_, hh3, heq ▸ hin3⟩)
    rw [reg_of hm3 b1cx]
    show E2.load 0 48 8 = _
    rw [load_eq (r := 0) rfl hmF2 (by decide), show st2.data.dmem = st3.data.dmem from hd3.symm,
      show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]
    exact hF3.cst.c16

end

end X86.Pilot.NC35BodyPre6
