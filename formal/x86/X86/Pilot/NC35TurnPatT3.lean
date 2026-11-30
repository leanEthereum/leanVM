module

public import X86.Pilot.NC35TurnPatT2
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, `q[i]`'s store and the second scan's end test

`q`'s block (`qBlk`): its 16-byte elements mapped, apart from anything data memory at the head (`q_apart`).
`finStore`: the turn's end after a walk that stores `q[i]` alone (the copy at 451, or `dot_block`'s result), to the
next pattern's head or 457. From the second scan's head (315, `step315`): past the pattern's claims, `h - 1` is not
active and the turn computes `dot_block` (349); else to the scan's body (318).
-/

namespace X86.Pilot.NC35TurnPatT3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35BodyPre6

@[expose] public section

section
variable [AllocModel]

/-- `q`'s block is allocated (`q` has an element of index `i`). -/
theorem qBlk {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) : A.qc ≠ 0 ∧ NB d0 d A.qp (16 * A.qc.toNat) ∧ i < A.qc.toNat := by
  have hcap := hH.qcap
  have hq0 : A.qc ≠ 0 := fun h => by
    have : A.qc.toNat = 0 := by rw [h]; rfl
    omega_only [hcap, this, hi]
  exact ⟨hq0, hH.qb hq0, by omega_only [hcap, hi]⟩

/-- `q[i]`'s 16 bytes: mapped, not wrapping, at `qp + 16 i` as a number. -/
theorem qEl {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) : Mapped d (A.qp + BitVec.ofNat 64 (16 * i)) 16 ∧ NoWrap (A.qp + BitVec.ofNat 64 (16 * i)) 16 ∧
      (A.qp + BitVec.ofNat 64 (16 * i)).toNat = A.qp.toNat + 16 * i := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hn := hb.nw
  unfold NoWrap at hn
  have e : (A.qp + BitVec.ofNat 64 (16 * i)).toNat = A.qp.toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [hn, hc])
  exact ⟨mapped_sub hb.map hb.nw (by omega_only [e]) (by omega_only [e, hc]),
    by unfold NoWrap; omega_only [e, hn, hc], e⟩

/-- A byte of `q`'s block is fresh at the head and not the registry's. -/
theorem qByte {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) {q : BitVec 64} (h1 : A.qp.toNat + 16 * i ≤ q.toNat) (h2 : q.toNat < A.qp.toNat + 16 * i + 16) :
    d0.get? q = none ∧ ¬InRange base size q := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hn := hb.nw
  unfold NoWrap at hn
  have e : q = A.qp + BitVec.ofNat 64 (q.toNat - A.qp.toNat) := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, hn, hc])]; omega_only [h1])
  refine ⟨by rw [e]; exact hb.fresh _ (by omega_only [h1, h2, hc]), fun hin => ?_⟩
  have rg := hb.rg
  have hbw := AllocModel.base_nw
  unfold Apart at rg
  unfold NoWrap at hbw
  rw [inRange_iff hbw] at hin
  omega_only [hin, rg, h1, h2, hc]

/-- A range of data memory at the head and `q[i]` are apart. -/
theorem q_apart {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) {a : BitVec 64} {n : Nat} (hm : Mapped d0 a n) (hn : NoWrap a n) (h0 : 0 < n) :
    Apart a n (A.qp + BitVec.ofNat 64 (16 * i)) 16 := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hnw := hb.nw
  unfold NoWrap at hnw
  refine apart_fresh hm hn h0 (fun j hj => ?_) (by unfold NoWrap; rw [(qEl hH hi).2.2]; omega_only [hnw, hc])
    (by decide)
  rw [add_off]
  exact hb.fresh _ (by omega_only [hj, hc])

end

variable [AllocModel] [XHost]

/-- **The turn's end after `q[i]`'s store**: the next pattern's head, or 457. -/
theorem finStore {k : Nat} {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat}
    {st st1 : MachineState} (hK : PK m t h d0 A p st) (hvk : VK m st1)
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 h) (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 h - 1)
    (h10 : st1.data.regs.get64 .r10 = pat m (paN m)) (hbx : st1.data.regs.get64 .rbx = pat m (p + 1))
    (hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (p + 1)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st1.data.dmem X)
    (hX : ∀ q, X q → A.qp.toNat + 16 * qi m t h p ≤ q.toNat ∧ q.toNat < A.qp.toNat + 16 * qi m t h p + 16)
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = G m)
    (hbp : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) {v : Nat → BitVec 64}
    (hq : qStep m t h (blk m t h) (sm m t h) (pq m t h p).q p = upd2 (pq m t h p).q (qi m t h p) v)
    (h0 : word st1.data.dmem (A.qp + BitVec.ofNat 64 (16 * qi m t h p)) = v 0)
    (h1 : word st1.data.dmem (A.qp + BitVec.ofNat 64 (16 * qi m t h p + 8)) = v 1)
    (hpc : (st1.pc = Host.addrOf (k + 284) ∧ p + 1 < paN m) ∨ (st1.pc = Host.addrOf (k + 457) ∧ p + 1 = paN m)) :
    Gl k m t h d0 A p st1 := by
  have hB := hK.fb.bd
  have hi := qi_lt hK.lt hK.fb.lo hK.fb.hi
  have gX : GX m d0 [] X := fun q hq => .inr (qByte hB.heap hi (hX q hq).1 (hX q hq).2)
  have hcf := hB.cf.keep hf (sv_safe' hpre fun q hq => .inr fun hz => by
    have := mapped_some (hpre.kMap.of_kept hB.k0) hz
    rw [(qByte hB.heap hi (hX q hq).1 (hX q hq).2).1] at this
    exact absurd this (by decide)) hdf hk
  have hfb := fdb_gen hpre hK.fb hf gX (by decide +kernel) (by decide +kernel) hk hcf hsp hbp h15
  have hw := gx_w hpre hB.k0 gX
  have kw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_win hpre hf hw (lo := 0) (hi := 5888) (fun w hw => absurd hw List.not_mem_nil) (Nat.le_refl _)
      (Nat.zero_le _) ho
  have hps : PsMem m t st1.data.dmem A (pq m t h (p + 1)) := by
    rw [pq_succ, hq]
    exact ps_store (hB.heap) hK.ps hi hf hX h0 h1
  rcases hpc with ⟨hpc, hlt⟩ | ⟨hpc, heq⟩
  · exact .inl ⟨⟨hpc, hfb.fd h12, hvk, hlt, hax, hbx, h10, (kw 384 (by decide)).trans hK.w384,
      (kw 392 (by decide)).trans hK.w392, (kw 376 (by decide)).trans hK.w376, (kw 176 (by decide)).trans hK.w176, hps⟩,
      h14⟩
  · refine .inr ⟨hpc, hfb.fd h12, hvk, (kw 176 (by decide)).trans hK.w176, ?_⟩
    rw [X86.Pilot.NC35TurnPat0.pr_zero, ← heq]
    exact hps

/-- **The second scan's end test** (315). -/
theorem step315 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 315))
    (hS : Sc2 m t h d0 A p j st) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 318) ∧ Sc2 m t h d0 A p j st' ∧ j < pcN m p) ∨
      L349 k m t h d0 A p 0 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hS.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have h8 := pc8 hpre hP hlt
  have hle := hS.le
  have hrcx := hS.rcx
  have hrdi := hS.rdi
  ok_split w315_ok with abx a12 a14 asp akp avz a432 aww arg bsp bkp bvk bww
  walk_open hp w315 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  · -- Past the claims: `h - 1` not active, `dot_block`.
    have hj : j = pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hact' : active m p (h - 1) = false := act_false fun i hi => hS.miss i (by omega_only [hi, hj])
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r13, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      reg_all hm1 akp hq
    have hK1 := pk_fr hpre hK hf1 [(400, 408)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w315.S0.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl (by omega_only [ho])
    refine .done _ (.inr ⟨hpc1, hK1, ?_, ?_, hS.act, by rw [hact', Bool.and_false], (hkr .r13 (by simp)).trans hS.r13,
      (reg_of hm1 a12).trans ((eval_ptr rfl 1728).trans (f_g m 1696)),
      (reg_of hm1 a14).trans ((eval_ptr rfl 3776).trans (f_g m 3744)), (reg_of hm1 abx).trans rfl, by decide,
      fun u hu => (hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp avz u (List.mem_range.mpr hu)))).trans rfl⟩)
    · rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl]
      have : loadSym w315.S0.mem 0 216 8 = .load 0 216 8 := by decide +kernel
      rw [this]
      show E.load 0 216 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 216 = G m + BitVec.ofNat 64 184 from
        f_g m 184]
      exact hS.w184
    · rw [hwd 400 (by decide), show 400 + 32 = 432 from rfl, a432]
      exact hS.rbx
  · -- Claims left: to the body.
    have hj : j ≠ pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kAll, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kAll])).trans hB.rbp)
      ((hkr .r15 (by simp [kAll])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    have kw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil)
        (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kAll])),
      (hkr .r12 (by simp [kAll])).trans hS.r12, (hkr .r14 (by simp [kAll])).trans hS.r14,
      (hkr .r10 (by simp [kAll])).trans hS.r10, (hkr .rbx (by simp [kAll])).trans hS.rbx,
      (hkr .r13 (by simp [kAll])).trans hS.r13, (hkr .rax (by simp [kAll])).trans hS.rax,
      (hkr .rcx (by simp [kAll])).trans hrcx, (hkr .rdx (by simp [kAll])).trans hS.rdx,
      (hkr .rsi (by simp [kAll])).trans hS.rsi, (hkr .rdi (by simp [kAll])).trans hrdi,
      (kw 184 (by decide)).trans hS.w184, hS.act, hS.smt, hle, hS.miss⟩, by omega_only [hj, hle]⟩)

end

end X86.Pilot.NC35TurnPatT3
