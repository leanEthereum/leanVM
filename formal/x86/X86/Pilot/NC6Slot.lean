module

public import X86.Pilot.NC6Lem

/-!
# `New_call_6`: the slot store

`w35`: block `b`'s eight words to slot `b` (`slots + 64 b`), then the next block's head or the return (`slotStep`).
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_6 X86.Pilot.NC6Walks

@[expose] public section

theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

theorem shl6 (b : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

section
variable [XHost] {P : PV}

omit [XHost] in
theorem pops_words {m d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    ∀ q ∈ pops, q.2 + 8 ≤ 312 ∧ word d.dmem (B m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
  have w := h.words
  simp only [pops, List.forall_mem_cons]
  exact ⟨⟨by decide, w (256, m.regs.get64 .rbx) (by simp [ws])⟩,
    ⟨by decide, w (264, m.regs.get64 .r12) (by simp [ws])⟩, ⟨by decide, w (272, m.regs.get64 .r13) (by simp [ws])⟩,
    ⟨by decide, w (280, m.regs.get64 .r14) (by simp [ws])⟩, ⟨by decide, w (288, m.regs.get64 .r15) (by simp [ws])⟩,
    ⟨by decide, w (296, m.regs.get64 .rbp) (by simp [ws])⟩,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The slot store's writes: the stack and slot `b`. -/
theorem slotW {m : MachineData} (hpre : Pre P m) {b : Nat} {d : MachineData} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d [(B m, 312), (slotA m b, 64)] (fun _ => 0) 0) S st.data)
    (hwf : (Env.ofMachine d [(B m, 312), (slotA m b, 64)] (fun _ => 0) 0).WF)
    (hw : writesWithin S [(0, 24, 40), (0, 56, 72), (0, 184, 248), (1, 0, 64)] = true) :
    SameOutside d.dmem st.data.dmem fun q => InRange (K m) 12528 q ∨ InRange (slotA m b) 64 q := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have sn := hwf.noWrap 1 (slotA m b) 64 rfl
  unfold NoWrap at sn
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> simp only at h1 h2
  · exact .inl (inK hpre (by omega) (by omega))
  · exact .inl (inK hpre (by omega) (by omega))
  · exact .inl (inK hpre (by omega) (by omega))
  · exact .inr (by rw [inRange_iff (by omega)]; omega)

/-- **The slot store**: slot `b` written, then block `b + 1`'s head or the return. -/
theorem slotStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre P m) {b : Nat} (st : MachineState)
    (hH : H35 k P m b st) : Eventually (stepX) (fun st' => H51 k P m (b + 1) st' ∨ Ret P m st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hB := hH.bs
  have hk := hB.cf.kept
  have hbe : b + 1 ≤ eOf m := hH.lt
  have hle' : lo m (b + 1) ≤ lo m (eOf m) := lo_mono m hH.lt
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  obtain ⟨sm, sn⟩ := slot_ok hpre hk hH.ge hH.lt
  have hsK : Apart (B m) 312 (slotA m b) 64 := by
    have a := hpre.sK
    have sn0 := hpre.sNw
    have sL := hpre.sLt
    have := hH.ge
    have hs : (slotA m (sOf m)).toNat = (slP m).toNat + 64 * sOf m := toNat_add_ofNat _ _ (by omega)
    have hb : (slotA m b).toNat = (slP m).toNat + 64 * b := toNat_add_ofNat _ _ (by omega)
    have := hH.ge
    unfold Apart at a ⊢
    unfold NoWrap at sn0
    omega
  let E := Env.ofMachine st.data [(B m, 312), (slotA m b, 64)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, ⟨sm, sn⟩, trivial⟩ (List.pairwise_pair.mpr hsK)
  have hm : Match E S35 st.data := by
    have h0 : Match E (init [312, 64] [(.r12, .ptr 0 56), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rg.r12.trans (eval_ptr rfl 56).symm,
        hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := slotA m b) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 6)) = _
    rw [hH.rg.r15, hH.rg.r14, shl6]
    rfl
  have hx : ∀ q, (InRange (K m) 12528 q ∨ InRange (slotA m b) 64 q) → XT m q := fun q h =>
    h.elim .inl fun h => .inr (.inl (slot_sub hpre hH.ge hH.lt h))
  have hdk : ∀ {d d' : DataMem}, Done P m d b (lo m (b + 1)) →
      SameOutside d d' (fun q => InRange (K m) 12528 q ∨ InRange (slotA m b) 64 q) →
      Done P m d' b (lo m (b + 1)) := fun hd hf =>
    hd.keep hpre (Nat.le_of_lt hH.lt) hle' hf
      (fun b' h1 h2 q hq hs => hq.elim (fun hq => (inK_not hpre hq).1 (slot_sub hpre h1 (by omega) hs))
        fun hq => slot_disj hpre h2 hH.lt hs hq)
      fun i' h1 h2 q hq hc => hq.elim (fun hq => (inK_not hpre hq).2 (chunk_sub hpre (by omega) hc))
        fun hq => slot_not_out hpre (slot_sub hpre hH.ge hH.lt hq) (chunk_sub hpre (by omega) hc)
  have hval : ∀ {S : SState} {d : MachineData}, Match E S d → S.regions = [312, 64] →
      loadSym S.mem 1 0 8 = .reg .r10 → loadSym S.mem 1 8 8 = .reg .r11 → loadSym S.mem 1 16 8 = .load 0 40 8 →
      loadSym S.mem 1 24 8 = .load 0 48 8 → loadSym S.mem 1 32 8 = .reg .r8 → loadSym S.mem 1 40 8 = .reg .rdi →
      loadSym S.mem 1 48 8 = .load 0 72 8 → loadSym S.mem 1 56 8 = .load 0 80 8 →
      ∀ j < 8, word d.dmem (slotA m b + BitVec.ofNat 64 (8 * j)) = slotV P m b j := by
    intro S d hm' hr a0 a8 a16 a24 a32 a40 a48 a56 j hj
    have hW : ∀ o, o + 8 ≤ 64 → word d.dmem (slotA m b + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 1) (sz := 64) (by rw [hr]; rfl) rfl ho
    have l0 : ∀ o, o + 8 ≤ 312 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl fm ho
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 0 (by decide), a0]; exact hH.r10
    · rw [hW 8 (by decide), a8]; exact hH.r11
    · rw [hW 16 (by decide), a16]; exact (l0 40 (by decide)).trans hH.w40
    · rw [hW 24 (by decide), a24]; exact (l0 48 (by decide)).trans hH.w48
    · rw [hW 32 (by decide), a32]; exact hH.r8
    · rw [hW 40 (by decide), a40]; exact hH.rdi
    · rw [hW 48 (by decide), a48]; exact (l0 72 (by decide)).trans hH.w72
    · rw [hW 56 (by decide), a56]; exact (l0 80 (by decide)).trans hH.w80
  have hdone : ∀ {d : MachineData}, Done P m d.dmem b (lo m (b + 1)) →
      (∀ j < 8, word d.dmem (slotA m b + BitVec.ofNat 64 (8 * j)) = slotV P m b j) →
      Done P m d.dmem (b + 1) (lo m (b + 1)) := fun hd hs =>
    ⟨fun b' h1 h2 j hj => (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (fun h => hd.slot b' h1 h j hj)
      fun h => h ▸ hs j hj, hd.rows⟩
  have hc14 : ∀ c : Bool, (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rbx)).eval E = c →
      (c = true ↔ b + 1 = eOf m) := fun c h => by
    have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1)) (E.regs .rbx) = c := h
    rw [show E.regs .r14 = _ from hH.rg.r14, show E.regs .rbx = _ from hH.rg.rbx, addN, X86.Cfg.eqN,
      lt64 (by omega)] at h'
    rw [← h']
    simp only [decide_eq_true_eq]
    rfl
  ok_split w35_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 a24 a16 a8 a0 a56 a48 a40 a32 m240 m232 m224 m216
    m208 m200 m192 m184 m64 m56 m32 m24 ww0 rg0 k1 ax1 sp1 r121 r141 b24 b16 b8 b0 b56 b48 b40 b32 n240 n232 n224
    n216 n208 n200 n192 n184 n64 n56 n32 n24 ww1 rg1
  refine walk_then hp w35 hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have heq : b + 1 = eOf m := (hc14 _ hc.1).mp rfl
    have hf1 := slotW hpre hm' hwf ww0
    have hd1 := hdone (hdk hB.done hf1) (hval hm' rg0 a0 a8 a16 a24 a32 a40 a48 a56)
    refine ⟨exit_ret (r := 0) (o := 304) rfl fm (by decide)
      (hB.cf.words (304, word m.dmem (rspOf m)) (by simp [ws])) hpc',
      exit_rsp hm' rfl sp0 (b312 m), ⟨fun b' h1 h2 j hj => hd1.slot b' h1 (by omega) j hj,
        fun i h1 h2 => hd1.rows i h1 (by rw [heq]; exact h2), (hB.fr.trans hf1).mono fun q h => h.elim id (hx q),
        exit_saved hm' rfl fm pops_ok (pops_words hB.cf) fun q hq hn => (pops_all q hq hn).elim,
        hk.trans (hm'.kept hwf), hm'.df.trans hB.cf.df⟩⟩
  · have hne : b + 1 ≠ eOf m := fun h => absurd ((hc14 _ hc.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc'
    have hf1 := slotW hpre hm' hwf ww1
    have hd1 := hdone (hdk hB.done hf1) (hval hm' rg1 b0 b8 b16 b24 b32 b40 b48 b56)
    refine ⟨hpc', by have := hH.ge; omega, by omega, ⟨CallFrame.walk hB.cf hm' hwf ww1 (r := 0) rfl
        (by simp [wordsAvoid, ws]) (fun q hq hne b' sz' hb => ?_), hd1, (hB.fr.trans hf1).mono fun q h => h.elim id
        (hx q), (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8)⟩,
      ⟨(hm'.regs .r12 _ r121).trans (eval_ptr rfl 56), (reg_all hm' k1 (q := .r13) (by simp)).trans hH.rg.r13,
        (reg_all hm' k1 (q := .rbp) (by simp)).trans hH.rg.rbp, ?_,
        (reg_all hm' k1 (q := .rbx) (by simp)).trans hH.rg.rbx,
        (reg_all hm' k1 (q := .r15) (by simp)).trans hH.rg.r15⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hsK.symm
    · rw [hm'.regs .r14 _ r141]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hH.rg.r14, addN]

end

end

end X86.Pilot.NC6Model
