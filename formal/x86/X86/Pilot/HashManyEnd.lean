module

public import X86.Pilot.HashManyBlock

/-!
# Pilot: `hash_many_from_state_uninit`, a group's digests

`hash_from_state`'s state over memory that agrees on the state and the input (`finalAt_congr`); the scatter (`wF`,
the group's digests a region of their own): the four digests written, the next group's inputs; to the next group's
head or past the groups (`fstep`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (lanesAt)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-! ## The model over agreeing memory -/

theorem xorBlock_congr (S : KeccakState) {b b' : Nat → BitVec 64} (h : ∀ j < 17, b j = b' j) :
    xorBlock S b = xorBlock S b' := by
  apply Vector.ext
  intro j hj
  simp only [xorBlock, Vector.getElem_ofFn]
  by_cases hj' : j < 17
  · simp only [hj', ↓reduceIte, h j hj']
  · simp only [hj', ↓reduceIte]

theorem lanesAt_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {s : BitVec 64}
    (hs : ∀ o < 200, ¬X (s + BitVec.ofNat 64 o)) : lanesAt d' s = lanesAt d s :=
  congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hf.word fun t ht => by
    have := j.isLt
    rw [← add_ofNat_add]
    exact hs _ (by omega)))

theorem absorbAt_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {s a : BitVec 64}
    {len : Nat} (hs : ∀ o < 200, ¬X (s + BitVec.ofNat 64 o)) (ha : ∀ o < len, ¬X (a + BitVec.ofNat 64 o)) :
    ∀ q, 136 * q ≤ len → absorbAt d' s a q = absorbAt d s a q
  | 0, _ => lanesAt_congr hf hs
  | q + 1, hq => by
    have hb : ∀ j < 17, blkAt d' a q j = blkAt d a q j := fun j hj => hf.word fun t ht => by
      rw [← add_ofNat_add]
      exact ha _ (by omega)
    rw [absorbAt, absorbAt, absorbAt_congr hf hs ha q (by omega), xorBlock_congr _ hb]

theorem tailAt_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {len : Nat}
    (ha : ∀ o < len, ¬X (a + BitVec.ofNat 64 o)) : tailAt d' a len = tailAt d a len := by
  have hp : ∀ i, padAt d' a len i = padAt d a len i := by
    intro i
    by_cases hi : i < len % 136
    · simp only [padAt, hi, ↓reduceIte, msgAt, hf _ (ha (136 * (len / 136) + i) (by omega))]
    · simp only [padAt, hi, ↓reduceIte]
  funext j
  simp only [tailAt, hp]

/-- **`hash_from_state`'s state over memory that agrees** on the state's bytes and the input's. -/
theorem finalAt_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {s a : BitVec 64}
    {len : Nat} (hs : ∀ o < 200, ¬X (s + BitVec.ofNat 64 o)) (ha : ∀ o < len, ¬X (a + BitVec.ofNat 64 o)) :
    finalAt d' s a len = finalAt d s a len := by
  unfold finalAt
  rw [absorbAt_congr hf hs ha _ (by omega), tailAt_congr hf ha]

theorem inp4 (m : MachineData) (g : Nat) :
    BitVec.ofNat 64 (4 * lenOf m) + inp m (4 * g) = inp m (4 * (g + 1)) := by
  unfold inp
  rw [BitVec.add_comm (BitVec.ofNat 64 (4 * lenOf m)), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]

section
variable [XHostV]

/-- Input `i`'s state over memory that keeps the state and the inputs. -/
theorem fin_congr {m : MachineData} (hpre : Pre m) {d : DataMem} {c : Nat} (hf : SameOutside m.dmem d (Wr m c))
    (hc : c ≤ nOf m) {i : Nat} (hi : i < nOf m) : finalAt d (stOf m) (inp m i) (lenOf m) = fin m i :=
  finalAt_congr hf (fun _ ho => notWrSt hpre hc ho) fun _ ho => notWrIn hpre hc hi ho

/-! ## The scatter -/

/-- The scatter's environment: the whole frame, the pushes, the group's digests. -/
def EF (m d : MachineData) (g : Nat) : Env :=
  Env.ofMachine d [(G m, 2944), (SA m, 56), (outOf m + BitVec.ofNat 64 (128 * g), 128)] (fun _ => 0) 0

theorem eO_nat {m : MachineData} (hpre : Pre m) {g : Nat} (hlt : 4 * g + 4 ≤ nOf m) :
    (outOf m + BitVec.ofNat 64 (128 * g)).toNat = (outOf m).toNat + 128 * g := by
  have P := pn hpre
  have := P.o1; have := P.ol
  exact toNat_add_ofNat _ _ (by omega)

theorem ef_wf {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hA : A260 k m g st) :
    (EF m st.data g).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hlt := hA.gc.lt
  have hk := hA.gc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have o1 := P.o1; have oT := P.oT; have ol := P.ol; have t1 := P.t1
  have eO := eO_nat hpre hlt
  obtain ⟨hmO, hnO⟩ := part_ok (b := outOf m + BitVec.ofNat 64 (128 * g)) (n := 128) hpre.oMap hpre.oNw hk
    (by omega) (by omega)
  simp only [EF]
  env_wf

theorem ef_match {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hA : A260 k m g st) :
    Match (EF m st.data g) SO st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hm0 : Match (EF m st.data g) (init [2944, 56, 128] [(.rsp, .ptr 0 1024), (.rbx, .ptr 2 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.gc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm),
      hA.gc.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  exact hm0.withAlign (r := 0) (k := 5) (by align_omega)

/-- The scatter's writes: the frame and the group's digests. -/
theorem ef_frame {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hA : A260 k m g st)
    {S : SState} {st' : MachineState} (hm' : Match (EF m st.data g) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true) (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 2944) ∨ (q.1 = 2 ∧ q.2.2 ≤ 128)) :
    SameOutside st.data.dmem st'.data.dmem
      (fun p => InRange (G m) 2944 p ∨ InRange (outOf m + BitVec.ofNat 64 (128 * g)) 128 p) := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hlt := hA.gc.lt
  have o1 := P.o1; have ol := P.ol; have t1 := P.t1
  have eO := eO_nat hpre hlt
  refine ((hm'.sameOutside_within (ef_wf hpre hA) hww).mono fun a ⟨q, hq, b', sz, hb, h1, h2⟩ => ?_)
  rcases hl q hq with ⟨h0, hhi⟩ | ⟨h0, hhi⟩
  · rw [h0] at hb
    simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    rw [inRange_iff (by omega)]
    omega
  · rw [h0] at hb
    simp only [EF, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    rw [inRange_iff (by omega)]
    omega

/-- What the scatter gives, whichever way it leaves. -/
structure FOut (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  lt : 4 * g + 4 ≤ nOf m
  cf : CallFrame m (SA m) (ws m) st.data
  ccs : CallFrame m (G m) (cs m) st.data
  gwn : CallFrame m (G m) (gw m (g + 1)) st.data
  rsp : rspOf st.data = F m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (4 * lenOf m)
  r15 : st.data.regs.get64 .r15 = stOf m
  rbx : st.data.regs.get64 .rbx = outOf m + BitVec.ofNat 64 (128 * (g + 1))
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (g + 1)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (128 * ngOf m - 128 * (g + 1))
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  done : Done m st.data.dmem (4 * (g + 1))
  frame : SameOutside m.dmem st.data.dmem (Wr m (4 * (g + 1)))

/-- The digests: those before the group kept, the group's four from the states. -/
theorem f_done {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st st' : MachineState} (hA : A260 k m g st)
    (hm' : Match (EF m st.data g) wF.S0 st'.data)
    (hfw : SameOutside st.data.dmem st'.data.dmem
      (fun p => InRange (G m) 2944 p ∨ InRange (outOf m + BitVec.ofNat 64 (128 * g)) 128 p)) :
    Done m st'.data.dmem (4 * (g + 1)) := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hlt := hgc.lt
  have o1 := P.o1; have ol := P.ol; have t1 := P.t1
  have eO := eO_nat hpre hlt
  have hwf := ef_wf hpre hA
  obtain ⟨hmG, hnG⟩ := mapG hpre hgc.cf.kept (n := 2944) (by decide)
  ok_split wF_ok with hsp hbx hdx hdi hsi hkp h64 h80 hdg hww hr
  intro i hi j hj
  by_cases hig : i < 4 * g
  · rw [hfw.word fun t ht hin => ?_]
    · exact hgc.done i hig j hj
    · rw [← add_ofNat_add] at hin
      rcases hin with h | h
      · exact outNotT hpre (o := 32 * i + 8 * j + t) (by omega) (gT0 hpre (by decide) h)
      · rw [inRange_iff (by omega), eO, toNat_add_ofNat _ _ (by omega)] at h
        omega
  · obtain ⟨s, rfl⟩ : ∃ s, i = 4 * g + s := ⟨i - 4 * g, by omega⟩
    have hs : s < 4 := by omega
    rw [show 32 * (4 * g + s) + 8 * j = 128 * g + (32 * s + 8 * j) by omega, add_ofNat_add,
      hm'.word hwf (r := 2) (sz := 128) (b := outOf m + BitVec.ofNat 64 (128 * g)) (o := 32 * s + 8 * j)
        (by rw [hr]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hdg s (List.mem_range.mpr hs)) j
        (List.mem_range.mpr hj))]
    show (EF m st.data g).load 0 (2112 + 32 * j + 8 * s) 8 = _
    rw [EF, load_eq (r := 0) (off := 2112 + 32 * j + 8 * s) rfl hmG (by omega)]
    have h := hA.st j (by omega) s hs
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + 32 * j + 8 * s by omega] at h
    exact h

/-- The scatter, at its state `S0`. -/
theorem fout {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st st' : MachineState} (hA : A260 k m g st)
    (hm' : Match (EF m st.data g) wF.S0 st'.data) : FOut m g st' := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hlt := hgc.lt
  have o1 := P.o1; have oT := P.oT; have ol := P.ol; have t1 := P.t1
  have eO := eO_nat hpre hlt
  have hwf := ef_wf hpre hA
  obtain ⟨hmG, hnG⟩ := mapG hpre hgc.cf.kept (n := 2944) (by decide)
  ok_split wF_ok with hsp hbx hdx hdi hsi hkp h64 h80 hdg hww hr
  have hkq : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hfw := ef_frame hpre hA hm' hww (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨rfl, by decide⟩)
  have hW : ∀ o, o + 8 ≤ 2944 →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wF.S0.mem 0 o 8).eval (EF m st.data g) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 2944) (by rw [hr]; rfl) rfl ho
  have hld : ∀ o v, (o, v) ∈ gw2 m g → o + 8 ≤ 2944 → (EF m st.data g).load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hA.c2.word_at h)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2944 → (EF m st.data g).load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hgc.cc.word_at h)
  have hcs0 : CallFrame m (G m) (cs m) st.data :=
    ⟨fun p hp => hgc.cc.words p (List.mem_append_left _ hp), hgc.cc.df, hgc.cc.kept⟩
  have hfr : SameOutside m.dmem st'.data.dmem (Wr m (4 * (g + 1))) :=
    (hgc.frame.trans hfw).mono fun p h => by
      rcases h with (h | h) | (h | h)
      · exact .inl (h.mono (by omega))
      · exact .inr h
      · exact .inr (gT0 hpre (by decide) h)
      · left
        rw [inRange_iff (by omega)]
        rw [inRange_iff (by omega), eO] at h
        omega
  refine ⟨hlt, hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
    hcs0.walk hm' hwf hww (r := 0) (sz := 2944) rfl rfl (by cf_hap), ⟨fun p hp => ?_, hm'.df.trans hgc.cf.df,
      hgc.cf.kept.trans (hm'.kept hwf)⟩,
    (hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans hgc.rbp,
    (hkq .r12 (by simp)).trans hgc.r12, (hkq .r13 (by simp)).trans hgc.r13, (hkq .r15 (by simp)).trans hA.r15,
    (hm'.regs .rbx _ hbx).trans (hld _ _ (by simp [gw2]) (by decide)),
    (hm'.regs .rdx _ hdx).trans (hld _ _ (by simp [gw2]) (by decide)),
    (hm'.regs .rdi _ hdi).trans (hld _ _ (by simp [gw2]) (by decide)),
    (hm'.regs .rsi _ hsi).trans (hcs _ _ (by simp [cs]) (by decide)), f_done hpre hA hm' hfw, hfr⟩
  simp only [gw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [hW 1064 (by decide), h64]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) ((EF m st.data g).load 0 1064 8) = _
    rw [hgc.r13, hcs 1064 (inp m (4 * g)) (by simp [gw]) (by decide), ← inp4]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [hW 1080 (by decide), h80]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) ((EF m st.data g).load 0 1080 8) = _
    rw [hgc.r13, hcs 1080 (inp m (4 * g) + BitVec.ofNat 64 (136 * nbOf m)) (by simp [gw]) (by decide), ← inp4]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_assoc]

/-- The scatter's exit test: past the groups exactly when the next group is the last. -/
theorem f_cond {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hA : A260 k m g st) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1200 8) (.load 0 1200 8)) (.lit 0)).eval (EF m st.data g) =
      decide (g + 1 = ngOf m) := by
  have P := pn hpre
  have hlt := hA.gc.lt
  have := P.olt; have := P.ol
  obtain ⟨hmG, -⟩ := mapG hpre hA.gc.cf.kept (n := 2944) (by decide)
  have h1200 : (EF m st.data g).load 0 1200 8 = BitVec.ofNat 64 (128 * ngOf m - 128 * (g + 1)) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hA.c2.word_at (by simp [gw2]))
  have hng : g + 1 ≤ ngOf m := by unfold ngOf; omega
  have hn : 128 * ngOf m < 2 ^ 64 := by unfold ngOf; omega
  simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h1200]
  rw [eqN (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- **The scatter**: the four digests written, the next group's inputs; to its head or past the groups. -/
theorem fstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hA : A260 k m g st) : Eventually (stepX) (fun st' => H72 k m (g + 1) st' ∨ R304 k m st') st := by
  have hc := f_cond hpre hA
  refine walk_then hp wF (ef_wf hpre hA) (by walk_ret) hA.pc (ef_match hpre hA)
    ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1200 8) (.load 0 1200 8)) (.lit 0)).eval
        (EF m st.data g))) = true := hc'.1
    rw [hc] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    have h := fout hpre hA hm'
    have hng : 4 * (g + 1) + 4 ≤ nOf m := by have := h.lt; unfold ngOf at hc1; omega
    exact ⟨hpc', ⟨hng, h.cf, ⟨fun p hp => (List.mem_append.mp hp).elim (h.ccs.words p) (h.gwn.words p), h.ccs.df,
      h.ccs.kept⟩, h.rsp, h.rbp, h.r12, h.r13, h.rbx, h.done, h.frame⟩, h.rdx, h.rsi, h.rdi, h.r15⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1200 8) (.load 0 1200 8)) (.lit 0)).eval
        (EF m st.data g))) = false := hc'.1
    rw [hc] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    have h := fout hpre hA hm'
    refine ⟨hpc', h.cf, ⟨fun p hp => ?_, h.ccs.df, h.ccs.kept⟩, h.rsp, h.rbp, h.r12, h.r15, h.rsi,
      by rw [← hc1]; exact h.done, by rw [← hc1]; exact h.frame⟩
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact h.ccs.word_at (by simp [cs])

end

end

end X86.Pilot.HashMany
