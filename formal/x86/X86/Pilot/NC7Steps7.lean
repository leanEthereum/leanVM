module

public import X86.Pilot.NC7Steps6
public import X86.Pilot.NC7Facts2

/-!
# `New_call_7`: a task's setup past its `calloc`s

From 80: `u` to frame word 40, the state to 72, `4096 g` to 168, the rows zeroed; committed inputs to the lane head
111 (`K111`), rows to 178 (`A178`) and on to the lane head 183 (`R183`).
-/

namespace X86.Pilot.NC7Steps7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps6 X86.Pilot.NC7Facts1 X86.Pilot.NC7Facts2

@[expose] public section

variable [Host] [AllocModel]

/-- A frame byte outside a range of the frame is not in it. -/
theorem notIn_fr2 {m : MachineData} (hpre : Pre m) {lo n o : Nat} (h1 : o < lo ∨ lo + n ≤ o) (h2 : lo + n < 41720)
    (h3 : o < 41720) : ¬InRange (G m + BitVec.ofNat 64 lo) n (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hG, -⟩ := nums hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- `TF` over equal memory, DF and RSP. -/
theorem TF.of_eq {m : MachineData} {g : Nat} {sP uP : BitVec 64} {ws : List (Nat × BitVec 64)}
    {d d' : MachineData} (h : TF m g sP uP ws d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = rspOf d) : TF m g sP uP ws d' :=
  ⟨h.lo, h.hi, ⟨hd ▸ h.cf.words, hdf.trans h.cf.df, hd ▸ h.cf.kept⟩, hsp.trans h.rsp, hd ▸ h.done,
    hd ▸ h.frame, hd ▸ h.sB, hd ▸ h.uB, h.su, hd ▸ h.sD, hd ▸ h.uD, hd ▸ h.keep⟩

/-- **The task's facts past the `calloc`s**, from 80 through a walk writing frame words 40 to 696. -/
theorem tf_of {k : Nat} {m : MachineData} (hP : Pre m) {g : Nat} {sP uP : BitVec 64} {st : MachineState}
    (hA : A80 k m g sP uP st) {d1 : MachineData} (hcf1 : CallFrame m (G m) (ws74 m g) d1)
    (hsp1 : rspOf d1 = G m + BitVec.ofNat 64 8)
    (hf1 : SameOutside st.data.dmem d1.dmem (InRange (G m + BitVec.ofNat 64 40) (696 - 40)))
    (hk1 : Kept st.data.dmem d1.dmem) (h40 : word d1.dmem (G m + BitVec.ofNat 64 40) = uP)
    (h72 : word d1.dmem (G m + BitVec.ofNat 64 72) = sP)
    (h168 : word d1.dmem (G m + BitVec.ofNat 64 168) = BitVec.ofNat 64 (4096 * g)) :
    TF m g sP uP (wsB m g sP uP) d1 ∧ Loaded m g sP 0 0 d1.dmem ∧
      word d1.dmem (G m + BitVec.ofNat 64 24) = inW m 1 := by
  have hl : ∀ q, live d1.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 (reg_notG hP (by decide))
  have hfr : ∀ q, InRange (G m + BitVec.ofNat 64 40) (696 - 40) q → Out m st.data.dmem q :=
    fun q h => .inl (fr_in0 hP h (by decide))
  have hge : g ≤ eOf m := Nat.le_of_lt hA.hi
  refine ⟨⟨hA.lo, hA.hi, ⟨fun p hp => ?_, hcf1.df, hcf1.kept⟩, hsp1, fun g' h1 h2 => ?_, ?_,
    ⟨hA.sB.ne, hA.sB.nw, hA.sB.map.of_kept hk1, hA.sB.rg, hA.sB.fresh, (hl sP).trans hA.sB.lv⟩,
    ⟨hA.uB.ne, hA.uB.nw, hA.uB.map.of_kept hk1, hA.uB.rg, hA.uB.fresh, (hl uP).trans hA.uB.lv⟩, hA.su,
    fun g' h1 h2 => ?_, fun g' h1 h2 => ?_, ?_⟩, fun j hj => ?_, hcf1.word_at (by simp [ws74])⟩
  · simp only [wsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl
    · exact hcf1.words p (List.mem_append_left _ hp)
    · exact hcf1.word_at (by simp [ws74])
    · exact h40
    · exact h72
    · exact h168
  · exact Done.keep hP hA.cf.kept (hA.done g' h1 h2) h1 (by omega) hf1 hfr hk1 (hl _)
  · refine (hA.frame.trans hf1).mono fun q h => ?_
    rcases h with h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
  · rw [slot_word hP hA.cf.kept h1 (by omega) hf1 hfr (by decide)]
    exact hA.sD g' h1 h2
  · rw [slot_word hP hA.cf.kept h1 (by omega) hf1 hfr (by decide)]
    exact hA.uD g' h1 h2
  · rw [hf1 _ (notIn_fr2 hP (by decide) (by decide) (by decide))]
    exact hA.keep
  · split
    · next h => exact absurd h (by omega)
    refine word_zero (hA.sB.map.of_kept hk1 |>.shift (by omega)) fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hf1 _ fun h => blk_out hP hA.sB (by omega) (hfr _ h)]
    exact hA.sZ _ (by omega)

/-- **At 178** (rows): the task's facts, RDI the rows' pointer. -/
structure A178 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 178)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  rdi : reg st.data .rdi = inW m 1
  r14 : reg st.data .r14 = inW m 2
  r15 : reg st.data .r15 = sP
  st0 : Loaded m g sP 0 0 st.data.dmem

/-- **80 to the inputs' first lane**: committed (111) or rows (178). -/
theorem t80 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A80 k m g sP uP st) :
    Eventually (step1 Host.exe) (fun st => K111 k m g sP uP 0 st ∨ A178 k m g sP uP st) st := by
  have hP := hpre.toPre
  have hcf := hA.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hne : reg st.data .rax ≠ 0 := by rw [hA.rax]; exact hA.uB.ne
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.rsp]
  have l24 : E.load 0 24 8 = inW m 1 := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [ws74]))
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [ws74, wsG]))
  have hr13 : ((Sym.reg .r13).eval E).toNat = (inW m 0).toNat := by
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r13 = inW m 0 from hA.r13]
  walk_leaves hp yA2 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  all_goals try (exfalso
                 have h0 := NC7Conds.zero_t hc1.1
                 simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h0
                 exact hne (BitVec.eq_of_toNat_eq (y := 0) h0))
  · ok_split yA2_1 with di sp k1 k2 l168 l72 l40 zs ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (696 - 40)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 40) (hi := 696) rfl (by unfold NoWrap; omega)
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yA2.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
    obtain ⟨htf, hst, -⟩ := tf_of hP hA hcf1 (by reg_auto [hA.rsp]) hf1 (hm1.kept hwf)
      (by rw [hw1 40 (by decide), l40]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rax)
      (by rw [hw1 72 (by decide), l72]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.r15)
      (by rw [hw1 168 (by decide), l168]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rbx)
    refine .done _ (.inr ⟨hpc1, htf, BitVec.eq_of_toNat_eq ((hr13.symm.trans (NC7Conds.zero_t hc1.1))), ?_, ?_, ?_,
      hst⟩)
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hA.r14]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hA.r15]
  · ok_split yA2_2 with ax bx cx di sp r13 k1 k2 l168 l72 l40 zs ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (696 - 40)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 40) (hi := 696) rfl (by unfold NoWrap; omega)
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yA2.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
    obtain ⟨htf, hst, h24⟩ := tf_of hP hA hcf1 (by reg_auto [hA.rsp]) hf1 (hm1.kept hwf)
      (by rw [hw1 40 (by decide), l40]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rax)
      (by rw [hw1 72 (by decide), l72]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.r15)
      (by rw [hw1 168 (by decide), l168]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rbx)
    have hcom : inW m 0 ≠ 0 := fun h => NC7Conds.zero_f hc1.1 (by rw [hr13, h]; rfl)
    refine .done _ (.inl ⟨hpc1, htf, hcom, by decide, h24, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hst⟩)
    · show st1.data.regs.get64 .rcx = _
      reg_auto []
    · show st1.data.regs.get64 .rax = _
      reg_auto [hA.rbx, hA.r13]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [l56]
    · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
      show st1.data.regs.get64 .r13 = _
      reg_auto [hA.r15]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hA.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hA.r14]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]

/-- **178 to the rows' first lane** (183). -/
theorem t178 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A178 k m g sP uP st) : Eventually (step1 Host.exe) (R183 k m g sP uP 0) st := by
  have hP := hpre.toPre
  have hcf := hA.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.tf.rsp]
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (102400 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB, wsG]))
  ok_split yR30_0 with ax bx di sp k1 k2 mm rg
  walk_leaves hp yR30 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  refine .done _ ⟨hpc1, TF.of_eq hA.tf (hm1.dmem_eq hwf mm) hm1.df (by reg_auto [hA.tf.rsp]), hA.row, by decide,
    ?_, ?_, ?_, ?_, hm1.dmem_eq hwf mm ▸ hA.st0⟩
  · show st1.data.regs.get64 .rax = _
    reg_auto []
  · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hA.r15]
  · rw [show 8 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rdi = _
    reg_auto [l104, hA.rdi]
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hA.r14]

end

end X86.Pilot.NC7Steps7
