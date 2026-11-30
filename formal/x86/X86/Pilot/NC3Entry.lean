module

public import X86.Pilot.NC3Kit

/-!
# `product::polynomial`'s pool task (`New_call_3`): the prologue and the exit

From the entry through the pushes and the frame's alignment (`wE`), the page probes, the closure's words and the
broadcast constant (`wP`) to the first item's head, or the exit for an empty range; the exit (`wX`). An item's output
kept by writes missing it (`oo_keep`).
-/

namespace X86.Pilot.NC3Entry

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- A word's bytes of a range that does not wrap. -/
theorem in_word {a : BitVec 64} {n o j : Nat} (ha : NoWrap a n) (ho : o + 8 ≤ n) (hj : j < 8) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold NoWrap at ha
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A fresh block, through a change that keeps data memory. -/
theorem nb_kept {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : NB d0 d p n) (hk : Kept d d') : NB d0 d' p n :=
  ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh⟩

/-- **An item's output**, through writes missing its slot and its blocks. -/
theorem oo_keep {c : Cf} {m : MachineData} {i : Nat} {d d' : DataMem} (h : OutOk c m i d)
    (hsn : NoWrap (slotA m i) 48) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hX : ∀ q, X q → ¬InRange (slotA m i) 48 q ∧
      (word d (slotA m i) = 38400 → ¬InRange (word d (slotA m i + BitVec.ofNat 64 8)) 307200 q) ∧
      ¬InRange (word d (slotA m i + BitVec.ofNat 64 32)) 49152 q) : OutOk c m i d' := by
  have hs : ∀ o, o + 8 ≤ 48 → word d' (slotA m i + BitVec.ofNat 64 o) = word d (slotA m i + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hq => (hX _ hq).1 (in_word hsn ho hj)
  have hs0 : word d' (slotA m i) = word d (slotA m i) := by
    have := hs 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hsp := h.sums
  have hsv : ∀ w < 6144, word d' (word d (slotA m i + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * w)) =
      word d (word d (slotA m i + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * w)) := fun w hw =>
    hf.word fun j hj hq => (hX _ hq).2.2 (in_word hsp.nw (by omega) hj)
  refine ⟨(hs 24 (by decide)).trans h.w24, (hs 40 (by decide)).trans h.w40, by rw [hs 16 (by decide), hs0]; exact h.len,
    ?_, by rw [hs 32 (by decide)]; exact nb_kept hsp hk, by rw [hs 32 (by decide)]; exact h.sal,
    fun w hw => by rw [hs 32 (by decide), hsv w hw]; exact h.sv w hw⟩
  rw [hs0, hs 8 (by decide)]
  exact h.bits.imp id fun ⟨a, b, c⟩ => ⟨a, b, nb_kept c hk⟩

section
variable [XHost]

/-- The stack region's first `KN` bytes. -/
theorem inT0 {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    (h : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43856) : InRange (T0 m) KN p := by
  obtain ⟨-, -, -, -, -, h5⟩ := gp hpre
  unfold KN
  have h6 : (T0 m).toNat + stack + 43856 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (by decide) _) h5
  exact (inRange_iff (n := stack + 43856) (by rw [← Nat.add_assoc]; exact h6)).mpr
    ⟨h.1, by rw [← Nat.add_assoc]; exact h.2⟩

/-! ## The prologue -/

omit [AllocModel] in
/-- The pushes and the return address, from the entry walk. -/
theorem cf_entry {m : MachineData} {st : MachineState}
    (hw : ∀ o, o + 8 ≤ 56 → word st.data.dmem (SA m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0))
    (hmS : Mapped m.dmem (SA m) 56) (hdf : st.data.df = m.df) (hk : Kept m.dmem st.data.dmem) :
    CallFrame m (SA m) (ws m) st.data := by
  ok_split wE_ok with a1 a2 a3 hsv a5 a6
  refine ⟨fun p hp => ?_, hdf, hk⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hw 0 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 0 (by simp))]; rfl)
  · exact (hw 8 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 1 (by simp))]; rfl)
  · exact (hw 16 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 2 (by simp))]; rfl)
  · exact (hw 24 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 3 (by simp))]; rfl)
  · exact (hw 32 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 4 (by simp))]; rfl)
  · exact (hw 40 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv 5 (by simp))]; rfl)
  · refine (hw 48 (by decide)).trans ?_
    rw [beq_iff_eq.mp wE_ret]
    show (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0).load 0 48 8 = _
    rw [load_eq (r := 0) rfl hmS (by decide), sa48]

omit [AllocModel] [XHost] in
theorem rsp_prologue (m : MachineData) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = F m + BitVec.ofNat 64 35552 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-- **The prologue**: the first item's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H36 k c m (sOf m) st ∨ X403 k c m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  pre_facts hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [sa48]
  ok_split wE_ok with hsp1 hbp1 hkp1 hsv1 hww1 hrg1
  walk_leaves hp wE hwf0 rfl hm0 [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hcf1 := cf_entry (fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho) hmS hm1.df hk1
  have hrsp1 : rspOf st1.data = F m + BitVec.ofNat 64 35552 := by
    rw [show rspOf st1.data = _ from reg_of hm1 hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = _
    rw [ptr0 rfl]
    exact rsp_prologue m
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by reg_auto []
  have hst1 : SameOutside m.dmem st1.data.dmem
      (fun p => (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43856) := by frame_auto [hf1]
  have kC := hpre.cK
  have kL := hpre.lK
  have lC := hpre.lC
  unfold KN at kC kL hpre_kNw
  rw [Apart] at kC kL lC
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clo m + BitVec.ofNat 64 o) = cw m o := fun o ho => by
    keep_auto [hst1]
  have hon1 : word st1.data.dmem ONES = onesV := by
    rw [← hpre.lV]
    refine hst1.word fun j hj h => ?_
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  obtain ⟨hmF, hnF⟩ := mapF hpre hk1
  rw [NoWrap] at hnF
  have hmC := hpre.cMap.of_kept hk1
  have hmL := hpre.lMap.of_kept hk1
  have hmS1 := hmS.of_kept hk1
  let EP := Env.ofMachine st1.data [(F m, 35584), (SA m, 56), (clo m, 40), (ONES, 8)] (fun _ => 0) 0
  have hwfP : EP.WF := by env_auto
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 2) rfl hmC ho).trans (hcl1 o ho)
  have hl3 : (Sym.load 3 0 8).eval EP = onesV := by
    show EP.load 3 0 8 = _
    rw [load_eq (r := 3) rfl hmL (by decide), BitVec.add_zero]
    exact hon1
  have hrdi : st1.data.regs.get64 .rdi = clo m := reg_all hm1 hkp1 (by simp)
  have hrsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := reg_all hm1 hkp1 (by simp)
  have hrdx : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := reg_all hm1 hkp1 (by simp)
  have h0 : Match EP (init [35584, 56, 40, 8] [(.rsp, .ptr 0 35552), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0)]
      [(onesL, 3)]) st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 35552).symm,
      hrbp1.trans (eval_ptr rfl 40).symm, hrdi.trans (ptr0 rfl).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hmP : Match EP SP st1.data := h0.withAlign (by rw [Env.base_eq (b := F m) (n := 35584) rfl]; omega)
  ok_split wP_ok with f0 ww0 rg0 f1 it1 s72 s88 s112 s120 s128 s136 s448 ww1 rg1
  have hcf : ∀ (st' : MachineState) {S : SState}, Match EP S st'.data → ∀ {lim : List (Nat × Nat × Nat)},
      writesWithin S lim = true → limIn lim 0 35584 = true →
      SameOutside st1.data.dmem st'.data.dmem (limF m lim) ∧ CallFrame m (SA m) (ws m) st'.data := by
    intro st' S hm' lim hw hin
    have hf := frW hm' hwfP hw rfl hin
    exact ⟨hf, hcf1.keep hf (fun p hp i hi h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      have hp8 : p.1 + 8 ≤ 56 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega) hm'.df (hm'.kept hwfP)⟩
  have hdn : ∀ {d : DataMem} {lim : List (Nat × Nat × Nat)}, limIn lim 0 35584 = true →
      SameOutside st1.data.dmem d (limF m lim) → SameOutside m.dmem d (Wr m (sOf m)) := fun hin hf =>
    (hst1.trans hf).mono fun p h => .inr (.inl (inT0 hpre (h.elim id fun h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      omega)))
  walk_leaves hp wP hwfP hpc1 hmP []
  · -- An empty range.
    have hes : eOf m ≤ sOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww0 (by decide)
    unfold frOk at f0
    ok_split f0 with hsp0 hbp0
    refine .done _ (.inr ⟨hpc', by reg_auto [], by reg_auto [], hcf2,
      ⟨fun i h1 h2 => absurd h2 (by omega), ?_⟩⟩)
    rw [show Wr m (eOf m) = Wr m (sOf m) by unfold Wr; rw [Nat.sub_eq_zero_of_le hes, Nat.sub_self]]
    exact hdn (by decide) hf2
  · -- The first item's head.
    have hlt : sOf m < eOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww1 (by decide)
    unfold frOk at f1
    ok_split f1 with hsp2 hbp2
    unfold itOk at it1
    ok_split it1 with hbx2 h132 h142
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 35584) (by rw [rg1]; rfl) rfl ho
    have hk2 : Kept m.dmem st'.data.dmem := hk1.trans (hm'.kept hwfP)
    refine .done _ (.inl ⟨hpc', Nat.le_refl _, hlt, by reg_auto [],
      ⟨by reg_auto [], by reg_auto [], by reg_auto [], by reg_auto [], hcf2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      ⟨fun i h1 h2 => absurd h2 (by omega), hdn (by decide) hf2⟩, hk2, Kept.refl _, SameOutside.refl _ _⟩)
    · rw [hW 88 (by decide), s88]; exact hl1 24 (by decide)
    · rw [hW 112 (by decide), s112]; exact hl1 32 (by decide)
    · rw [hW 120 (by decide), s120]; exact hl1 16 (by decide)
    · rw [hW 128 (by decide), s128]; exact hl1 8 (by decide)
    · rw [hW 136 (by decide), s136]; exact hrdx
    · intro t ht
      rw [hW (448 + 8 * t) (by omega), beq_iff_eq.mp (List.all_eq_true.mp s448 t (by simp; omega))]
      exact hl3
    · rw [hW 72 (by decide), s72, show (Sym.reg .rsi).eval EP = _ from hrsi]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)

/-! ## The exit -/

/-- **The exit**: the pops and the return, every item done. -/
theorem exit {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X403 k c m st) : Eventually (stepX) (Ret c m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hX.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SX st.data := by match_auto using [SX, fr] [hX.rsp, hX.rbp]
  ok_split wX_ok with ex ww0 rg0
  unfold exitOk at ex
  ok_split ex with hsp hpop
  walk_leaves hp wX hwf hX.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hcf := hX.cf.keep hf1 (fun _ _ _ _ ⟨q, hq, _⟩ => by simp at hq) hm'.df (hm'.kept hwf)
  refine .done _ ⟨exit_ret (r := 1) rfl hmS (o := 48) (by decide) (hX.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun i h1 h2 => ?_, hX.dn.frame.trans hf1 |>.mono fun p h => h.elim id fun ⟨q, hq, _⟩ => by simp at hq,
    exit_saved hm' rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hcf.kept, hcf.df⟩
  · refine oo_keep (hX.dn.done i h1 h2) ?_ hf1 (hm'.kept hwf) fun _ ⟨q, hq, _⟩ => by simp at hq
    have o0 := hpre.oNw
    unfold NoWrap oN outS slotA at o0
    unfold NoWrap slotA
    have : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hlt : (outB m + BitVec.ofNat 64 (48 * sOf m)).toNat + 48 * (i - sOf m) < 2 ^ 64 := by omega
    have e : outB m + BitVec.ofNat 64 (48 * i) =
        outB m + BitVec.ofNat 64 (48 * sOf m) + BitVec.ofNat 64 (48 * (i - sOf m)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * sOf m + 48 * (i - sOf m) = 48 * i by omega]
    rw [e, toNat_add_ofNat _ _ hlt]
    omega
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.NC3Entry
