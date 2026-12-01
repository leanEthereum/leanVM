module

public import X86.Pilot.FmNewEntryInv

/-!
# `leaf::Formula::new`: the entry

`entryStep`: `EntryOk`. `wE` stores `block`, `offset`, `beta` and the pushes; with no coordinate it builds the empty
vector and exits (`At70`), else it calls `__rust_alloc(40 len, 8)` (`allocStep`; `len` past `isize::MAX / 40` traps,
which `Pre.len` excludes). Back at 30, `wA` stores the fresh block's header and reaches the loop's first head or, with
`alpha` empty, the exit.
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Pilot.RustAllocKit
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)
open X86.Code.F.New_180f7a81 (code)

@[expose] public section

theorem pushesN_off {q : Reg64} {o : Nat} (hp : (q, o) ∈ pushesN) : 80 ≤ o ∧ o + 8 ≤ 128 := by
  simp only [pushesN, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

theorem f136 (m : MachineData) : F m + BitVec.ofNat 64 136 = rspOf m + 8#64 := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← f128 m, ← add_ofNat_add] <;> rfl

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

/-- Back from `__rust_alloc`: the frame, the `Block`. -/
noncomputable abbrev EA (m d : MachineData) : Env := Env.ofMachine d [(F m, 152), (blkP m, 80)] (fun _ => 0) 0

/-- **The allocation**: `__rust_alloc(40 len, 8)`, then the loop's first head or the exit. -/
theorem allocStep {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre K b m)
    (hn : b.coords.length ≠ 0) {st1 : MachineState}
    (hm1 : Match (EE m (Host.addrOf (k + 30)).toBitVec) wE.S2 st1.data)
    (hpc1 : Stop.Ok (EE m (Host.addrOf (k + 30)).toBitVec) k st1 (.call allocL 30)) :
    Eventually stepX (fun st => At53 K b k m 0 st ∨ At70 K b k m st) st1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hfn := fNw hpre
  have hbn := hpre.blkNw
  have hfb := blkGeo hpre
  unfold NoWrap at hfn hbn
  have hlen := hpre.len
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 30)).toBitVec)
  ok_split wE_ok with e0sp e0bp e0bx e015 e0si e0dx e0pu e032 e040 e048 e056 e064 e0ww e0r e2di e2si e2sp e2bp e2bx
    e212 e213 e214 e215 e2pu e216 e224 e232 e240 e2ww e2r
  have hW1 : ∀ o, o + 8 ≤ 152 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wE.S2.mem 0 o 8).eval (EE m (Host.addrOf (k + 30)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 152) (by rw [e2r]; rfl) rfl ho
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 128 m := ((reg_of hm1 e2sp).trans (eval_ptr rfl 0)).trans (BitVec.add_zero _)
  have hf0 : SameOutside m.dmem st1.data.dmem fun q => (F m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 128 :=
    (frR hm1 hwf e2ww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (simp only at h1 h2; exact ⟨by omega, by omega⟩)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 128 m) 128) := hf0.mono fun q h => by
    show InRange (F m) 128 q
    rw [inRange_iff (by omega)]
    exact h
  have hl : (EE m (Host.addrOf (k + 30)).toBitVec).load 1 32 8 = BitVec.ofNat 64 b.coords.length := ee_len hpre
  have hdi : (reg st1.data .rdi).toNat = 40 * b.coords.length := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 e2di]
    simp only [sz40S, Sym.eval]
    rw [hl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from reg_of hm1 e2si]; rfl
  have hrs := rstk hpre
  have hpre1 := rustAllocPre hrs hsp1 hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  have hpu1 := pushes_at hW1 (fun q => rfl) e2pu
  have hret1 : word st1.data.dmem (F m + BitVec.ofNat 64 128) = word m.dmem (rspOf m) := by
    rw [hf0.word fun j hj h => by rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega, f128]
  refine call_leaf (env := EE m (Host.addrOf (k + 30)).toBitVec) (k := k) (i := 30) hpc1 hc.alloc hpre1
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hrs hsp1 hk1 hf1 hq2
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hW2 : ∀ o, o + 8 ≤ 136 →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by rw [← add_ofNat_add]; exact alloc_frame hpre hF hfr1 (by omega)
  have hB2 : ∀ o, o + 8 ≤ 80 →
      word st2.data.dmem (blkP m + BitVec.ofNat 64 o) = word m.dmem (blkP m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by
      rw [← add_ofNat_add]
      exact (alloc_ro hpre hF hfr1 (hpre.blk _ (by omega))).trans
        (hf0 _ fun h => by obtain ⟨h1, h2⟩ := h; rw [toNat_add_ofNat _ _ (by omega)] at h1 h2; omega)
  have hfm2 := frameN hpre hk2
  have hblm2 : Mapped st2.data.dmem (blkP m) 80 := fun i hi => hk2 _ (hpre.blk i hi).1
  have hwfA : (EA m st2.data).WF := by env_auto
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2]; exact congrArg (· + 8#64) hsp1
  have hw16 : word st2.data.dmem (F m + BitVec.ofNat 64 16) = blkP m := by
    rw [hW2 16 (by decide), hW1 16 (by decide), e216]
    exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
  have hmA : Match (EA m st2.data) SA st2.data := by
    have h0 : Match (EA m st2.data) (init [152, 80] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := blkP m) (n := 80) rfl, ofInt_natLit, add_ofNat_zero]
    show (EA m st2.data).load 0 16 8 = blkP m
    rw [load_eq (r := 0) rfl hfm2 (by decide)]
    exact hw16
  have kc : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv.1
  have h14 : reg st2.data .r14 = BitVec.ofNat 64 b.coords.length := (kc .r14 rfl).trans ((reg_of hm1 e214).trans hl)
  have h12 : reg st2.data .r12 = reg m .r8 := (kc .r12 rfl).trans (reg_of hm1 e212)
  have h13 : reg st2.data .r13 = alP m := (kc .r13 rfl).trans (reg_of hm1 e213)
  have h15 : reg st2.data .r15 = outOf m := (kc .r15 rfl).trans (reg_of hm1 e215)
  have hbp : reg st2.data .rbp = reg m .r9 := (kc .rbp rfl).trans (reg_of hm1 e2bp)
  have hbx : reg st2.data .rbx = word m.dmem (rspOf m + 8#64) := by
    refine (kc .rbx rfl).trans ((reg_of hm1 e2bx).trans ?_)
    show (EE m _).load 0 136 8 = _
    rw [ee_load0 hpre (by decide), f136]
  have hM2 : ((Sym.ite (.cmp .ult .W64 (.reg .r14) (.reg .r12)) (.reg .r14) (.reg .r12)).eval
      (EA m st2.data)).toNat = nOf b m := by
    rw [ite_toNat]
    show min (reg st2.data .r14).toNat (reg st2.data .r12).toNat = _
    rw [h14, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hkk1 : FmAdd.kAt st1.data.dmem (F m + BitVec.ofNat 64 32) = betaOf m := by
    unfold FmAdd.kAt betaOf
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add, show 32 + 8 = 40 from rfl,
      hW1 32 (by decide), hW1 40 (by decide), e232, e240]
    show pair ((EE m _).load 0 136 8) (reg m .r9) = _
    rw [ee_load0 hpre (by decide), f136]
  have hdf : st2.data.df = m.df := hsv.2.2.trans hm1.df
  ok_split wA_ok with a1si a1dx a1sp a1k a148 a156 a164 a1ww a1r a2sp a2bp a2bx a212 a2k a214 a215 a248 a256 a264
    a272 a2ww a2r
  walk_leaves hp wA hwfA hpc2 hmA [] as st3 hm3 hc3 hpc3
  · have h := hc3.1
    try simp only at h
    exact absurd (BitVec.eq_of_toNat_eq ((eqz_true h).trans rfl)) hp0
  · have h := hc3.1
    try simp only at h
    have hn0 : nOf b m = 0 := by have := eqz_true h; rwa [hM2] at this
    have hW3 : ∀ o, o + 8 ≤ 152 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval (EA m st2.data) :=
      fun o ho => hm3.word hwfA (r := 0) (sz := 152) (by rw [a1r]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem
        fun q => (F m).toNat + 48 ≤ q.toNat ∧ q.toNat < (F m).toNat + 72 :=
      (frR hm3 hwfA a1ww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨h1, h2⟩
    have hk3 := hm3.kept hwfA
    have hkp : ∀ o, o + 8 ≤ 48 ∨ 72 ≤ o → o + 8 ≤ 136 →
        word st3.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => by
        rw [hf3.word fun j hj h => by rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega, hW2 o h2]
    have hkk : FmAdd.kAt st3.data.dmem (F m + BitVec.ofNat 64 32) = betaOf m := by
      rw [← hkk1]
      unfold FmAdd.kAt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add, show 32 + 8 = 40 from rfl,
        hkp 32 (by omega) (by omega), hkp 40 (by omega) (by omega)]
    have hI0 : Inv K b m 0 st3.data.dmem := inv0A hpre hp0 hn hF hadd hfr hk2
      (hf3.mono fun q h => ⟨by omega, by omega⟩) hk3 (by rw [hW3 48 (by decide), a148]; exact h14)
      (by rw [hW3 56 (by decide), a156]; rfl) (by rw [hW3 64 (by decide), a164]; rfl) hkk
    have kr3 : ∀ r ∈ [Reg64.rbx, .rbp, .r15], reg st3.data r = reg st2.data r := fun r hr => reg_all hm3 a1k hr
    refine .done _ (.inr ⟨hpc3, (reg_of hm3 a1sp).trans (eval_ptr rfl 8), ?_, ?_, ?_, ?_, ?_, ?_,
      hm3.df.trans hdf, by rw [hn0]; exact hI0⟩)
    · rw [kr3 _ (by simp), hn0, accN_zero]; unfold betaOf; rw [FmAdd.lo_pair']; exact hbp
    · rw [kr3 _ (by simp), hn0, accN_zero]; unfold betaOf; rw [FmAdd.hi_pair']; exact hbx
    · rw [kr3 _ (by simp)]; exact h15
    · refine (reg_of hm3 a1dx).trans ?_
      show (EA m st2.data).load 0 24 8 = _
      rw [load_eq (r := 0) rfl hfm2 (by decide), hW2 24 (by decide), hW1 24 (by decide), e224]
      rfl
    · refine (reg_of hm3 a1si).trans ?_
      show (EA m st2.data).load 0 16 8 = _
      rw [load_eq (r := 0) rfl hfm2 (by decide)]
      exact hw16
    · exact wsP_of (fun q o hq => by
          have := pushesN_off hq
          rw [hkp o (by omega) (by omega)]
          exact hpu1 q o hq) (by rw [hkp 128 (by omega) (by omega)]; exact hret1)
  · have h := hc3.1
    try simp only at h
    have hn0 : nOf b m ≠ 0 := by have := eqz_false h; rwa [hM2] at this
    have hW3 : ∀ o, o + 8 ≤ 152 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wA.S2.mem 0 o 8).eval (EA m st2.data) :=
      fun o ho => hm3.word hwfA (r := 0) (sz := 152) (by rw [a2r]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem
        fun q => (F m).toNat + 48 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80 :=
      (frR hm3 hwfA a2ww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨h1, h2⟩
    have hk3 := hm3.kept hwfA
    have hkp : ∀ o, o + 8 ≤ 48 ∨ 80 ≤ o → o + 8 ≤ 136 →
        word st3.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => by
        rw [hf3.word fun j hj h => by rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega, hW2 o h2]
    have hkk : FmAdd.kAt st3.data.dmem (F m + BitVec.ofNat 64 32) = betaOf m := by
      rw [← hkk1]
      unfold FmAdd.kAt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add, show 32 + 8 = 40 from rfl,
        hkp 32 (by omega) (by omega), hkp 40 (by omega) (by omega)]
    have hI0 : Inv K b m 0 st3.data.dmem := inv0A hpre hp0 hn hF hadd hfr hk2
      (hf3.mono fun q h => ⟨by omega, by omega⟩) hk3 (by rw [hW3 48 (by decide), a248]; exact h14)
      (by rw [hW3 56 (by decide), a256]; rfl) (by rw [hW3 64 (by decide), a264]; rfl) hkk
    have kr3 : ∀ r ∈ [Reg64.r13], reg st3.data r = reg st2.data r := fun r hr => reg_all hm3 a2k hr
    have hx : (minS (.reg .r14) (.reg .r12)).eval (EA m st2.data) = BitVec.ofNat 64 (nOf b m) :=
      BitVec.eq_of_toNat_eq (by
        rw [show ((minS (.reg .r14) (.reg .r12)).eval (EA m st2.data)).toNat = nOf b m from hM2,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nOf; omega)])
    have hc24 : cptr m = word m.dmem (blkP m + BitVec.ofNat 64 24) := by
      show word m.dmem (blkP m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = _
      rw [← add_ofNat_add] <;> rfl
    have hws : WordsAt st3.data.dmem (F m) (wsP m) := wsP_of (fun q o hq => by
          have := pushesN_off hq
          rw [hkp o (by omega) (by omega)]
          exact hpu1 q o hq) (by rw [hkp 128 (by omega) (by omega)]; exact hret1)
    refine .done _ (.inl ⟨hpc3, by omega, (reg_of hm3 a2sp).trans (eval_ptr rfl 8), (reg_of hm3 a2bp).trans rfl, ?_,
      ?_, ?_, (reg_of hm3 a215).trans (eval_ptr rfl 48), (reg_of hm3 a2bx).trans (eval_ptr rfl 32), ?_,
      hm3.df.trans hdf, hI0⟩)
    · refine (reg_of hm3 a214).trans ?_
      show (EA m st2.data).load 1 24 8 = _
      rw [load_eq (r := 1) rfl hblm2 (by decide), hB2 24 (by decide), Nat.mul_zero, add_ofNat_zero, hc24]
    · refine (reg_of hm3 a212).trans ?_
      show BinOp.apply .shl .W64 ((minS (.reg .r14) (.reg .r12)).eval (EA m st2.data)) (BitVec.ofNat 64 4) = _
      rw [hx, shl4]
    · rw [kr3 _ (by simp)]; exact h13
    · intro p hp
      simp only [wsN, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · show word st3.data.dmem (F m + BitVec.ofNat 64 16) = blkP m
        rw [hkp 16 (by omega) (by omega), hW1 16 (by decide), e216]
        exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
      · show word st3.data.dmem (F m + BitVec.ofNat 64 24) = reg m .rdx
        rw [hkp 24 (by omega) (by omega), hW1 24 (by decide), e224]
        rfl
      · show word st3.data.dmem (F m + BitVec.ofNat 64 72) = outOf m
        rw [hW3 72 (by decide), a272]
        exact h15
      · exact hws p hp

/-- **The entry**. -/
theorem entryStep {k : Nat} : EntryOk K b k := by
  intro hp hc m hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hfn := fNw hpre
  unfold NoWrap at hfn
  have hlen := hpre.len
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 30)).toBitVec)
  have hm : Match (EE m (Host.addrOf (k + 30)).toBitVec) SE m := ee_match
  have hl : (EE m (Host.addrOf (k + 30)).toBitVec).load 1 32 8 = BitVec.ofNat 64 b.coords.length := ee_len hpre
  have hL : ((Sym.load 1 32 8).eval (EE m (Host.addrOf (k + 30)).toBitVec)).toNat = b.coords.length := by
    show ((EE m (Host.addrOf (k + 30)).toBitVec).load 1 32 8).toNat = _
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hM : ((Sym.ite (.cmp .ult .W64 (.load 1 32 8) (.reg .r8)) (.load 1 32 8) (.reg .r8)).eval
      (EE m (Host.addrOf (k + 30)).toBitVec)).toNat = nOf b m := by
    rw [ite_toNat, hL]
    rfl
  ok_split wE_ok with e0sp e0bp e0bx e015 e0si e0dx e0pu e032 e040 e048 e056 e064 e0ww e0r e2di e2si e2sp e2bp e2bx
    e212 e213 e214 e215 e2pu e216 e224 e232 e240 e2ww e2r
  walk_leaves hp wE hwf rfl hm [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    try simp only at h
    have hn : nOf b m = 0 := by have := eqz_true h; rwa [hM] at this
    have hW1 : ∀ o, o + 8 ≤ 152 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wE.S0.mem 0 o 8).eval (EE m (Host.addrOf (k + 30)).toBitVec) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 152) (by rw [e0r]; rfl) rfl ho
    have hf1 : SameOutside m.dmem st1.data.dmem
        fun q => (F m).toNat + 16 ≤ q.toNat ∧ q.toNat < (F m).toNat + 128 :=
      (frR hm1 hwf e0ww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨h1, h2⟩
    have hk1 := hm1.kept hwf
    have hkk : FmAdd.kAt st1.data.dmem (F m + BitVec.ofNat 64 32) = betaOf m := by
      unfold FmAdd.kAt betaOf
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add, show 32 + 8 = 40 from rfl,
        hW1 32 (by decide), hW1 40 (by decide), e032, e040]
      show pair ((EE m _).load 0 136 8) (reg m .r9) = _
      rw [ee_load0 hpre (by decide), f136]
    have hret : word st1.data.dmem (F m + BitVec.ofNat 64 128) = word m.dmem (rspOf m) := by
      rw [hf1.word fun j hj h => by rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega, f128]
    refine .done _ (.inr ⟨hpc1, (reg_of hm1 e0sp).trans (eval_ptr rfl 8), ?_, ?_, reg_of hm1 e015,
      reg_all hm1 e0dx (q := .rdx) (by simp), (reg_of hm1 e0si).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      wsP_of (pushes_at hW1 (fun q => rfl) e0pu) hret, hm1.df, ?_⟩)
    · rw [hn, accN_zero]; unfold betaOf; rw [FmAdd.lo_pair']; exact reg_of hm1 e0bp
    · rw [hn, accN_zero]; unfold betaOf; rw [FmAdd.hi_pair']
      refine (reg_of hm1 e0bx).trans ?_
      show (EE m _).load 0 136 8 = _
      rw [ee_load0 hpre (by decide), f136]
    · rw [hn]
      exact inv0Z hpre (hf1.mono fun q h => ⟨by omega, h.2⟩) hk1 (by rw [hW1 48 (by decide), e048]; rfl)
        (by rw [hW1 64 (by decide), e064]; rfl) hkk
  · have h1 := hc1.1
    have h2 := hc1.2.1
    try simp only at h1 h2
    have e1 := eqz_false h1
    have e2 := eqz_true h2
    rw [hM] at e1
    rw [hL] at e2
    exfalso
    unfold nOf at e1
    omega
  · have h := hc1.1
    try simp only at h
    have hn : b.coords.length ≠ 0 := by have := eqz_false h; rwa [hL] at this
    exact allocStep hp hc hpre hn hm1 hpc1
  · exfalso
    have h := hc1.1
    try simp only at h
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at h
    rw [hl] at h
    obtain ⟨h1, h2⟩ := h
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h2 (by rw [show b.coords.length = 230584300921369395 by omega])

end

end X86.Pilot.FmNew
