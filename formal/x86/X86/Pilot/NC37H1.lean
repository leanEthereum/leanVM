module

public import X86.Pilot.NC37HDefs

/-!
# `induce_basis`' tables task: `high`'s block

`w152b` back from the second `tensor`: its length below `2^59` (the layout check refuted) and nonzero (the empty arm
refuted); the second tensor's pointer and capacity and `what`'s length into the frame; `__rust_alloc(16 nH, 8)`
(`toC167`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

theorem shr59 {n : Nat} (h : n < 2 ^ 59) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 59) = BitVec.ofNat 64 0 := by
  have hu : ∀ (x : BitVec 64) (k : Nat), x.ushiftRight k = x >>> k := fun _ _ => rfl
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 59) = 59 from rfl, hu]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.zero_mod]
  rw [Nat.mod_eq_of_lt (by omega_only [h])]
  exact Nat.div_eq_of_lt h

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem shl4N (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  rw [NC37Lanes.shl4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 4 = 16 from rfl, Nat.mod_mul_mod, Nat.mul_comm]

theorem vals_of {d d' : DataMem} {q : BitVec 64} {n L : Nat}
    (h : ∀ o, o + 8 ≤ n → word d' (q + BitVec.ofNat 64 o) = word d (q + BitVec.ofNat 64 o)) (hL : 8 * L ≤ n) :
    vals d' q L = vals d q L :=
  vals_keep fun j hj => h (8 * j) (by
    have : 8 * (j + 1) ≤ 8 * L := Nat.mul_le_mul_left _ hj
    omega)

section
variable [XHostV] [AllocModel]

theorem nH_lt {m : MachineData} (hpre : Pre m) : nH m < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hpre.h59

/-- The query's blocks and their words through a callee writing bytes that were no data memory, the registry and
its window. -/
theorem fb_call {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {d d' : DataMem}
    (hfb : FB m i bl d) (hie : i ≤ eOf m) (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) (hkd : Kept d d')
    (hl : ∀ x ∈ bl, live d' x.1 = live d x.1) :
    FB m i bl d' ∧ ∀ y ∈ bl, ∀ o, o + 8 ≤ y.2 → word d' (y.1 + BitVec.ofNat 64 o) = word d (y.1 + BitVec.ofNat 64 o) :=
  ⟨hfb.gen hpre hie hk hf (fun a h => wr_callee hpre hk (hX a h)) (fun x hx => (hfb.blk x hx).map.of_kept hkd) hl,
    fun _ hy _ ho => hfb.word hf hy (fun _ ha hx => hfb.call_not hpre hy ha (hX _ hx)) ho⟩

/-- **`high`'s block**: from the second `tensor`'s return to `__rust_alloc`'s. -/
theorem toC167 {k : Nat} (hp : Placed code k)
    (hal : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {c2 : Nat} {p2 : BitVec 64} (st : MachineState)
    (hA : A152 k m i p cL pL c2 p2 st) : Eventually (stepX) (C167 k m i p cL pL c2 p2) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hA.q
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hn59 := nH_lt hpre
  have hn1 := nH_pos m
  have hm64 := hpre.mu64
  obtain ⟨hwf, hm, hld⟩ := e0 hpre hq (Host.addrOf (k + 167)).toBitVec
  have htw : WordsAt st.data.dmem (B m) (tb152 m i cL pL c2 p2) := hq.tw
  have l64 : (E0 m st.data (Host.addrOf (k + 167)).toBitVec).load 0 64 8 = BitVec.ofNat 64 (nH m) :=
    (hld 64 (by decide)).trans (htw (64, BitVec.ofNat 64 (nH m)) (by simp [tb152, vecT]))
  have l56 : (E0 m st.data (Host.addrOf (k + 167)).toBitVec).load 0 56 8 = p2 :=
    (hld 56 (by decide)).trans (htw (56, p2) (by simp [tb152, vecT]))
  have l48 : (E0 m st.data (Host.addrOf (k + 167)).toBitVec).load 0 48 8 = BitVec.ofNat 64 c2 :=
    (hld 48 (by decide)).trans (htw (48, BitVec.ofNat 64 c2) (by simp [tb152, vecT]))
  refine walk_then hp w152b hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w152b_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_not, ev_cmp, ev_bin, ev_load, ev_lit, ev_lit, l64, shr59 hn59] at c
    exact absurd c (by decide)
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_cmp, ev_bin, ev_load, l64, and_self64, ev_lit, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show nH m < 2 ^ 64 by omega_only [hn59])] at c
    simp only [decide_eq_true_eq] at c
    omega
  have hm1 : Match (E0 m st.data (Host.addrOf (k + 167)).toBitVec) w152b.S2 st1.data := hl.1
  have hpc1 := hl.2.2
  obtain ⟨hbs1, hfb1, htw1, hbw1, -, hk1⟩ := qs_frame hpre hq rfl hm1 hwf o12 (by decide)
    (by simp [wordsAvoid, ws]) htw (by simp [wordsAvoid, tb152, vecT])
  have hW : ∀ o, o + 8 ≤ 384 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w152b.S2.mem 0 o 8).eval (E0 m st.data (Host.addrOf (k + 167)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 384) (by rw [o13]; rfl) rfl ho
  have htw1' : WordsAt st1.data.dmem (B m) (tb167 m i cL pL c2 p2) := by
    intro q hq'
    simp only [tb167, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with ((rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl
    · exact htw1 _ (by simp [tb152])
    · exact htw1 _ (by simp [tb152])
    · exact htw1 _ (by simp [tb152, vecT])
    · exact htw1 _ (by simp [tb152, vecT])
    · exact htw1 _ (by simp [tb152, vecT])
    · rw [hW 128 (by decide), o9]; exact l56
    · rw [hW 144 (by decide), o11]; exact l48
    · rw [hW 152 (by decide), o10]; exact hA.r15
  have hcf1 := hbs1.cf
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ o4).trans (eval_ptr rfl 8)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 8 := hm1.regs .rsi _ o2
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (16 * nH m) := by
    refine (hm1.regs .rdi _ o3).trans ?_
    rw [ev_bin, ev_load, ev_lit, l64, shl4N]
  have hdf1 : st1.data.df = false := hcf1.df.trans hpre.stk.df
  have hP := preAlloc hpre hcf1.kept hsp1 hdf1 hsi1
  have hsz : RustAlloc.sizeOf st1.data = nH m * 16 := by
    unfold RustAlloc.sizeOf
    rw [hdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hn59]), Nat.mul_comm]
  refine CallFrame.step hcf1 hpc1 hal hP (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
    InRange (RustAlloc.W st1.data) (stack + 32) q) (fun d' hq => ?_) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine ⟨hfr.mono fun q h => ?_, hsv⟩
    rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := in_rep h
      exact .inl (hF.2.1 j hj)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · have hpl := ws_le p hp
    have hin := fb_in hpre (p := p.1) (j := j) (by omega)
    obtain ⟨fm1, fn1⟩ := frame_ok hpre hcf1.kept
    rcases hx with h | h | h
    · have := mapped_at fm1 hin
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both (apartRG hpre) fn1 base_nw hin h
    · have e := allocW_nat hpre hsp1
      have e2 : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
      rw [inRange_iff (show NoWrap (RustAlloc.W st1.data) (stack + 32) by
        unfold NoWrap; rw [e]; omega_only [g0, g3]), e, e2, g2] at h
      omega_only [h, g0, hpl.1]
  have hpos : 0 < RustAlloc.sizeOf st1.data := by rw [hsz]; omega
  obtain ⟨hbs2, hblk, hbk, hap⟩ := afterAlloc hpre hbs1 (Nat.le_of_lt hie) hsp1 hcf2 hq2 hpos
  rw [hsz] at hblk hap
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq2
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  have hX : ∀ a, (InRange (reg st2.data .rax) (RustAlloc.sizeOf st1.data) a ∨ InRange base size a ∨
      InRange (RustAlloc.W st1.data) (stack + 32) a) →
      st1.data.dmem.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a := fun a h => by
    rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := in_rep h
      exact .inl (hF.2.1 j hj)
    · exact .inr (.inl h)
    · exact .inr (.inr (allocW hpre hsp1 h))
  have hkd : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hkm1 := hcf1.kept
  obtain ⟨hfb2, hbw2⟩ := fb_call hpre hfb1 (Nat.le_of_lt hie) hkm1 hfr hX hkd fun x hx => hadd.2 _ (fresh_ne hF hpos
    (by have := (hfb1.blk x hx).map 0 (hfb1.pos x hx); rwa [BitVec.add_zero] at this))
  have htw2 : WordsAt st2.data.dmem (B m) (tb167 m i cL pL c2 p2) :=
    tw_call hpre hkm1 htw1' (fun q hq' => by
      simp only [tb167, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with ((rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega,
        by dsimp only; omega⟩) hfr (Y := fun _ => False)
      (fun a h => (hX a h).elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h))) fun _ _ _ _ h => h
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs2
  have hb3 : ∀ y ∈ bl3 m p cL pL c2 p2, ∀ o, o + 8 ≤ y.2 →
      word st2.data.dmem (y.1 + BitVec.ofNat 64 o) = word st.data.dmem (y.1 + BitVec.ofNat 64 o) :=
    fun y hy o ho => (hbw2 y hy o ho).trans (hbw1 y hy o ho)
  refine ⟨hpc2, ⟨hq.si, hie, hbs2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl,
      (hcs .r12 rfl).trans ((hm1.regs .r12 _ o5).trans (eval_ptr rfl 288)),
      hfb2.snoc hblk (by omega) (fun x hx => hap (hfb1.blk x hx).map (hfb1.blk x hx).nw (hfb1.pos x hx))
        (fun i' h1 h2 x hx => ?_), htw2⟩,
    (hcs .r13 rfl).trans ((hm1.regs .r13 _ o6).trans l56), (hcs .r14 rfl).trans ((hm1.regs .r14 _ o7).trans l64),
    (hcs .rbp rfl).trans ((hm1.regs .rbp (.reg .rbp) (keeps_reg o1 (by simp))).trans hA.rbp),
    ⟨hA.c63, hA.le, ?_, hA.c63', hA.le2, ?_⟩⟩
  · rw [hbk i' h1 h2] at hx
    obtain ⟨-, hB, hp0⟩ := bk_base hbs1.done h1 h2 hx
    exact hap hB.map hB.nw hp0
  · rw [vals_of (hb3 (pL, cL * 8) (by simp [bl3])) (by have := hA.le; dsimp only; omega)]
    exact hA.lv
  · rw [vals_of (hb3 (p2, c2 * 8) (by simp [bl3])) (by have := hA.le2; dsimp only; omega)]
    exact hA.hv

end

end

end X86.Pilot.NC37Model
