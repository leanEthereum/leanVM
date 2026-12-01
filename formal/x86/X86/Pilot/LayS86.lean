module

public import X86.Pilot.LayTw

/-!
# `AdditiveNttF64::layers`: a pair's push

From 86: `pairs.push((j, half, t))` below the capacity (`grow_one` excluded by `push_lt`), to the next candidate
(`s86`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem pij_succ (m : MachineData) {i j : Nat} (hb : j &&& hf (gOf m) i = 0) :
    pij m i (j + 1) = pij m i j ++ [pr (tw m) (gOf m) (layOf m) (idxOf m) i j] := by
  unfold pij
  simp only [pairsI, hb, ↓reduceIte, List.append_assoc]

theorem pij_skip (m : MachineData) {i j : Nat} (hb : j &&& hf (gOf m) i ≠ 0) : pij m i (j + 1) = pij m i j := by
  unfold pij
  simp only [pairsI, hb, ↓reduceIte, List.append_nil]

theorem maxS_le [Labels] {E : Env} {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) (h1 : E.load 0 88 8 = BitVec.ofNat 64 a)
    (h2 : E.regs .r15 = BitVec.ofNat 64 b) : (maxS (.load 0 88 8) (.reg .r15)).eval E = BitVec.ofNat 64 a := by
  simp only [maxS, Sym.eval, SBool.eval, h1, h2, ultN, eqN, lt64 ha, lt64 (show b < 2 ^ 64 by omega)]
  by_cases hab : b = a
  · subst hab
    simp
  · simp [show ¬a < b by omega, show ¬a = b by omega]

theorem in_mapped {d : DataMem} {a x : BitVec 64} {n : Nat} (hm : Mapped d a n) (hx : InRange a n x) :
    (d.get? x).isSome := by
  have h1 := hm _ hx
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h1

section
variable [AllocModel] [XHostV]

/-- What the push writes: the length's two words, the entry. -/
def Xp (m : MachineData) (pb : BitVec 64) (len : Nat) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 8) 8 q ∨ InRange (B m + BitVec.ofNat 64 80) 8 q ∨
    InRange (pb + BitVec.ofNat 64 (24 * len)) 24 q

theorem Xp_cases {m : MachineData} {d : DataMem} {pb : BitVec 64} {len : Nat} (h : Pre m)
    (hF : Fresh m.dmem d pb (24 * capOf m)) (hlen : len < capOf m) {q : BitVec 64} (hx : Xp m pb len q) :
    InRange (W m) (stack + 192) q ∨ InRange pb (24 * capOf m) q := by
  rcases hx with hx | hx | hx
  · exact .inl (inW h (lo := 8) (hi := 16) (by decide) (by decide) hx)
  · exact .inl (inW h (lo := 80) (hi := 88) (by decide) (by decide) hx)
  · exact .inr (InRange.widen hx (by omega) hF.1 (by omega))

/-- A frame word misses the push. -/
theorem notXp {m : MachineData} {d : DataMem} {pb : BitVec 64} {len : Nat} (h : Pre m)
    (hF : Fresh m.dmem d pb (24 * capOf m)) (hlen : len < capOf m) {o i : Nat} (ho : o ∈ memOffs) (hi : i < 8) :
    ¬Xp m pb len (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨fM, fN, -, -, -, -⟩ := h.frame
  have hmo : o + 8 ≤ 168 := by simp only [memOffs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  rintro (hx | hx | hx)
  · exact words_off fN (by decide : wordsOff (memOffs.map fun o => (o, (0 : BitVec 64))) 168 8 8 = true)
      (by decide) (o, 0) (List.mem_map.mpr ⟨o, ho, rfl⟩) i hi hx
  · exact words_off fN (by decide : wordsOff (memOffs.map fun o => (o, (0 : BitVec 64))) 168 80 8 = true)
      (by decide) (o, 0) (List.mem_map.mpr ⟨o, ho, rfl⟩) i hi hx
  · refine fresh_out' hF ?_ (InRange.widen hx (by omega) hF.1 (by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fM (o + i) (by omega)

/-- **`Mem` through the push.** -/
theorem Mem.push {m d d' : MachineData} {pb : BitVec 64} {len : Nat} (h : Pre m) (hM : Mem m pb d)
    (hg : gOf m ≠ 0) (hlen : len < capOf m) (hf : SameOutside d.dmem d'.dmem (Xp m pb len))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Mem m pb d' := by
  obtain ⟨-, hF, -, -⟩ := hM.blk.nz hg
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    rcases Xp_cases h hF hlen hx with hx | hx
    · exact not_inRange_of_apart (h.stk.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw
        (h.stk.wNw.mono (by omega)) hi hx
    · exact not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi hx
  exact ⟨hM.blk.congr hl hk, (hM.f.trans hf).mono fun q hq => hq.elim id fun hx =>
      (Xp_cases h hF hlen hx).elim (fun hx => .inr (.inr (.inl hx))) fun hx => .inr (.inr (.inr (fresh_none' hF hx))),
    hM.cf.keep hf (fun p hp i hi => notXp h hF hlen (ws_mem hp) hi) hdf hk,
    hM.vec.keep hf fun p hp i hi => notXp h hF hlen (vec_mem hp) hi⟩

theorem pf_push {m : MachineData} {d d' : DataMem} {pb : BitVec 64} {len : Nat} (h : Pre m) {d1 : DataMem}
    (hF : Fresh m.dmem d1 pb (24 * capOf m)) (hlen : len < capOf m) (hp : SameOutside m.dmem d (Fr m))
    (hf : SameOutside d d' (Xp m pb len)) : SameOutside m.dmem d' (Fr m) :=
  (hp.trans hf).mono fun _ hq => hq.elim id fun hx =>
    (Xp_cases h hF hlen hx).elim (fun hx => .inr (.inl hx)) fun hx => .inr (.inr (fresh_none' hF hx))

/-- **The pairs through the push**, the new entry `x`. -/
theorem VecAt.push {m d d' : MachineData} {pb : BitVec 64} {ps : List Pair} (h : Pre m) (hb : VBlk m pb d)
    (hg : gOf m ≠ 0) (hv : VecAt d.dmem pb ps) (hlen : ps.length < capOf m)
    (hf : SameOutside d.dmem d'.dmem (Xp m pb ps.length)) {x : Pair}
    (h0 : word d'.dmem (pb + BitVec.ofNat 64 (24 * ps.length)) = BitVec.ofNat 64 x.1)
    (h8 : word d'.dmem (pb + BitVec.ofNat 64 (24 * ps.length) + BitVec.ofNat 64 8) = BitVec.ofNat 64 x.2.1)
    (h16 : word d'.dmem (pb + BitVec.ofNat 64 (24 * ps.length) + BitVec.ofNat 64 16) = x.2.2) :
    VecAt d'.dmem pb (ps ++ [x]) := by
  obtain ⟨-, hF, -, -⟩ := hb.nz hg
  obtain ⟨fM, -, -, -, -, -⟩ := h.frame
  have pN := hF.1
  unfold NoWrap at pN
  intro q hq
  rw [List.length_append, List.length_singleton] at hq
  rcases Nat.lt_or_ge q ps.length with hq' | hq'
  · have key : ∀ o, o + 8 ≤ 24 → word d'.dmem (pb + BitVec.ofNat 64 (24 * q + o)) =
        word d.dmem (pb + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hf.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hn : 24 * q + o + i < 24 * capOf m := by omega
      have hnone := hF.2.1 _ hn
      rcases hx with hx | hx | hx
      · have := in_mapped (fM.shift (o := 8) (n' := 8) (by decide)) hx
        rw [hnone] at this
        exact absurd this (by decide)
      · have := in_mapped (fM.shift (o := 80) (n' := 8) (by decide)) hx
        rw [hnone] at this
        exact absurd this (by decide)
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
        omega
    have k0 := key 0 (by decide)
    rw [Nat.add_zero] at k0
    obtain ⟨e0, e1, e2⟩ := hv q hq'
    rw [List.getElem_append_left hq']
    exact ⟨k0.trans e0, (key 8 (by decide)).trans e1, (key 16 (by decide)).trans e2⟩
  · have e : q = ps.length := by omega
    subst e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h8 h16
    rw [List.getElem_concat_length]
    · exact ⟨h0, h8, h16⟩
    · rfl

/-- A frame word outside the length's words misses the push. -/
theorem notXp' {m : MachineData} {d : DataMem} {pb : BitVec 64} {len : Nat} (h : Pre m)
    (hF : Fresh m.dmem d pb (24 * capOf m)) (hlen : len < capOf m) {o i : Nat} (ho : o + 8 ≤ 168)
    (h8 : o + 8 ≤ 8 ∨ 16 ≤ o) (h80 : o + 8 ≤ 80 ∨ 88 ≤ o) (hi : i < 8) :
    ¬Xp m pb len (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨fM, fN, -, -, -, -⟩ := h.frame
  have fN' := fN
  unfold NoWrap at fN'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have eo : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
  rintro (hx | hx | hx)
  · rw [inRange_iff (fN.shift (o := 8) (by decide) (by decide)), toNat_add_ofNat _ _ (by omega), eo] at hx
    omega
  · rw [inRange_iff (fN.shift (o := 80) (by decide) (by decide)), toNat_add_ofNat _ _ (by omega), eo] at hx
    omega
  · exact fresh_out' hF (fM (o + i) (by omega)) (InRange.widen hx (by omega) hF.1 (by omega))

/-- **A pair's push**: 86 to the next candidate. -/
theorem s86 {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {pb : BitVec 64} {i j : Nat}
    {st : MachineState} (hA : At86 k m pb i j st) : Eventually (stepX) (At72 k m pb i (j + 1)) st := by
  have hi := hA.lt
  have hj := hA.jlt
  have hg32 := h.g32
  have hcap := cap_lt hg32
  have hg : gOf m ≠ 0 := by omega
  have hpush : (pij m i j).length < capOf m := push_lt (tw m) hi hj
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hg
  have hk := hA.mem.cf.kept
  obtain ⟨fM, fN, -, -, -, -⟩ := h.frame
  have pN := hF.1
  have fN' := fN
  unfold NoWrap at pN fN'
  have e1 : (pb + BitVec.ofNat 64 (24 * (pij m i j).length)).toNat = pb.toNat + 24 * (pij m i j).length :=
    toNat_add_ofNat _ _ (by omega)
  have aBF : Apart pb (24 * capOf m) (B m) 168 := AllocZeroed.fresh_apart hF (by omega) fM (by decide) fN
  unfold Apart at aBF
  let E := Env.ofMachine st.data [(B m, 168), (pb + BitVec.ofNat 64 (24 * (pij m i j).length), 24)] (fun _ => 0)
    (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨hF.2.2.1.shift (by omega), hF.1.shift (by omega) (by omega)⟩]
      [e1, aBF, hpush, pN, fN'] using [E]
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l8 : E.load 0 8 8 = BitVec.ofNat 64 (pij m i j).length :=
    (hl 8 (by decide)).trans (hA.wds (8, BitVec.ofNat 64 (pij m i j).length) (.head _))
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (2 ^ gOf m) :=
    (hl 88 (by decide)).trans (hA.wds (88, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (capOf m) := (hl 64 (by decide)).trans (vec64 hA.mem.vec)
  have rsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.rsp
  have r12 : st.data.regs.get64 .r12 = pb := hA.r12
  have hm : Match E S86 st.data := by
    match_with using [S86] [rsp] []
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (E.load 0 8 8) (BinOp.apply .mul .W64 (E.load 0 8 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := pb + BitVec.ofNat 64 (24 * (pij m i j).length)) (n := 24) rfl, BitVec.ofInt_ofNat,
      BitVec.add_zero, r12, l8, mulN, addN, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  ok_split w86_ok with s0sp s0kp s0ax s0cx s0dx s0si s0di s0r8 s0w80 s0w8 s0e16 s0e8 s0e0 s0ww s0rg
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at s0kp
  obtain ⟨kbx, kbp, k12, k13, k14, k15⟩ := s0kp
  walk_open hp w86 hwf hA.pc hm [l8, l64] [hpush, hcap] as st1 hm1 hc1 hpc1
  have hX : SameOutside st.data.dmem st1.data.dmem (Xp m pb (pij m i j).length) :=
    (hm1.sameOutside_within hwf s0ww).mono fun a ⟨p, hp', b, sz, hb, h1', h2'⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1' h2'
        refine .inl ?_
        rw [inRange_iff (fN.shift (o := 8) (by decide) (by decide)), toNat_add_ofNat _ _ (by omega)]
        omega
      · simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1' h2'
        refine .inr (.inl ?_)
        rw [inRange_iff (fN.shift (o := 80) (by decide) (by decide)), toNat_add_ofNat _ _ (by omega)]
        omega
      · simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1' h2'
        refine .inr (.inr ?_)
        rw [inRange_iff (by rw [e1]; omega)]
        omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hd0 : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w86.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (by rw [s0rg]; rfl) rfl ho
  have hd1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (pb + BitVec.ofNat 64 (24 * (pij m i j).length) +
      BitVec.ofNat 64 o) = (loadSym w86.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 24) (o := o) (by rw [s0rg]; rfl) rfl ho
  have hkw : ∀ o, o + 8 ≤ 168 → (o + 8 ≤ 8 ∨ 16 ≤ o) → (o + 8 ≤ 80 ∨ 88 ≤ o) →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho a b => hX.word fun i hi => notXp' h hF hpush ho a b hi
  have hlen1 : (pij m i (j + 1)).length = (pij m i j).length + 1 := by
    rw [pij_succ m hA.hb, List.length_append, List.length_singleton]
  have hvs : VecAt st1.data.dmem pb (pij m i (j + 1)) := by
    rw [pij_succ m hA.hb]
    refine VecAt.push h hA.mem.blk hg hA.vs hpush hX ?_ ?_ ?_
    · rw [← add_ofNat_zero (pb + _), hd1 0 (by decide), s0e0]
      exact hA.rbx
    · rw [hd1 8 (by decide), s0e8]
      exact hA.r13
    · rw [hd1 16 (by decide), s0e16]
      exact hA.rax
  have h2g : 2 ^ gOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  refine .done _ ⟨hpc1, hi, by omega, (reg_of hm1 s0sp).trans (eval_ptr rfl 8),
    (reg_of hm1 s0ax).trans (maxS_le (a := 2 ^ gOf m) (b := j + 1) (by omega) (by omega) l88 hA.r15),
    (reg_of hm1 s0cx).trans l88, (reg_of hm1 kbp).trans hA.rbp,
    (reg_of hm1 s0r8).trans ((hl 48 (by decide)).trans hA.w48), (reg_of hm1 k13).trans hA.r13,
    (reg_of hm1 s0si).trans ((hl 40 (by decide)).trans hA.w40),
    (reg_of hm1 s0di).trans ((hl 32 (by decide)).trans hA.w32), (reg_of hm1 k15).trans hA.r15,
    (reg_of hm1 k12).trans hA.r12, (reg_of hm1 k14).trans hA.r14,
    (reg_of hm1 s0dx).trans ((hl 56 (by decide)).trans (vec56 hA.mem.vec)), ?_, pf_push h hF hpush hA.pf hX,
    Mem.push h hA.mem hg hpush hX hk1 hm1.df, hvs⟩
  intro q hq
  rw [hlen1] at hq
  simp only [pw, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hd0 8 (by decide), s0w8]
    show BinOp.apply .add .W64 (E.load 0 8 8) (BitVec.ofNat 64 1) = _
    rw [l8, addN]
  · rw [hkw 16 (by decide) (by decide) (by decide)]
    exact hA.wds (16, _) (.tail _ (.head _))
  · rw [hkw 24 (by decide) (by decide) (by decide)]
    exact hA.wds (24, _) (.tail _ (.tail _ (.head _)))
  · rw [hd0 80 (by decide), s0w80]
    show BinOp.apply .add .W64 (E.load 0 8 8) (BitVec.ofNat 64 1) = _
    rw [l8, addN]
  · rw [hkw 88 (by decide) (by decide) (by decide)]
    exact hA.wds (88, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [hkw 96 (by decide) (by decide) (by decide)]
    exact hA.wds (96, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

end

end

end X86.Pilot.Lay
