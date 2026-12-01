module

public import X86.Pilot.HashManyTail3
public import X86.Spec.Bytes

/-!
# Pilot: `hash_many_from_state_uninit`, a partial word's copy

Input `4 g + l`'s last partial word: its slot zeroed, `memcpy` of its `len % 8` bytes into it (`tstep`); the word read
back is `pw` (`pw_of_copy`). Words kept through the walk (`keepG`, from `frR`) and through the copy (`keepC`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

/-- A frame word kept through a walk whose decided writes miss it. -/
theorem keepG {m : MachineData} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2)
    {o : Nat} (hg : (G m).toNat + o + 8 ≤ 2 ^ 64)
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)) = true) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  X86.Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p h => by
    have := X86.Cfg.outLim hl h
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- A frame word kept through a partial word's `memcpy`. -/
theorem keepC {m : MachineData} {d d' : DataMem}
    (hf : SameOutside d d' fun p =>
      InRange (G m + BitVec.ofNat 64 1136) 8 p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p)
    (hg : (G m).toNat + 2944 ≤ 2 ^ 64) {o : Nat} (ho : o + 8 ≤ 2944) (h1 : o + 8 ≤ 976 ∨ 1016 ≤ o)
    (h2 : o + 8 ≤ 1136 ∨ 1144 ≤ o) : word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  hf.word fun t ht hin => by
    rw [← add_ofNat_add] at hin
    rcases hin with h | h <;>
      (rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h; omega)

/-- The partial word read back: its first `len % 8` bytes copied from the input, the rest zero. -/
theorem pw_of_copy {m : MachineData} {i : Nat} {d1 d2 : DataMem} {a : BitVec 64}
    (hd1 : ∀ t < ptOf m, d1.get? (inp m i + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + t)) =
      m.dmem.get? (inp m i + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + t)))
    (hb : bytesOf d2 a (ptOf m) = bytesOf d1 (inp m i + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m)) (ptOf m))
    (hz : ∀ t, ptOf m ≤ t → t < 8 → (d2.get? (a + BitVec.ofNat 64 t)).getD 0 = 0) (hm2 : Mapped d2 a 8) :
    word d2 a = pw m i := by
  rw [word_eq hm2]
  unfold pw
  congr 2
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  by_cases h : t < ptOf m
  · simp only [h, ↓reduceIte]
    have e := congrArg (fun l => l[t]?) hb
    simp only [bytesOf, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at e
    rw [e, ← add_ofNat_add, hd1 t h]
    unfold msgAt
    rw [show 136 * (lenOf m / 136) + (8 * wOf m + t) = 136 * nbOf m + 8 * wOf m + t by unfold nbOf; omega]
  · simp only [h, ↓reduceIte]
    exact hz t (by omega) ht

section
variable [XHostV]

/-- The partial word's source, input `4 g + l` past its whole words. -/
theorem src_eq {m : MachineData} (hpre : Pre m) {g l : Nat} (hlt : 4 * g + 4 ≤ nOf m) (hl : l < 4) :
    BinOp.apply .add .W64 (inp m (4 * g)) (BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + l * lenOf m)) =
      inp m (4 * g + l) + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m) := by
  have P := pn hpre
  have d1 := P.d1
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [P.dl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have hll : l * lenOf m ≤ 3 * lenOf m := Nat.mul_le_mul_right _ (by omega)
  have hw : 136 * nbOf m + 8 * wOf m ≤ lenOf m := by unfold nbOf wOf; omega
  have e1 := inp_nat hpre (i := 4 * g) (by omega)
  have e2 := inpo_nat hpre (i := 4 * g + l) (o := 136 * nbOf m + 8 * wOf m) (by omega) hw
  rw [Nat.mul_assoc] at e1
  rw [Nat.add_mul, Nat.mul_assoc] at e2
  apply BitVec.eq_of_toNat_eq
  rw [e2]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, e1, BitVec.toNat_ofNat]
  omega

/-- **A partial word's copy**: input `4 g + l`'s partial word into the zeroed slot at 112. -/
theorem tstep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g l : Nat} (st : MachineState) (hT : T160 k m g l st) :
    Eventually (stepX) (U177 k m g l) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hT.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hlt := hgc.lt
  have hl := hT.ll
  have hpp := hT.pp
  have d1 := P.d1
  have dT := P.dT
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [P.dl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have hll : (l + 1) * lenOf m ≤ 4 * lenOf m := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hll
  have hlen : lenOf m = 136 * nbOf m + 8 * wOf m + ptOf m := by unfold nbOf wOf ptOf; omega
  have hptl : ptOf m < 8 := by unfold ptOf; omega
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 177)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG2 ho).trans (hgc.cc.word_at h)
  have hr15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + l * lenOf m) := hT.r15
  have hr13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (4 * lenOf m) := hgc.r13
  have hr12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hgc.r12.trans (toN _)
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - l * lenOf m) :=
    hT.r14
  have hrcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (ptOf m) := hT.rcx
  have hZ : (Sym.bin .sub .W64 (.reg .r14) (.reg .r12)).eval E =
      BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - l * lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hr14, hr12, bvSub (by omega)]
  refine walk_then hp wT hwf (by walk_ret) hT.pc hm
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hr15 hr13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hrcx hZ (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split wT_2 with hdi hsi hdx hsp h14 h15 hkp h48 h16 h136 hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2112) := frameW hm1 hwf hww (by decide)
  have hfr := X86.Cfg.frR hm1 hwf hww (r := 0) (m := st1.data) rfl (by decide)
  have hW1 : ∀ o, o + 8 ≤ 2112 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wT.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
  have hcf1 := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc21 := hT.c2.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1136 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1136)
  have h64 : E.load 0 1064 8 = inp m (4 * g) := hcs _ _ (by simp [cs, gw]) (by decide)
  have hs : Memcpy.src st1.data = inp m (4 * g + l) + BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m) := by
    refine (hm1.regs .rsi _ hsi).trans ?_
    show BinOp.apply .add .W64 (E.load 0 1064 8) ((Sym.reg .r15).eval E) = _
    rw [h64, hr15]
    exact src_eq hpre hlt hl
  have hn : Memcpy.len st1.data = ptOf m := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
    show (E.load 0 1048 8).toNat = _
    rw [hcs 1048 (BitVec.ofNat 64 (ptOf m)) (by simp [cs, gw]) (by decide), BitVec.toNat_ofNat]
    omega
  have hz : Memcpy.zone st1.data = G m + BitVec.ofNat 64 976 := zoneG hsp1
  have hw8 : 136 * nbOf m + 8 * wOf m + ptOf m ≤ lenOf m := by omega
  have eS := inpo_nat hpre (i := 4 * g + l) (o := 136 * nbOf m + 8 * wOf m) (by omega) (by omega)
  rw [Nat.add_mul, Nat.mul_assoc] at eS
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd, hs, hn, hz]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact (mapIn hpre (hk.trans hk1) (i := 4 * g + l) (by omega) hw8).1
    · exact (mapIn hpre (hk.trans hk1) (i := 4 * g + l) (by omega) hw8).2
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), eS]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    · unfold Apart; rw [eS, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hm1.df]; exact hgc.cf.df.trans hpre.df
  refine CallFrame.step hcf1 hpc1 hmc hP
    (X := fun p => InRange (G m + BitVec.ofNat 64 1136) (ptOf m) p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p)
    (fun d' hq => by obtain ⟨-, -, hf, hsv⟩ := hq; rw [hd, hn, hz] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hb, -, hf2, hsv2⟩ := hq
  rw [hd, hs, hn] at hb
  rw [hd, hn, hz] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem
      (fun p => InRange (G m + BitVec.ofNat 64 1136) 8 p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p) :=
    hf2.mono fun p h => h.elim (fun h => .inl (by
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h ⊢
      omega)) .inr
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st1.data.regs.get64 q :=
    fun q hq => hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hgk : (G m).toNat + 2944 ≤ 2 ^ 64 := by omega
  have hww' : ∀ o, o + 8 ≤ 2944 → (o + 8 ≤ 976 ∨ 1016 ≤ o) → (o + 8 ≤ 1136 ∨ 1144 ≤ o) →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => keepC hf2' hgk ho h1 h2
  have hfrG : ∀ p, (fun p => InRange (G m) 2112 p ∨ InRange (G m + BitVec.ofNat 64 1136) 8 p ∨
      InRange (G m + BitVec.ofNat 64 976) 40 p) p → InRange (T m) 3024 p := by
    rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by decide) h
    · exact gT hpre (by decide) h
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2' (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) ((hreg .rbp (by simp)).trans (hkq .rbp (by simp)))
    ((hreg .r12 (by simp)).trans (hkq .r12 (by simp))) ((hreg .r13 (by simp)).trans (hkq .r13 (by simp)))
    ((hreg .rbx (by simp)).trans (hkq .rbx (by simp))) (hf1.trans hf2') hfrG,
    hc21.call hsv2 hf2' (words_off2 hnG (by omega) (by omega) rfl rfl), hl, hpp,
    (hreg .r15 (by simp)).trans ((hm1.regs .r15 _ h15).trans ?_),
    (hreg .r14 (by simp)).trans ((hm1.regs .r14 _ h14).trans ?_), ?_,
    (hww' 1072 (by decide) (by decide) (by decide)).trans ((hW1 1072 (by decide)).trans ?_),
    (hww' 1040 (by decide) (by decide) (by decide)).trans ((hW1 1040 (by decide)).trans ?_),
    ⟨?_, fun s hs => ?_, ?_⟩, fun s hs => ?_⟩
  · show BinOp.apply .add .W64 ((Sym.reg .r12).eval E) ((Sym.reg .r15).eval E) = _
    rw [hr12, hr15, bvAdd, Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  · show BinOp.apply .sub .W64 ((Sym.reg .r14).eval E) ((Sym.reg .r12).eval E) = _
    rw [hr14, hr12, bvSub (by omega), Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  · have hm2 : Mapped st2.data.dmem (G m + BitVec.ofNat 64 1136) 8 := (hmG.shift (by omega)).of_kept (hk1.trans hk2)
    have hm1' : Mapped st1.data.dmem (G m + BitVec.ofNat 64 1136) 8 := (hmG.shift (by omega)).of_kept hk1
    have h0 : word st1.data.dmem (G m + BitVec.ofNat 64 1136) = 0 := by
      rw [hW1 1136 (by decide), h136]
      rfl
    refine pw_of_copy (fun t ht => ?_) hb (fun t ht1 ht2 => ?_) hm2
    · rw [hf1 _ fun h => ?_]
      · exact datB hpre hgc.frame (by omega) (by omega) (by omega)
      · have e := inpo_nat hpre (i := 4 * g + l) (o := 136 * nbOf m + 8 * wOf m + t) (by omega) (by omega)
        rw [Nat.add_mul, Nat.mul_assoc] at e
        rw [inRange_iff (by omega), e] at h
        omega
    · rw [hf2 _ fun h => ?_]
      · rw [byteOf_word hm1' h0 ht2]
        simp
      · rw [← add_ofNat_add] at h
        rcases h with h | h <;>
          (rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            toNat_add_ofNat _ _ (by omega)] at h; omega)
  · rw [h48]; exact hT.rax
  · rw [h16]
    show BinOp.apply .add .W64 ((Sym.reg .rax).eval E) (BitVec.ofNat 64 8) = _
    rw [show (Sym.reg .rax).eval E = _ from hT.rax, bvAdd]
  · rw [hww' 1056 (by decide) (by decide) (by decide), keepG hfr (by omega) (by decide)]
    exact hT.pk.w32
  · rw [hww' (1216 + 8 * s) (by omega) (by omega) (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 0 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 1 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 2 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pk.sw 3 hs
  · exact stAtK hT.pk.st (hf1.trans hf2') fun j hj s hs t ht hin => hin.elim (stLo hpre hj hs ht) fun h => by
      have := stLo hpre hj hs ht
      rw [fo, ← add_ofNat_add] at h this
      rcases h with h | h <;>
        (rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h; omega)
  · rw [hww' (1312 + 8 * s) (by omega) (by omega) (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 0 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 1 hs
    · rw [keepG hfr (by omega) (by decide)]; exact hT.pws 2 hs

end

end

end X86.Pilot.HashMany
