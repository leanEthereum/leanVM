module

public import X86.Pilot.NC15Steps4

/-!
# `combine_rows`' fold block task: the block's range

Through frame writes: the vector (`acc_keepF`), its slots (`vals_keepF`), a block's row point (`bk_keepF`). From
back from `from_elem` through `block(b, n, blocks)` (`astep`), to the first row's head or the store of an empty block
(`bstep`).
-/

namespace X86.Pilot.NC15Steps5

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps4 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The registry, through frame writes. -/
theorem live_frL {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hq => by
    have h1 := frL_T hpre hin hq
    have k0 := hpre.kG
    have k1 := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at k0
    unfold NoWrap at k1 b0
    simp only [← Nat.add_assoc] at k0 k1
    rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
      toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **The vector, through frame writes** that miss its words. -/
theorem acc_keepF {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b < eOf m) {p : BitVec 64}
    {d d' : DataMem} (hkm : Kept m.dmem d) (h : Acc m b p d) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) (hav : avoidL [88, 96, 104] lim = true)
    (hk : Kept d d') : Acc m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hav' : ∀ o ∈ [88, 96, 104], avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav o ho
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf (fun q hq => .inl (frL_T hpre hin hq)) (o := 8) (by decide)
  refine ⟨(word_keepL hg hf (hav' 88 (by simp)) (by decide)).trans h.cap,
    (word_keepL hg hf (hav' 96 (by simp)) (by decide)).trans h.ptr,
    (word_keepL hg hf (hav' 104 (by simp)) (by decide)).trans h.len, h.z,
    fun hw => Blk.keep (h.blk hw) hk (live_frL hpre hf hin p), fun b' h1 h2 hw => ?_⟩
  rw [hP b' h1 h2]
  exact h.ap b' h1 h2 hw

/-- **The vector's slots, through frame writes.** -/
theorem vals_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : DataMem} {f : Nat → Nat}
    (hblk : wA m ≠ 0 → Blk m d p (32 * wA m)) (h : Vals m b p d f) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : Vals m b p d' f :=
  vals_keep hblk h hf fun q hq hp => by
    rcases Nat.eq_zero_or_pos (wA m) with h0 | h0
    · rw [h0] at hp; unfold InRange at hp; omega
    · exact T_notBlk hpre (hblk (by omega)) (frL_T hpre hin hq) hp

/-- **A block's row point, through frame writes** that miss its words. -/
theorem bk_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Bk m b p d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hav3 : avoidL [88, 96, 104] lim = true) (hav1 : avoidL [64] lim = true)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (hrg : Rg m d') : Bk m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  exact ⟨h.ge, h.lt, bs_keepF hpre h.bs hf hin hav h.ge h.lt hdf hk, hrg,
    acc_keepF hpre h.lt h.bs.cf.kept h.acc hf hin hav3 hk,
    (word_keepL hg hf hav1 (by decide)).trans h.w64⟩

/-- Back from `block`: the dmem as it was. -/
theorem bk_eqd {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : MachineData} (h1 : sOf m ≤ b) (h2 : b < eOf m)
    (hB : Bs m b d) (ha : Acc m b p d.dmem) (h64 : word d.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 b)
    (hcf : CallFrame m (G m) (ws m) d') (hd : d'.dmem = d.dmem) (hrg : Rg m d') : Bk m b p d' :=
  ⟨h1, h2, ⟨hcf, hd ▸ hB.done, hd ▸ hB.frame, hd ▸ hB.lv⟩, hrg, hd ▸ ha, hd ▸ h64⟩

variable [XHostV]

/-- **Back from `from_elem`**: `block(b, n, blocks)`. -/
theorem astep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} (st : MachineState) (hA : A31 k m b p st) :
    Eventually (stepX) (A38 k m b p) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hA.lt
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have a1 := ro_apartG hpre hpre.nC
  have a2 := ro_apartG hpre hpre.bC
  have a3 := hpre.nb
  let E := Env.ofMachine st.data [(G m, 240), (cw m 8, 8), (cw m 16, 8)] (fun _ => 0)
    (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S31 st.data := by
    have h0 : Match E (init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rg.r13.trans (eval_ptr rfl 160).symm,
        hA.rg.r14.trans (eval_ptr rfl 112).symm, hA.rg.r15.trans (eval_ptr rfl 128).symm,
        hA.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := cw m 8) (n := 8) rfl, show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 40) (v := cw m 8) (by simp [ws])]
      simp
    · rw [Env.base_eq (b := cw m 16) (n := 8) rfl, show (Sym.load 0 32 8).eval E = E.load 0 32 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 32) (v := cw m 16) (by simp [ws])]
      simp
  ok_split w31_0 with hkp hpt hrg hmi hww hrr
  refine walk_then hp w31 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hA.ge hA.lt hm1.df hk1
  have hacc1 := acc_keepF hpre hA.lt hB.cf.kept hA.acc hf1 (by decide) (by decide) hk1
  have hv1 := vals_keepF hpre hA.acc.blk hA.vals hf1 (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 b := (hm1.regs .rbx _ (kp_of hkp (by simp))).trans hA.rbx
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 160 :=
    (hm1.regs .r13 _ (regs_of hpt (s := .ptr 0 160) (by simp [ptrs]))).trans (eval_ptr rfl 160)
  have h14 : st1.data.regs.get64 .r14 = G m + BitVec.ofNat 64 112 :=
    (hm1.regs .r14 _ (regs_of hpt (s := .ptr 0 112) (by simp [ptrs]))).trans (eval_ptr rfl 112)
  have h15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 128 :=
    (hm1.regs .r15 _ (regs_of hpt (s := .ptr 0 128) (by simp [ptrs]))).trans (eval_ptr rfl 128)
  have hsi : st1.data.regs.get64 .rsi = nW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 1 0 8) (by simp)), show (Sym.load 1 0 8).eval E = E.load 1 0 8 from
      rfl, load_eq (r := 1) rfl hmN (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.nC (by decide)]
    rfl
  have hdx : st1.data.regs.get64 .rdx = bkW m := by
    rw [hm1.regs .rdx _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hmK (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.bC (by decide)]
    rfl
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ (regs_of hrg (s := .reg .rbx)
    (by simp))).trans hA.rbx
  have h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 b := by
    rw [hm1.word hwf (r := 0) (o := 64) (sz := 240) (by rw [hrr]; rfl) rfl (by decide),
      mem_of hmi (s := .reg .rbx) (by simp)]
    exact hA.rbx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (hmG.shift (by decide)).of_kept hk1
    · rw [hsp1]; exact hnG.shift (by decide) (by decide)
  refine CallFrame.step hB1.cf hpc1 hbl hP (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hrg2 : Rg m st2.data := ⟨rsp_back hsp1 hsp2, (hcs2 .r13 rfl).trans h13, (hcs2 .r14 rfl).trans h14,
    (hcs2 .r15 rfl).trans h15⟩
  refine ⟨hpc2, bk_eqd hA.ge hA.lt hB1 hacc1 h64 hcf2 hd2 hrg2, ?_, ?_, hd2 ▸ hv1⟩
  · rw [hax, hsi, hdi, hdx]; rfl
  · rw [hdx2, hsi, hdi, hdx]; rfl

end

end X86.Pilot.NC15Steps5
