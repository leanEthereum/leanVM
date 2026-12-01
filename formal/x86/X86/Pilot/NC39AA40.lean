module

public import X86.Pilot.NC39AKit4
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: `memset`

Back from `malloc` (40): the vector's words stored, `memset(p, 0, 16 n)`, back at 60 with the slots zero. The null
check and the empty vector's skip are refuted.
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- The 40 bytes below `G + 8` are in the stack window. -/
theorem zone_T {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (G m - BitVec.ofNat 64 32) 40 q) :
    InRange (T m) (stack + 408) q := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  simp only [← Nat.add_assoc] at k0
  have e : (G m - BitVec.ofNat 64 32).toNat = (G m).toNat - 32 := toNat_below (by omega)
  rw [inRange_iff (by omega), e] at h
  rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)]
  omega

/-- The ghost region is not in the stack window. -/
theorem base_notT {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < size) :
    ¬InRange (T m) (stack + 408) (base + BitVec.ofNat 64 i) := by
  have k0 := hpre.kG
  have k1 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at k0
  unfold NoWrap at k1 b0
  simp only [← Nat.add_assoc] at k0 k1
  rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- The ghost region is not in a block allocated since the entry. -/
theorem base_notBlk {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hB : Blk m d p n) {i : Nat}
    (hi : i < size) : ¬InRange p n (base + BitVec.ofNat 64 i) := by
  have rg := hB.rg
  have hn := hB.nw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at rg
  unfold NoWrap at hn b0
  rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Back from `malloc`**: `memset(p, 0, 16 n)`, the slots zero. -/
theorem a40Ok {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    NC39Iface.A40Ok k := by
  intro m hpre b p st hA
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hn0 := hA.n0
  have hblk := hA.blk
  have n16 := hpre.n16
  have hn64 : 16 * nA m < 2 ^ 64 := by omega
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S40 st.data := by
    have h0 : Match E (init [336] ptrs) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rg.r12.trans (eval_ptr rfl 264).symm,
        hA.rg.r13.trans (eval_ptr rfl 80).symm, hA.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)
  have hrax : (Sym.reg .rax).eval E = p := hA.rax
  have h24 : (Sym.load 0 24 8).eval E = nW m := (load_eq (r := 0) rfl hmG (by decide)).trans hA.w24
  have hnW : nW m ≠ 0 := fun h => hn0 (by unfold nA; rw [h]; rfl)
  refine walk_then hp w40 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc.1
    simp only [SBool.eval, Sym.eval] at h
    rw [show E.regs .rax = p from hrax] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hblk.ne h
  · exfalso
    have h := hc.1
    simp only [SBool.eval] at h
    rw [show (Sym.bin .and .W64 (.load 0 24 8) (.load 0 24 8)).eval E = nW m &&& nW m from by
      show BinOp.apply .and .W64 _ _ = _; rw [h24]; rfl] at h
    simp only [CmpOp.apply, low_W64, BitVec.and_self, beq_iff_eq] at h
    exact hnW h
  ok_split w40_2 with hrg hkp hmi hww hrr
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hA.ge hA.lt hm1.df hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have h12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 :=
    (hm1.regs .r12 _ (regs_of hrg (s := .ptr 0 264) (by simp))).trans (eval_ptr rfl 264)
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 :=
    (hm1.regs .r13 _ (regs_of hrg (s := .ptr 0 80) (by simp))).trans (eval_ptr rfl 80)
  have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 b := (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hA.r14
  have hw1 : ∀ o, o + 8 ≤ 336 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w40.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
  have w16 : word st1.data.dmem (G m + BitVec.ofNat 64 16) = p := by
    rw [hw1 16 (by decide), mem_of hmi (s := .reg .rax) (by simp)]; exact hrax
  have w24 : word st1.data.dmem (G m + BitVec.ofNat 64 24) = nW m :=
    (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w24
  have w32 : word st1.data.dmem (G m + BitVec.ofNat 64 32) = nW m := by
    rw [hw1 32 (by decide), mem_of hmi (s := .load 0 24 8) (by simp)]; exact h24
  have w104 : fwd m st1.data 104 = outP m := by
    unfold fwd; rw [hw1 104 (by decide), mem_of hmi (s := .reg .r15) (by simp)]; exact hA.r15
  have w120 : fwd m st1.data 120 = eW m := by
    unfold fwd; rw [hw1 120 (by decide), mem_of hmi (s := .reg .rbx) (by simp)]; exact hA.rbx
  have w128 : fwd m st1.data 128 = pP m := (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w128
  have hblk1 : Blk m st1.data.dmem p (16 * nA m) := Blk.keep hblk hk1 (live_frL hpre hf1 (by decide) p)
  have hap1 : ∀ b', sOf m ≤ b' → b' < b → Apart (slotP m st1.data.dmem b') (16 * nA m) p (16 * nA m) :=
    fun b' h1 h2 => by
      rw [show slotP m st1.data.dmem b' = slotP m st.data.dmem b' from
        out_keep hpre hB.cf.kept h1 h2 hA.lt hf1 (fun q hq => .inl (frL_T hpre (by decide) hq)) (o := 8) (by decide)]
      exact hA.ap b' h1 h2
  have hdi : st1.data.regs.get64 .rdi = p := (hm1.regs .rdi _ (regs_of hrg (s := .reg .rax) (by simp))).trans hrax
  have hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (16 * nA m) :=
    (hm1.regs .rdx _ (regs_of hrg (s := .reg .rbp) (by simp))).trans hA.rbp
  have hsi : st1.data.regs.get64 .rsi = 0 := hm1.regs .rsi _ (regs_of hrg (s := .lit 0) (by simp))
  have hdst : Memset.dst st1.data = p := hdi
  have hlen : Memset.len st1.data = 16 * nA m := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hdx]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  have hbyte : Memset.byte st1.data = 0 := by unfold Memset.byte; rw [show reg st1.data .rsi = _ from hsi]; rfl
  have hzone : Memset.zone st1.data = G m - BitVec.ofNat 64 32 := by
    unfold Memset.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide), toNat_below (by omega)]
    omega
  have k0 := hpre.kNw
  unfold NoWrap at k0
  simp only [← Nat.add_assoc] at k0
  have ez : (G m - BitVec.ofNat 64 32).toNat = (G m).toNat - 32 := toNat_below (by omega)
  have hzm : Mapped m.dmem (G m - BitVec.ofNat 64 32) 48 :=
    mapped_sub hpre.kMap hpre.kNw (by rw [ez]; omega) (by rw [ez]; omega)
  have hzn : NoWrap (G m - BitVec.ofNat 64 32) 48 := by unfold NoWrap; rw [ez]; omega
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hB.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]; exact hblk1.map
    · rw [hdst, hlen]; exact hblk1.nw
    · rw [hzone]; exact hzm.of_kept hkm1
    · rw [hzone]; exact hzn
    · rw [hdst, hlen, hzone]; exact blk_ap hblk (by omega) hzm (by decide) hzn
    · rw [hsp1, gk hpre (by decide)]; omega
  let X : BitVec 64 → Prop := fun q => InRange p (16 * nA m) q ∨ InRange (G m - BitVec.ofNat 64 32) 40 q
  have hXT : ∀ q, X q → InRange (T m) (stack + 408) q ∨ InRange base size q ∨ st1.data.dmem.get? q = none ∨
      AccB m st1.data.dmem b q := fun q h => h.elim (fun h => .inr (.inr (.inr ⟨p, hn0, h, hblk1, hap1⟩)))
    fun h => .inl (zone_T hpre h)
  have hW : ∀ q, X q → WOk m st1.data.dmem b q := fun q h => by
    rcases hXT q h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  have hgh : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi h =>
    h.elim (base_notBlk hblk1 hi) fun h => base_notT hpre hi (zone_T hpre h)
  refine CallFrame.step hB1.cf hpc1 hms hP (X := X)
    (fun d' hq => ⟨hq.2.2.1.mono fun q h => by rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩)
    (fun w hw j hj hx => fr_notX hpre hblk.nw hblk.fresh (o := w.1) (j := j) (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by have := ws_le w hw; omega) (hx.elim .inl fun h => .inr (.inl h)))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hfr2, hsv2⟩ := hq
  rw [hdst, hlen, hbyte] at hbytes
  have hX2 : SameOutside st1.data.dmem st2.data.dmem X := hfr2.mono fun q h => by rwa [hdst, hlen, hzone] at h
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hlv : ∀ q, live st2.data.dmem q = live st1.data.dmem q := MallocKit.live_eq hX2 hgh
  refine ⟨?_, (NC39Iface.Lv.all (live_frL hpre hf1 (by decide))).trans (NC39Iface.Lv.all hlv)⟩
  have wk : ∀ o, 8 ≤ o → o + 8 ≤ 336 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho ho' => hX2.word fun j hj hx =>
      fr_notX hpre hblk.nw hblk.fresh (o := o) (j := j) ho (by omega) (hx.elim .inl fun h => .inr (.inl h))
  have hap2 : ∀ b', sOf m ≤ b' → b' < b → slotP m st2.data.dmem b' = slotP m st1.data.dmem b' :=
    fun b' h1 h2 => out_keep hpre hkm1 h1 h2 hA.lt hX2 hW (o := 8) (by decide)
  refine ⟨hpc2, ⟨hA.ge, hA.lt, ⟨hcf2, done_keep hpre hA.ge hA.lt hkm1 hB1.done hX2 hW hk2 fun b' _ _ _ => hlv _,
    xt_keep hkm1 hB1.frame hX2 hXT⟩, ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩,
    ⟨(wk 16 (by decide) (by decide)).trans w16, (wk 24 (by decide) (by decide)).trans w24,
      (wk 32 (by decide) (by decide)).trans w32, fun h => absurd h hn0,
      fun _ => Blk.keep hblk1 hk2 (hlv p), fun b' h1 h2 _ => by rw [hap2 b' h1 h2]; exact hap1 b' h1 h2⟩,
    (wk 104 (by decide) (by decide)).trans w104, (wk 120 (by decide) (by decide)).trans w120,
    (wk 128 (by decide) (by decide)).trans w128⟩, (hcs2 .r14 rfl).trans h14, fun t ht => ?_⟩
  have hmp : Mapped st2.data.dmem p (16 * nA m) := hblk1.map.of_kept hk2
  unfold word128
  rw [add_off, word_zero_of hbytes hmp (o := 16 * t + 8) (by omega), word_zero_of hbytes hmp (o := 16 * t) (by omega)]
  rfl

end

end X86.Pilot.NC39A
