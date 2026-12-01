module

public import X86.Pilot.NC39AEntry
public import X86.Pilot.NC39AA40
public import X86.Pilot.NC39AA60
public import X86.Cfg.SpecWNC39Kit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWFieldMul

/-!
# `eq_sums`' fold block task, every step's writes confined: the entry, `memset`, `block`

The pilot's `entryOk`, `a40Ok`, `a60Ok` over `wstepX Alloc.Reg (NC39Iface.Wt m)`: each walk writes the frame's words
(a fresh `allWithin` decision, `wtG`), `memset` the vector's block (not data memory at the entry) and its zone in the
stack, `block` nothing.
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w0_w : allWithin (run code jumps cuts 0 S0) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **The entry**: the first block's head, or the return of an empty range. -/
theorem entryOkW {k : Nat} (hp : Placed code k) : NC39Iface.EntryOkW k := by
  intro m hpre
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl m.dmem)
  have hmC := hpre.cl.map
  have aGC := ro_apartG hpre hpre.cl
  let E := Env.ofMachine m [(G m, 336), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aGC)
  have hm : Match E S0 m := by
    have h0 : Match E (init [336, 40] [(.rsp, .ptr 0 328)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 328).trans (g_add m)).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := clOf m) (n := 40) rfl]
    simp
    rfl
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenWX hp w0 hwf (by walk_ret)
    (allWithin_box w0 w0_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩
        => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w0_0 with hsp0 hcs0 hww0 hrg0
    have hes := (hcond _ hc.1).mp rfl
    have hf := (frL_walk (m := m) hm' hwf hww0 rfl rfl).mono fun q hq => frL_T hpre (by decide) hq
    refine ⟨exit_ret (r := 0) rfl hmG (o := 328) (by decide) (by rw [g_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 336) ?_, done_le hes, hf.mono fun q hq => .inr (.inr (.inl hq)),
      fun r hr => (hm'.calleeSaved hcs0 r hr), hm'.kept hwf, hm'.df⟩
    rw [← g_add m, BitVec.add_assoc]
    rfl
  · ok_split w0_1 with hrg1 hpt1 hkp1 hmi1 hpu1 hww1 hrr1
    have hlt : sOf m < eOf m := by
      have := (hcond _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frL_walk (m := m) hm' hwf hww1 rfl rfl
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 336 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 336) (by rw [hrr1]; rfl) rfl ho
    have hpu : ∀ p ∈ pushL, word st'.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := fun p hp => by
      have hb : ∀ p ∈ pushL, p.2 + 8 ≤ 336 := by decide
      rw [hw p.2 (hb p hp), beq_iff_eq.mp (List.all_eq_true.mp hpu1 p hp)]
      rfl
    have hcf : CallFrame m (G m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hk⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hw 40 (by decide), mem_of hmi1 (s := .load 1 24 8) (by simp)]; exact hl1 24 (by decide)
      · rw [hw 136 (by decide), mem_of hmi1 (s := .load 1 16 8) (by simp)]; exact hl1 16 (by decide)
      · rw [hw 144 (by decide), mem_of hmi1 (s := .load 1 8 8) (by simp)]; exact hl1 8 (by decide)
      · exact hpu (.rbx, 280) (by simp [pushL])
      · exact hpu (.r12, 288) (by simp [pushL])
      · exact hpu (.r13, 296) (by simp [pushL])
      · exact hpu (.r14, 304) (by simp [pushL])
      · exact hpu (.r15, 312) (by simp [pushL])
      · exact hpu (.rbp, 320) (by simp [pushL])
      · show word st'.data.dmem (G m + BitVec.ofNat 64 328) = word m.dmem (rspOf m)
        rw [← g_add m]
        exact word_keepL g4 hf (by decide) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨hcf, done_le (Nat.le_refl _),
      hf.mono fun q hq => .inr (.inr (.inl (frL_T hpre (by decide) hq)))⟩, rg_of hm' rfl hpt1, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [hm'.regs .r14 _ (regs_of hrg1 (s := .reg .rsi) (by simp))]
      exact toN _
    · rw [hm'.regs .rsi _ (regs_of hrg1 (s := .load 1 0 8) (by simp))]
      exact hl1 0 (by decide)
    · exact hm'.regs .rdx _ (kp_of hkp1 (by simp))
    · rw [hm'.regs .r15 _ (regs_of hrg1 (s := .load 1 32 8) (by simp))]
      exact hl1 32 (by decide)
    · exact hm'.regs .rcx _ (regs_of hrg1 (s := .lit 9223372036854775801) (by simp))

end

end X86.Pilot.NC39A

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w40_w : allWithin (run code jumps cuts 40 S40) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **Back from `malloc`**: `memset(p, 0, 16 n)`, the slots zero. -/
theorem a40OkW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt
    Memset.Post) :
    NC39Iface.A40OkW k := by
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
  refine walk_thenWX hp w40 hwf (by walk_ret)
    (allWithin_box w40 w40_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ =>
        ?_, fun _ ⟨_, hc, _⟩ => ?_,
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
  refine CallFrame.stepWX hB1.cf hpc1 hms hP
    (fun q h => h.elim (fun h => .inr (.inr (blk_none hblk1 (by rwa [hdst, hlen] at h)))) fun h => .inr (.inl (zone_T
        hpre (by rwa [hzone] at h)))) (X := X)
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

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w60_w : allWithin (run code jumps cuts 60 S60) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **The vector zeroed**: `block(b, n, blocks)`. -/
theorem a60OkW {k : Nat} (hp : Placed code k) (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt
    Block.Post) :
    NC39Iface.A60OkW k := by
  intro m hpre b p st hA
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hK := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have a1 := ro_apartG hpre hpre.nC
  have a2 := ro_apartG hpre hpre.bC
  have a3 := hpre.nb
  let E := Env.ofMachine st.data [(G m, 336), (ntP m, 8), (bkP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 68)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S60 st.data := by
    have h0 : Match E (init [336, 8, 8] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hK.rg.r12.trans (eval_ptr rfl 264).symm,
        hK.rg.r13.trans (eval_ptr rfl 80).symm, hK.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := ntP m) (n := 8) rfl, show (Sym.load 0 144 8).eval E = E.load 0 144 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 144) (v := cw m 8) (by simp [ws])]
      simp
      rfl
    · rw [Env.base_eq (b := bkP m) (n := 8) rfl, show (Sym.load 0 136 8).eval E = E.load 0 136 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 136) (v := cw m 16) (by simp [ws])]
      simp
      rfl
  ok_split w60_0 with hrg hkp hmi hww hrr
  refine walk_thenWX hp w60 hwf (by walk_ret)
    (allWithin_box w60 w60_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hA.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have h12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 :=
    (hm1.regs .r12 _ (regs_of hrg (s := .ptr 0 264) (by simp))).trans (eval_ptr rfl 264)
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 :=
    (hm1.regs .r13 _ (regs_of hrg (s := .ptr 0 80) (by simp))).trans (eval_ptr rfl 80)
  have hK1 : Bk0 m b p st1.data := bk0_keepF hpre (Bk.bk0 hK) hf1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hm1.df hk1
  have hv1 : Zr m p st1.data.dmem := zero_keepF hpre hK.acc.blk hA.vals hf1 (by decide)
  have hsi : st1.data.regs.get64 .rsi = ntW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 1 0 8) (by simp)), show (Sym.load 1 0 8).eval E = E.load 1 0 8 from
      rfl, load_eq (r := 1) rfl hmN (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.nC (by decide)]
    rfl
  have hdx : st1.data.regs.get64 .rdx = bkW m := by
    rw [hm1.regs .rdx _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hmK (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.bC (by decide)]
    rfl
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b :=
    (hm1.regs .rdi _ (regs_of hrg (s := .reg .r14) (by simp))).trans hA.r14
  have h112 : fwd m st1.data 112 = BitVec.ofNat 64 b := by
    unfold fwd
    rw [hm1.word hwf (r := 0) (o := 112) (sz := 336) (by rw [hrr]; rfl) rfl (by decide),
      mem_of hmi (s := .reg .r14) (by simp)]
    exact hA.r14
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (hmG.shift (by decide)).of_kept hk1
    · rw [hsp1]; exact hnG.shift (by decide) (by decide)
  refine CallFrame.stepWX hK1.bs.cf hpc1 hbl hP
    (fun _ h => h.elim) (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hrg2 : Rg m st2.data := ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩
  refine ⟨hpc2, (bk0_eqd hK1 hcf2 hd2).bk hrg2, by unfold fwd at h112 ⊢; rw [hd2]; exact h112, ?_, ?_,
    fun t ht => by rw [hd2]; exact hv1 t ht⟩
  · rw [hax, hsi, hdi, hdx]; rfl
  · rw [hdx2, hsi, hdi, hdx]; rfl

end

end X86.Pilot.NC39A
