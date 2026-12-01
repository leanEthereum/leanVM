module

public import X86.Pilot.LayBf2
public import X86.Pilot.TransformCacheBf

/-!
# `AdditiveNttF64::layers`: one pair over a chunk

From 146: the bounds checks (all excluded), `butterfly(runs[j][at], runs[j + half][at], t)` (`bf146`, to 174).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7
open X86.Pilot.NttButterfly (fwdU fwdV tW bW TOf BOf nTOf nBOf tOf Fk)

@[expose] public section

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A frame word at `o ≥ 8` misses the call's slot. -/
theorem frame0 {m : MachineData} (h : NoWrap (B m) 168) {o i : Nat} (ho : 8 ≤ o) (ho' : o + 8 ≤ 168) (hi : i < 8) :
    ¬InRange (B m + BitVec.ofNat 64 0) (8 - 0) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_ofNat_zero, inRange_iff (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem bw_offs {m : MachineData} {pb : BitVec 64} : ∀ q ∈ bw m pb, 8 ≤ q.1 ∧ q.1 + 8 ≤ 168 := by
  intro q hq
  simp only [bw, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- **A pair's butterfly over a chunk**: 146 to 174. -/
theorem bf146 {k : Nat} (hp : Placed code k) (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post)
    {m : MachineData} (h : Pre m) {pb : BitVec 64} {c p : Nat} {st : MachineState} (hA : At146 k m pb c p st) :
    Eventually (stepX) (At174 k m pb c p) st := by
  have hc := hA.lt
  have hpl := hA.plt
  have hL := h.Llt
  have hcap := cap_lt h.g32
  have hPl := P_len m
  rcases hx : (P m)[p]'hpl with ⟨j, hh, t⟩
  obtain ⟨h1, h2⟩ := pair_runs h hpl hx
  have hn := h.pw
  have hg32 := h.g32
  have hn32 : nOf m ≤ 2 ^ 31 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn1 : 128 * c < LOf m := by unfold ncOf at hc; omega
  have hae : 128 * c < eOf m c := by unfold eOf; omega
  have heL : eOf m c ≤ LOf m := by unfold eOf; omega
  have hg : gOf m ≠ 0 := fun hg => by
    have : capOf m = 0 := by unfold capOf; rw [hg]
    omega
  obtain ⟨hpb0, hF, hlv, hlo⟩ := hA.mem.blk.nz hg
  have hk := hA.mem.cf.kept
  have rj := h.runs j (by omega)
  have rh := h.runs (j + hh) h2
  obtain ⟨fM, fN, -, fR, -, -⟩ := h.frame
  have hpbN := hF.1
  have rsN := h.rsNw
  have fN' := fN
  unfold NoWrap at hpbN rsN fN'
  have e1 : (pb + BitVec.ofNat 64 (24 * p)).toNat = pb.toNat + 24 * p := toNat_add_ofNat _ _ (by omega)
  have e2 : (rsOf m + BitVec.ofNat 64 (16 * j)).toNat = (rsOf m).toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have e3 : (rsOf m + BitVec.ofNat 64 (16 * (j + hh))).toNat = (rsOf m).toNat + 16 * (j + hh) :=
    toNat_add_ofNat _ _ (by omega)
  have aBF : Apart pb (24 * capOf m) (B m) 168 := AllocZeroed.fresh_apart hF (by omega) fM (by decide) fN
  have aRF : Apart pb (24 * capOf m) (rsOf m) (16 * nOf m) :=
    AllocZeroed.fresh_apart hF (by omega) h.rsMap (by omega) h.rsNw
  have aFR := fR
  unfold Apart at aBF aRF aFR
  let E := Env.ofMachine st.data [(B m, 168), (pb + BitVec.ofNat 64 (24 * p), 24),
    (rsOf m + BitVec.ofNat 64 (16 * j), 16), (rsOf m + BitVec.ofNat 64 (16 * (j + hh)), 16)] (fun _ => 0)
    (Host.addrOf (k + 174)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨hF.2.2.1.shift (by omega), hF.1.shift (by omega) (by omega)⟩,
      ⟨(h.rsMap.shift (by omega)).of_kept hk, h.rsNw.shift (by omega) (by omega)⟩,
      ⟨(h.rsMap.shift (by omega)).of_kept hk, h.rsNw.shift (by omega) (by omega)⟩]
      [e1, e2, e3, aBF, aRF, aFR, h1, h2, hpl, hPl, hpbN, rsN, fN'] using [E]
  have rsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.rsp
  have r13 : st.data.regs.get64 .r13 = pb + BitVec.ofNat 64 (24 * p) := hA.r13
  have r14 : st.data.regs.get64 .r14 = rsOf m := hA.r14
  have r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * c) := hA.r12
  have r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (eOf m c) := hA.r15
  have rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (eOf m c - 128 * c) := hA.rbp
  have rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * (128 * c)) := hA.rbx
  have rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nOf m) := hA.rdx.trans (ofNat_toNat' _).symm
  obtain ⟨v0', v1', v2'⟩ := hA.vs p hpl
  rw [hx] at v0' v1' v2'
  have l10 : E.load 1 0 8 = BitVec.ofNat 64 j :=
    (load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide)).trans (by rw [add_ofNat_zero]; exact v0')
  have l18 : E.load 1 8 8 = BitVec.ofNat 64 hh :=
    (load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide)).trans
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact v1')
  have l116 : E.load 1 16 8 = t :=
    (load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide)).trans
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact v2')
  have l20 : E.load 2 0 8 = rp m j :=
    (load_eq (r := 2) rfl (hwf.mapped 2 _ _ rfl) (by decide)).trans
      (by rw [add_ofNat_zero]; exact rs_word h hA.mem.f (o := 16 * j) (by omega))
  have l28 : E.load 2 8 8 = BitVec.ofNat 64 (LOf m) :=
    (load_eq (r := 2) rfl (hwf.mapped 2 _ _ rfl) (by decide)).trans (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, rs_word h hA.mem.f (o := 16 * j + 8) (by omega)]
      exact (h.lenEq j (by omega)).trans (ofNat_toNat' _).symm)
  have l30 : E.load 3 0 8 = rp m (j + hh) :=
    (load_eq (r := 3) rfl (hwf.mapped 3 _ _ rfl) (by decide)).trans
      (by rw [add_ofNat_zero]; exact rs_word h hA.mem.f (o := 16 * (j + hh)) (by omega))
  have l38 : E.load 3 8 8 = BitVec.ofNat 64 (LOf m) :=
    (load_eq (r := 3) rfl (hwf.mapped 3 _ _ rfl) (by decide)).trans (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, rs_word h hA.mem.f (o := 16 * (j + hh) + 8) (by omega)]
      exact (h.lenEq _ h2).trans (ofNat_toNat' _).symm)
  have hm : Match E S146 st.data := by
    match_with using [S146] [rsp, r13, r14, l10, l18, shl4, addN] [h1, h2, hn32]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14)
        (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := rsOf m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        r14, l10, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14)
        (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (E.load 1 8 8)) (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := rsOf m + BitVec.ofNat 64 (16 * (j + hh))) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero, r14, l10, l18, addN, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
  ok_split w146_ok with s6sp s6kp s6di s6dx s6si s6cx s6r8 s6ret s6ww s6rg
  walk_open hp w146 hwf hA.pc hm [l10, l18, l28, l38, rdx, r15, r12] [h1, h2, hn32, hae, heL, hL]
    as st1 hm1 hc1 hpc1
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp s6kp q hq))
  have hcf1 : CallFrame m (B m) (ws m) st1.data := hA.mem.cf.walk hm1 hwf s6ww (r := 0) (sz := 168) rfl
    (avoid_ws m (by decide)) fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
  have hf1 := walk_fr h hm1 hwf s6ww (lo := 0) (hi := 8) (by decide) (by decide) (by decide)
  have hX1 : ∀ q, InRange (B m + BitVec.ofNat 64 0) (8 - 0) q → InRange (W m) (stack + 192) q :=
    fun q hq => inW h (by decide) (by decide) hq
  have hM1 : Mem m pb st1.data := hA.mem.walk h hm1 hwf s6ww (lo := 0) (hi := 8) (by decide) (by decide)
    (by decide) (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 s6sp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hdi1 : st1.data.regs.get64 .rdi = rp m j + BitVec.ofNat 64 (8 * (128 * c)) := (reg_of hm1 s6di).trans (by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (E.load 2 0 8) = _
    rw [rbx, l20]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _)
  have hdx1 : st1.data.regs.get64 .rdx = rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c)) :=
    (reg_of hm1 s6dx).trans (by
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (E.load 3 0 8) = _
      rw [rbx, l30]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _)
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (eOf m c - 128 * c) := (reg_of hm1 s6si).trans rbp
  have hcx1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (eOf m c - 128 * c) := (reg_of hm1 s6cx).trans rbp
  have h81 : st1.data.regs.get64 .r8 = t := (reg_of hm1 s6r8).trans l116
  have hnT : nTOf st1.data = eOf m c - 128 * c := by
    unfold nTOf; rw [hsi1, lt64 (by omega)]
  have hnB : nBOf st1.data = eOf m c - 128 * c := by
    unfold nBOf; rw [hcx1, lt64 (by omega)]
  have hT : TOf st1.data = rp m j + BitVec.ofNat 64 (8 * (128 * c)) := hdi1
  have hB : BOf st1.data = rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c)) := hdx1
  have hFk : Fk st1.data = B m - BitVec.ofNat 64 8 := by unfold Fk; rw [hsp1]
  have nj := rj.nw
  have nh := rh.nw
  unfold NoWrap at nj nh
  have ej : (rp m j + BitVec.ofNat 64 (8 * (128 * c))).toNat = (rp m j).toNat + 8 * (128 * c) :=
    toNat_add_ofNat _ _ (by omega)
  have eh : (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c))).toNat = (rp m (j + hh)).toNat + 8 * (128 * c) :=
    toNat_add_ofNat _ _ (by omega)
  have djh := h.disj j (by omega) (j + hh) h2 (by omega)
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have eb : (B m - BitVec.ofNat 64 8).toNat = (B m).toNat - 8 := toNat_below (by omega_only [gb, gl])
  have hsub := h.sub (b := B m - BitVec.ofNat 64 8) (k := 16) (by omega_only [eb, gw, gb, gl])
    (by omega_only [eb, gw, gb, gl])
  have awj := rj.w
  have awh := rh.w
  unfold Apart at djh awj awh
  have f1 : SameOutside m.dmem st1.data.dmem (fun q => InRuns m q ∨ Fr m q) :=
    (hA.mem.f.trans hf1).mono fun q hq => hq.elim id fun hx => .inr (.inr (.inl (hX1 q hx)))
  have hg0 : word st1.data.dmem tbl = BitVec.ofNat 64 VecLanes.G0 :=
    (word_congr fun i hi => tbl_keep h f1 (by omega)).trans h.g0
  have hg1 : word st1.data.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 :=
    (word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact tbl_keep h f1 (by omega)).trans h.g1
  have hP : NttButterfly.Pre st1.data := ⟨by rw [hnT]; omega, by rw [hnB]; omega,
    by rw [hT, hnT]; exact (rj.map.shift (by omega)).of_kept (hk.trans hk1),
    by rw [hT, hnT]; exact rj.nw.shift (by omega) (by omega),
    by rw [hB, hnB]; exact (rh.map.shift (by omega)).of_kept (hk.trans hk1),
    by rw [hB, hnB]; exact rh.nw.shift (by omega) (by omega),
    by rw [hT, hB, hnT, hnB]; unfold Apart; rw [ej, eh]; omega,
    by rw [hsp1]; omega_only [gb, gl],
    by rw [hFk]; exact hsub.1.of_kept (hk.trans hk1), by rw [hFk]; exact hsub.2.1,
    by rw [hT, hnT, hFk]; unfold Apart; rw [ej, eb]; omega_only [awj, gw, gb, gl, ej, eb, heL, hae],
    by rw [hB, hnB, hFk]; unfold Apart; rw [eh, eb]; omega_only [awh, gw, gb, gl, eh, eb, heL, hae],
    h.gMap.of_kept (hk.trans hk1), h.gNw, hg0, hg1⟩
  have hXb : ∀ q, (InRange (rp m j + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
      InRange (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
      InRange (B m - BitVec.ofNat 64 8) 8 q) → Xb m q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl ⟨j, by omega, InRange.widen hq (by omega) rj.nw (by omega)⟩
    · exact .inl ⟨j + hh, h2, InRange.widen hq (by omega) rh.nw (by omega)⟩
    · exact .inr hq
  have mo : ∀ o ∈ memOffs, 8 ≤ o ∧ o + 8 ≤ 168 := by decide
  refine CallFrame.step hcf1 hpc1 hbf hP
    (X := fun q => InRange (rp m j + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
      InRange (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
      InRange (B m - BitVec.ofNat 64 8) 8 q)
    (fun d' hq => ⟨by have e := hq.2.2.1; rw [hT, hB, hnT, hnB, hFk] at e; exact e, hq.2.2.2⟩)
    (fun q hq i hi hx => frame_notXb h (by have := ws_off hq; omega) (by have := ws_off hq; omega) hi (hXb _ hx))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hvd, htd, hf2, hsv2⟩ := hq
  have hf2' : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange (rp m j + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
        InRange (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c))) (8 * (eOf m c - 128 * c)) q ∨
        InRange (B m - BitVec.ofNat 64 8) 8 q) := by
    rw [hT, hB, hnT, hnB, hFk] at hf2; exact hf2
  have hall := TransformCache.bfAll hnT hnB hvd htd
  have hvv : ∀ i < eOf m c - 128 * c,
      word st2.data.dmem (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))) =
          fwdU (word st1.data.dmem (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))))
            (word st1.data.dmem (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i)))) t ∧
        word st2.data.dmem (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i))) =
          fwdV (word st1.data.dmem (rp m j + BitVec.ofNat 64 (8 * (128 * c + i))))
            (word st1.data.dmem (rp m (j + hh) + BitVec.ofNat 64 (8 * (128 * c + i)))) t := fun i hi => by
    have e := hall i hi
    simp only [tW, bW, tOf] at e
    rw [hT, hB, h81] at e
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at e
    exact e
  have kw : ∀ o, 8 ≤ o → o + 8 ≤ 168 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h8 ho =>
    (hf2'.word fun i hi hx => frame_notXb h h8 ho hi (hXb _ hx)).trans (hf1.word fun i hi => frame0 fN h8 ho hi)
  refine ⟨hpc2, hc, hpl, by rw [hsp2, hsp1], (hcs2 .r13 rfl).trans ((kp .r13 (by simp)).trans hA.r13),
    (hcs2 .r12 rfl).trans ((kp .r12 (by simp)).trans hA.r12), (hcs2 .r15 rfl).trans ((kp .r15 (by simp)).trans hA.r15),
    (hcs2 .rbp rfl).trans ((kp .rbp (by simp)).trans hA.rbp), (hcs2 .rbx rfl).trans ((kp .rbx (by simp)).trans hA.rbx),
    (hcs2 .r14 rfl).trans ((kp .r14 (by simp)).trans hA.r14),
    fun q hq => (kw q.1 (bw_offs q hq).1 (bw_offs q hq).2).trans (hA.wds q hq),
    (kw 32 (by decide) (by decide)).trans hA.w32, (kw 40 (by decide) (by decide)).trans hA.w40,
    hM1.runs h hf2' (fun q hq => (hXb q hq).elim .inl fun hx => .inr (slot_W h hx))
      (fun o ho i hi hx => frame_notXb h (mo o ho).1 (mo o ho).2 hi (hXb _ hx)) hsv2.2.1 hsv2.2.2,
    VecAt.runs h hM1.blk (hA.vs.frame h hA.mem.blk (P_len m) hf1 hX1) (P_len m) hf2'
      (fun q hq => (hXb q hq).elim .inl fun hx => .inr (slot_W h hx)),
    runs_step h hpl hx hc (hA.runs.frame h hf1 hX1) hvv hf2'⟩

end

end

end X86.Pilot.Lay
