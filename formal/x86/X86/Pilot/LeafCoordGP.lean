module

public import X86.Pilot.LeafCoordMul

/-!
# `leaf::coord_at`: `GCol` and `Prod`, through `g_pow` to the last product

`callG`: the call to `g_pow` after an entry walk, its frame the callee's 104 bytes below this level's frame; back from
it, `wG` (`GCol`) and `wP` (`Prod`, its first product) reach 82 (`AtM`).
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Pilot.ReduceMap X86.Cfg

@[expose] public section

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem redX2_eval [Labels] (E : Env) (lo hi : Sym) : (redX2 lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redX2, vS2, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  rw [show ∀ h : BitVec 64, h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60 = h >>> 60 ^^^ (h >>> 61 ^^^ h >>> 63) from
    fun _ => by ac_rfl]
  simp -failIfUnchanged only [BitVec.xor_comm (Sym.eval E hi >>> 63) (Sym.eval E hi >>> 61)]
  ac_rfl

theorem redT2_eval [Labels] (E : Env) (a b : Sym) : (redT2 a b).eval E = mulF64 (a.eval E) (b.eval E) := by
  rw [redT2, redX2_eval, prod_lane0, prod_lane1]
  rfl

variable [Host]

/-- **The call to `g_pow`** after an entry walk: back with `g^k`, `k` the `u32` at 4. -/
theorem callG {k : Nat} (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {S : SState} {st : MachineState} {i0 : Nat} {r : BitVec 64} (hm : Match (EE m r) S st.data)
    (hpc : Stop.Ok (EE m r) k st (.call gpowL i0)) (hdi : S.reg .rdi = some (.load 1 4 4))
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hpu : pushOk S = true) (hr : S.regions = [72, 32, 56])
    (hww : writesWithin S [(0, 0, 64)] = true) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = B m + BitVec.ofNat 64 8 →
      st2.data.regs.get64 .rax = gpw m (wordN m.dmem (pOf m + 4#64) 4).toNat → CallFrame m (B m) (ws m) st2.data →
      SameOutside m.dmem st2.data.dmem (InRange (F m) (nF m)) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hwf := ee_wf hpre (r := r)
  have hcf := cf_entry hpre hm hpu hr
  have hfr := fr_entry hpre hwf hm hww
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hal := hpre.al
  have hB : (B m).toNat + 64 = (rspOf m).toNat := by omega
  have hsp1 : rspOf st.data = B m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hgF : GPow.F st.data = F m + BitVec.ofNat 64 (64 * dOf m) := by
    unfold GPow.F
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hgn : (F m + BitVec.ofNat 64 (64 * dOf m)).toNat = (F m).toNat + 64 * dOf m := toNat_add_ofNat _ _ (by omega)
  have l1 := hpre.lk
  have l2 := hpre.hk
  have l3 := hpre.mF
  unfold Apart at l1 l2 l3
  have hP : GPow.Pre st.data := by
    refine ⟨by rw [hsp1]; omega, by rw [hsp1]; omega, ?_, ?_, hpre.lMap.of_kept hcf.kept, hpre.lNw,
      hpre.hMap.of_kept hcf.kept, hpre.hNw, hpre.mAt.of_sameOutside hfr fun i hi h => ?_, hpre.mNw, ?_, ?_, ?_,
      hpre.lh⟩
    · rw [hgF]; exact (hpre.kMap.shift (by omega)).of_kept hcf.kept
    · rw [hgF]; unfold NoWrap; omega
    · have : GPow.mBytes.length = 8 := rfl
      rw [inRange_iff (hpre.kNw.mono (by omega)), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · rw [hgF]; unfold Apart; omega
    · rw [hgF]; unfold Apart; omega
    · rw [hgF]; unfold Apart; omega
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (F m + BitVec.ofNat 64 (64 * dOf m)) 104
      (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj h
    rw [inRange_iff (by omega), hgn] at h
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only at h; rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega)
  refine CallFrame.step (env := EE m r) hcf hpc hg hP (X := InRange (F m + BitVec.ofNat 64 (64 * dOf m)) 104)
    (fun d' hq => ⟨hgF ▸ hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hax, hf2, -⟩ := hq
  rw [hgF] at hf2
  have hfr2 : SameOutside m.dmem st2.data.dmem (InRange (F m) (nF m)) :=
    (hfr.trans (hf2.mono fun p h => InRange.widen (n := nF m) h (by omega) (hpre.kNw.mono (by omega))
      (by decide))).mono fun p h => h.elim id id
  refine cont st2 hpc2 (rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2) ?_ hcf2 hfr2 hcs2
  have hm4 : Mapped m.dmem (pOf m + BitVec.ofNat 64 4) 4 := hpre.dec.mapped.shift (by omega)
  have he : GPow.eOf st.data = (wordN m.dmem (pOf m + 4#64) 4).toNat := by
    unfold GPow.eOf
    rw [hm.regs .rdi _ hdi]
    show ((EE m r).load 1 4 4).toNat % 2 ^ 32 = _
    rw [load_eqN (r := 1) rfl hpre.dec.mapped (by decide)]
    exact Nat.mod_eq_of_lt (wordN4_lt hm4)
  rw [hax, gpowM_eq, he]
  unfold gpw
  have hlo : ∀ i < 65536, GPow.gLo st.data i = GPow.gLo m i := fun i hi =>
    keepF hpre hfr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hhi : ∀ i < 65536, GPow.gHi st.data i = GPow.gHi m i := fun i hi =>
    keepF hpre hfr (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hw := wordN4_lt hm4
  split
  · exact hlo _ (by omega)
  · rw [hlo _ (Nat.mod_lt _ (by decide)), hhi _ (by omega)]

/-- Back from `g_pow`: the frame (region 0) after `GCol`'s or `Prod`'s call. -/
theorem env1 {m : MachineData} (hpre : Pre m) {d : MachineData} (hcf : CallFrame m (B m) (ws m) d) :
    (Env.ofMachine d [(B m, 72)] (fun _ => 0) 0).WF := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hkm := kmap hpre hcf.kept
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  clear g1 g2 hpre_kNw
  env_auto

theorem entryG {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {i e : BitVec 64} (htag : TagAt m.dmem (pOf m) 2) (hv : word m.dmem (pOf m + 8#64) = i)
    (he : wordN m.dmem (pOf m + 4#64) 4 = e) (hi : (i - baseOf m).toNat < lenOf m) :
    Eventually (step1 Host.exe) (AtM k m (gpw m e.toNat) (i - baseOf m).toNat) ⟨m, Host.addrOf k⟩ := by
  have hwf : (EE m (Host.addrOf (k + 78)).toBitVec).WF := ee_wf hpre
  have hm : Match (EE m (Host.addrOf (k + 78)).toBitVec) (SE 2 ".LLeaf_coord_at_4") m :=
    ee_match hpre (t := 2) (by decide) htag
  ok_split wE2_ok with hdi h12 hbx h14 h15 hsp hpu hww hr
  have hl8 : (EE m (Host.addrOf (k + 78)).toBitVec).load 1 8 8 = i := by
    rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]; exact hv
  walk_leaves hp wE2 hwf rfl hm []
  refine callG hg hpre hm' hpc' hdi hsp hpu hr hww fun st2 hpc2 hsp2 hax2 hcf2 hfr2 hcs2 => ?_
  rw [he] at hax2
  have r12 : st2.data.regs.get64 .r12 = i := (hcs2 .r12 rfl).trans ((hm'.regs .r12 _ h12).trans hl8)
  have rbx : st2.data.regs.get64 .rbx = rowOf m := (hcs2 .rbx rfl).trans (hm'.regs .rbx _ hbx)
  have r14 : st2.data.regs.get64 .r14 = m.regs.get64 .rdx := (hcs2 .r14 rfl).trans (hm'.regs .r14 _ h14)
  have r15 : st2.data.regs.get64 .r15 = baseOf m := (hcs2 .r15 rfl).trans (hm'.regs .r15 _ h15)
  have hwf2 := env1 hpre hcf2
  have hm2 : Match (Env.ofMachine st2.data [(B m, 72)] (fun _ => 0) 0) SL st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wG_ok with g12 gmm gsp gkp gmem gr
  have hsub : (st2.data.regs.get64 .r12 - st2.data.regs.get64 .r15).toNat = (i - baseOf m).toNat := by rw [r12, r15]
  have hlen : (st2.data.regs.get64 .r14).toNat = lenOf m := by rw [r14]; rfl
  walk_leaves hp wG hwf2 hpc2 hm2 [hsub, hlen] as st3 hm3 hc3 hpc3
  refine .done _ ?_
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 gmem
  refine ⟨hpc3, hi, (hm3.vregs .mm0 _ gmm).trans (congrArg vec4 hax2), ?_,
    (reg_all hm3 gkp (q := .rbx) (by simp)).trans rbx, (hm3.regs .rsp _ gsp).trans (eval_ptr rfl 8),
    ⟨hd ▸ hcf2.words, hm3.df.trans hcf2.df, hd ▸ hcf2.kept⟩, hd ▸ hfr2⟩
  rw [hm3.regs .r12 _ g12]
  show BinOp.apply .sub .W64 (st2.data.regs.get64 .r12) (st2.data.regs.get64 .r15) = _
  simp only [BinOp.apply, low_W64, ext_W64, r12, r15, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem entryP {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {i j e : BitVec 64} (htag : TagAt m.dmem (pOf m) 3) (hv : word m.dmem (pOf m + 8#64) = i)
    (hj : word m.dmem (pOf m + 16#64) = j) (he : wordN m.dmem (pOf m + 4#64) 4 = e)
    (hi : (i - baseOf m).toNat < lenOf m) (hjl : (j - baseOf m).toNat < lenOf m) :
    Eventually (step1 Host.exe)
      (AtM k m (mulF64 (gpw m e.toNat) (rowAt m (i - baseOf m).toNat)) (j - baseOf m).toNat) ⟨m, Host.addrOf k⟩ := by
  have hwf : (EE m (Host.addrOf (k + 38)).toBitVec).WF := ee_wf hpre
  have hm : Match (EE m (Host.addrOf (k + 38)).toBitVec) (SE 3 ".LLeaf_coord_at_7") m :=
    ee_match hpre (t := 3) (by decide) htag
  ok_split wE3_ok with hdi h12 h13 hbx h14 h15 hsp hpu hww hr
  have hl8 : (EE m (Host.addrOf (k + 38)).toBitVec).load 1 8 8 = i := by
    rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]; exact hv
  have hl16 : (EE m (Host.addrOf (k + 38)).toBitVec).load 1 16 8 = j := by
    rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]; exact hj
  walk_leaves hp wE3 hwf rfl hm []
  refine callG hg hpre hm' hpc' hdi hsp hpu hr hww fun st2 hpc2 hsp2 hax2 hcf2 hfr2 hcs2 => ?_
  rw [he] at hax2
  have r12 : st2.data.regs.get64 .r12 = j := (hcs2 .r12 rfl).trans ((hm'.regs .r12 _ h12).trans hl16)
  have r13 : st2.data.regs.get64 .r13 = i := (hcs2 .r13 rfl).trans ((hm'.regs .r13 _ h13).trans hl8)
  have rbx : st2.data.regs.get64 .rbx = rowOf m := (hcs2 .rbx rfl).trans (hm'.regs .rbx _ hbx)
  have r14 : st2.data.regs.get64 .r14 = m.regs.get64 .rdx := (hcs2 .r14 rfl).trans (hm'.regs .r14 _ h14)
  have r15 : st2.data.regs.get64 .r15 = baseOf m := (hcs2 .r15 rfl).trans (hm'.regs .r15 _ h15)
  generalize hx : (i - baseOf m).toNat = x at hi ⊢
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hkm := kmap hpre hcf2.kept
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have g6 := hpre.rk
  unfold Apart at g6
  have hx64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.le_of_lt (m.regs.get64 .rdx).isLt)
  have hem : Mapped st2.data.dmem (rowOf m + BitVec.ofNat 64 (8 * x)) 8 :=
    (hpre.rMap.shift (by omega)).of_kept hcf2.kept
  have hen : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat = (rowOf m).toNat + 8 * x := toNat_add_ofNat _ _ (by omega)
  have hbe : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat + 8 ≤ (B m).toNat ∨
      (B m).toNat + 72 ≤ (rowOf m + BitVec.ofNat 64 (8 * x)).toNat := by omega
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  let E := Env.ofMachine st2.data [(B m, 72), (rowOf m + BitVec.ofNat 64 (8 * x), 8)] (fun _ => 0) 0
  have hwf2 : E.WF := by
    clear g1 g2 g6 hpre_kNw
    env_auto
  have h0 : Match E (init [72, 8] [(.rsp, .ptr 0 8)]) st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm2 : Match E SP st2.data := by
    refine h0.withAlias ?_
    rw [Env.base_eq (b := rowOf m + BitVec.ofNat 64 (8 * x)) (n := 8) rfl]
    show st2.data.regs.get64 .rbx + BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (st2.data.regs.get64 .r13)
      (st2.data.regs.get64 .r15)) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, rbx, r13, r15, mul8, ofInt_natLit, add_ofNat_zero, hx]
  ok_split wP_ok with p12 pmm psp pkp pmem pr
  have hsub : (st2.data.regs.get64 .r13 - st2.data.regs.get64 .r15).toNat = x := by rw [r13, r15]; exact hx
  have hsub2 : (st2.data.regs.get64 .r12 - st2.data.regs.get64 .r15).toNat = (j - baseOf m).toNat := by rw [r12, r15]
  have hlen : (st2.data.regs.get64 .r14).toNat = lenOf m := by rw [r14]; rfl
  walk_leaves hp wP hwf2 hpc2 hm2 [hsub, hsub2, hlen] as st3 hm3 hc3 hpc3
  refine .done _ ?_
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 pmem
  have hel : E.load 1 0 8 = rowAt m x := by
    rw [load_eq (r := 1) rfl hem (by decide), add_ofNat_zero, keepF hpre hfr2 (by omega) (by omega)]
    rfl
  refine ⟨hpc3, hjl, (hm3.vregs .mm0 _ pmm).trans ?_, ?_,
    (reg_all hm3 pkp (q := .rbx) (by simp)).trans rbx, (hm3.regs .rsp _ psp).trans (eval_ptr rfl 8),
    ⟨hd ▸ hcf2.words, hm3.df.trans hcf2.df, hd ▸ hcf2.kept⟩, hd ▸ hfr2⟩
  · show vec4 ((redT2 (.reg .rax) (.load 1 0 8)).eval E) = _
    rw [redT2_eval]
    show vec4 (mulF64 (st2.data.regs.get64 .rax) (E.load 1 0 8)) = _
    rw [hax2, hel]
  · rw [hm3.regs .r12 _ p12]
    show BinOp.apply .sub .W64 (st2.data.regs.get64 .r12) (st2.data.regs.get64 .r15) = _
    simp only [BinOp.apply, low_W64, ext_W64, r12, r15, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end X86.Pilot.LeafCoord
