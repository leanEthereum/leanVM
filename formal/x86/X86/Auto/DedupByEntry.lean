module

public import X86.Auto.DedupByInv
public import X86.Auto.DedupByWalks
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the entry, the return, the entry step

`entryA`: the entry cut with the items and the claims as heap ranges (`At2H.entryH` over `PreV`'s views, the claims
made owned). `retV`/`retF`: `PostV` at a return that stores the length word / keeps it (`VecV.ofHdr`, the header's
first 16 bytes kept by `Sep.keepOut` after cutting the header cell). `entry`: the entry's walk.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem ev_shl [Labels] (env : Env) (x : Sym) {c : Nat} (hc : c < 64) (h : (x.eval env).toNat * 2 ^ c < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit c)).eval env).toNat = (x.eval env).toNat * 2 ^ c := by
  rw [ev_bin, ev_lit, EqTableSerial.shlB _ hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ev_hdr (hpre : PreV m) {o : Nat} (ho : o + 8 ≤ 24) :
    (Sym.load 1 o 8).eval ((cE : Cut2H).envAt k (entryG m 24 []) m) = word m.dmem (hdrOf m + BitVec.ofNat 64 o) :=
  ev_load (b := m.regs.get64 .rdi) rfl (hpre.sep.map (hdrOf m, 24) (by simp [own])) ho

/-- The heap ranges at a cut with the entry's named values. -/
theorem H_heap (hpre : PreV m) {c : Cut2H} (hc : c.heap = heapN) {g : Nat → BitVec 64} {d : MachineData}
    (hK : Keep m g) : c.H k g d = [(vp m, 8 * vlen m), (clOf m, 64 * nOf m)] := by
  have hl := vlen_lt hpre
  have hn := hpre.n58
  unfold Cut2H.H heapOf nOf at *
  rw [hc]
  simp only [heapN, List.map_cons, List.map_nil, ev_var, vars_envAt]
  rw [ev_shl _ _ (by decide)
      (by rw [ev_var, vars_envAt, hK.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    ev_shl _ _ (by decide) (by rw [ev_var, vars_envAt, hK.2.1]; omega), ev_var, vars_envAt, ev_var, vars_envAt,
    hK.2.2.1, hK.2.1, hK.2.2.2, hK.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm (vlen m),
    Nat.mul_comm (reg m Reg64.rdx).toNat]

/-- **The entry** with the items and the claims as heap ranges. -/
theorem entryA (hpre : PreV m) : At2H k m 24 [] cE (fun _ _ => True) (entryG m 24 []) ⟨m, Host.addrOf k⟩ := by
  have hl := vlen_lt hpre
  have hn := hpre.n58
  have e16 : (word m.dmem (hdrOf m + BitVec.ofNat 64 16)).toNat = vlen m := rfl
  have hH : heapOf heapE ((cE : Cut2H).envAt k (entryG m 24 []) m) = [(vp m, 8 * vlen m), (clOf m, 64 * nOf m)] := by
    show [((Sym.load 1 8 8).eval _, ((Sym.bin .shl .W64 (.load 1 16 8) (.lit 3)).eval _).toNat),
      ((Sym.var 4).eval _, ((Sym.bin .shl .W64 (.var 3) (.lit 6)).eval _).toNat)] = _
    rw [ev_shl _ _ (by decide) (by rw [ev_hdr hpre (by decide), e16]; omega),
      ev_shl _ _ (by decide) (by rw [ev_var, vars_envAt]; show (reg m .rdx).toNat * 2 ^ 6 < 2 ^ 64
                                 unfold nOf at hn; omega),
      ev_hdr hpre (by decide), ev_hdr hpre (by decide), e16, ev_var, vars_envAt, ev_var, vars_envAt]
    simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    exact ⟨⟨rfl, by omega⟩, rfl, by show (reg m .rdx).toNat * 2 ^ 6 = 64 * nOf m; unfold nOf; omega⟩
  refine At2H.entryH (rest := [(5, 24)]) (ro := []) ?_ (by simp) hH (by simp) (by simp)
  exact hpre.sep.toOwn.sub (I := [0, 1, 2, 3]) (J := []) (by decide) (.cons ⟨_, rfl, wi_refl _⟩
    (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_pfx (by have := hpre.le; omega)⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))))
    .nil (by simp)

omit [XHost] in
/-- **`PostV`** from the written cells, the length word `w` and the kept list at the return. -/
theorem retW {d' : MachineData} {w : Nat} (hpre : PreV m)
    (hW : SameOutside m.dmem d'.dmem fun a => ∃ c ∈ wrC m ++ [(hdrOf m + 16#64, 8)], In c a)
    (hl : word d'.dmem (hdrOf m + 16#64) = BitVec.ofNat 64 w) (ho : out m = Kp m d' w) (hwl : w ≤ vlen m)
    (h3 : Saved m d') : PostV m d' := by
  have := hpre.le
  have hlen : (out m).length = w := by rw [ho, Kp, lst_length]
  have := vlen_lt hpre
  refine ⟨⟨hW, h3⟩, ?_⟩
  rw [hlen]
  refine VecV.ret hpre.sep (i := 1) rfl hW (by
    simp only [wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    have hb : Wi (vp m, 8 * vlen m) (vp m, 8 * vcap m) := wi_pfx (by omega)
    exact ⟨.inr ⟨0, _, by decide, rfl, Nat.le_refl _, by dsimp only; omega⟩, .inr ⟨2, _, by decide, rfl, hb⟩,
      .inl trivial⟩)
    rfl rfl hpre.nz hl (by omega) (by omega) fun i hi => ?_
  show word d'.dmem (vp m + BitVec.ofNat 64 (8 * i)) = _
  rw [ho, Kp, lst_getD hi]
  exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cur m d' i).isLt]; rfl)).symm

omit [XHost] in
theorem nwH (hpre : PreV m) : NoWrap (hdrOf m + 16#64) 8 ∧ Wi (hdrOf m + 16#64, 8) (hdrOf m, 24) := by
  have nh : NoWrap (hdrOf m) 24 := hpre.sep.nw (hdrOf m, 24) (by simp [own])
  unfold NoWrap at nh
  have e16 : (hdrOf m + 16#64).toNat = (hdrOf m).toNat + 16 := toNat_add_ofNat _ 16 (by omega)
  exact ⟨by unfold NoWrap; omega, by dsimp only; omega, by dsimp only; omega⟩

omit [XHost] in
/-- The length word and an item apart. -/
theorem apH (hpre : PreV m) {j : Nat} (hj : j < vcap m) : Ap (hdrOf m + 16#64, 8) (recs (vp m) 8 j 1) :=
  ap_wi (nwH hpre).2 (recs_wi (nwB hpre) (c := 1) (by omega) (by omega) (by omega))
    (hpre.sep.ap_own (i := 1) (j := 2) (x := (hdrOf m, 24)) (y := (vp m, 8 * vcap m)) rfl rfl (by decide))

omit [XHost] in
/-- **`PostV` at a return** that wrote the pushes' slots and the length word `w` after `Wr`, the kept list read at
the cut. -/
theorem retV {d d' : MachineData} {w : Nat} (hpre : PreV m) (hw : Wr m d.dmem)
    (hs : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ [(W m, 24), (hdrOf m + 16#64, 8)], In c a)
    (hl : word d'.dmem (hdrOf m + 16#64) = BitVec.ofNat 64 w) (ho : out m = Kp m d w) (hwl : w ≤ vlen m)
    (h3 : Saved m d') : PostV m d' := by
  have := hpre.le
  refine retW hpre (SameOutside.cells (hw.mono fun _ ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩) hs ?_) hl
    (ho.trans (lst_congr fun j hj => congrArg BitVec.toNat (cur_keep hpre (j := j) (by omega) hs ?_)).symm) hwl h3
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, wrC, List.cons_append,
      List.nil_append, exists_eq_or_imp, exists_eq_left]
    exact ⟨.inl ⟨wi_refl _, nwW hpre⟩, .inr (.inr ⟨wi_refl _, (nwH hpre).1⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨apF hpre (by omega), nwW hpre⟩, apH hpre (by omega), (nwH hpre).1⟩

omit [XHost] in
/-- **`PostV` at a return** that wrote only the pushes' slots after `Wr`, every item read. -/
theorem retF {d d' : MachineData} (hpre : PreV m) (hw : Wr m d.dmem)
    (hs : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ [(W m, 24)], In c a) (ho : out m = Kp m d (vlen m))
    (h3 : Saved m d') : PostV m d' := by
  have nh : NoWrap (hdrOf m) 24 := hpre.sep.nw (hdrOf m, 24) (by simp [own])
  have hk := hpre.sep.keepOut (wrIn hpre) (SameOutside.cells hw hs (by simpa [wrC] using .inl ⟨wi_refl _, nwW hpre⟩))
    1 _ rfl (by decide)
  have := vlen_lt hpre
  refine retV hpre hw (hs.mono fun _ ⟨c, hc, h⟩ => ⟨c, by simp at hc; simp [hc], h⟩) ?_ ho (Nat.le_refl _) h3
  rw [hk.word nh (o := 16) (by dsimp only; omega)]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)

/-- **A return leaf storing the length word** (the walk's term `t`) over `Wr`: `PostV`. -/
theorem retAt {c : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {w : Nat} (hpre : PreV m) (hA : At2H k m 24 [] c P g st) (hr0 : c.rs[0]? = some (17, 32))
    (hr1 : c.rs[1]? = some (5, 24)) (hw : Wr m st.data.dmem) (hm : Match (c.envAt k g st.data) S st'.data)
    (hok : wrOkR 24 [(1, 16, 24)] S = true) {t : Sym} (ht : loadSym S.mem 1 16 8 = t)
    (hv : t.eval (c.envAt k g st.data) = BitVec.ofNat 64 w) (ho : out m = Kp m st.data w) (hwl : w ≤ vlen m)
    (h3 : Saved m st'.data) : PostV m st'.data := by
  have hs := At2H.leafCells hA hr0 hm hok
  have hl := At2H.leafWord hA hm hr1 (o := 16) (by decide) ht
  have e5 : g 5 = hdrOf m := hA.fixed.regs .rdi
  refine retV hpre hw (fun a ha => hs a fun ⟨c', hc', h⟩ => ha ?_) (by rw [← e5]; exact hl.trans hv) ho hwl h3
  simp only [cellsOf, List.filterMap_cons, List.filterMap_nil, hr1, Option.map_some, List.mem_cons,
    List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨_, List.mem_cons_self .., h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by rw [← e5]; exact h⟩

omit [XHost] [AllocModel] in
theorem out_small (h : vlen m < 2) : out m = Kp m m (vlen m) := by
  unfold out
  rcases (by omega : vlen m = 0 ∨ vlen m = 1) with h0 | h1
  · have : L m = [] := by unfold L; rw [h0]; rfl
    rw [this, h0]
    rfl
  · have : L m = [idx m 0] := by unfold L; rw [h1]; rfl
    rw [this, h1, idx_eq]
    rfl

theorem entry (hp : Placed code k) (hpre : PreV m) :
    Eventually (stepX) (fun st => Ret m st ∨ ∃ g, At2H k m 24 [] c1 (Inv1 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  have hv := vlen_lt hpre
  have e16 : (word m.dmem (hdrOf m + BitVec.ofNat 64 16)).toNat = vlen m := rfl
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    ret (auto_ret hE
         have hs := At2H.leafFr hE rfl hm (by decide +kernel)
         have h1' : _ = _ := hc.1
         simp only [sev_cmp, ev_lit, cmp_ult, decide_eq_true_eq, ev_hdr hpre (o := 16) (by decide)] at h1'
         exact .inl ⟨h1, h2, retF hpre (fun _ _ => rfl) hs (out_small (by rw [← e16]; simpa using h1')) h3⟩)
    cut (auto_toH hE c1 (Inv1 m) [Inv1, Keep, iN] with named
         pre (have hs := At2H.leafFr hE rfl hm (by decide +kernel)
              have hv2 : 2 ≤ vlen m := by
                have h1' : _ = _ := hc.1
                simp only [sev_cmp, ev_lit, cmp_ult, decide_eq_false_iff_not, ev_hdr hpre (o := 16) (by decide)] at h1'
                rw [← e16]
                simpa using h1')
         · refine (ev_hdr hpre (by decide)).trans (BitVec.eq_of_toNat_eq ?_)
           rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
           rfl
         · exact ev_hdr hpre (by decide)
         · show Core m st'.data 1 1
           have h0 : 0 < vlen m := by omega
           refine ⟨SameOutside.cells (fun _ _ => rfl) hs (by simpa [wrC] using .inl ⟨wi_refl _, nwW hpre⟩),
             Nat.le_refl _, Nat.le_refl _, by omega, ?_, fun j _ h2 => cur_fr hpre hs h2, ⟨0, by omega,
             cur_fr hpre hs h0⟩⟩
           show [(cur m st'.data 0).toNat] ++ _ = _
           rw [cur_fr hpre hs h0, out_cons m h0, idx_eq]
           rfl
         · exact fun j hj => cur_fr hpre hs hj
         · intro q hq
           cases hq)

end

end

end X86.Auto.DedupBy
