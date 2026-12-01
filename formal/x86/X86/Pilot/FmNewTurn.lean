module

public import X86.Pilot.FmNewTurnPre

/-!
# `leaf::Formula::new`: the loop's turn

`turnStep`: `TurnN`. `wL` calls `add` on coordinate `i` and `alpha[i]` (`preAdd`); back at 61 the vector and the
constant are `Inv` after `i + 1` coordinates (`inv_succ`), and `wC` reaches the next head or the exit.
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)
open X86.Code.F.New_180f7a81 (code)

@[expose] public section

theorem wsN_off (m : MachineData) :
    ∀ p ∈ wsN m, 8 ≤ p.1 ∧ (p.1 + 8 ≤ 32 ∨ 72 ≤ p.1) ∧ p.1 + 8 ≤ 136 := by
  intro p hp
  simp only [wsN, wsP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

/-- A stack argument's byte: one the call only reads. -/
theorem args_at {m : MachineData} (hpre : Pre K b m) {o : Nat} (h1 : 136 ≤ o) (h2 : o < 152) :
    RoN K m (F m + BitVec.ofNat 64 o) := by
  have e : F m + BitVec.ofNat 64 o = rspOf m + 8#64 + BitVec.ofNat 64 (o - 136) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← f128 m, ← add_ofNat_add, ← add_ofNat_add,
      show 128 + (8 + (o - 136)) = o by omega]
  rw [e]
  exact hpre.args _ (by omega)

/-- **The loop's turn**. -/
theorem turnStep {k : Nat} : TurnN K b k := by
  intro hp hc m hpre i st hH
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hI := hH.inv
  have hlt := hH.lt
  have hfm := frameN hpre hI.kept
  have hfn := fNw hpre
  have hwn := hpre.stk.wNw
  unfold NoWrap at hfn hwn
  have hn1 : i < b.coords.length := by have := hlt; unfold nOf at this; omega
  have hn2 : i < alN m := by have := hlt; unfold nOf at this; omega
  have hane : alN m ≠ 0 := by omega
  have halN := hpre.alNw
  unfold NoWrap at halN
  have haw : Apart (W K m) (stack + K + 8) (alP m) (16 * alN m) :=
    apart_of_out hpre.stk.wNw (by omega) (by omega) fun j hj => (hpre.alR j hj).2.1
  have haa := hpre.aArgs hane
  unfold Apart at haw haa
  rw [g5] at haa
  have hai : (alP m + BitVec.ofNat 64 (16 * i)).toNat = (alP m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hFA : (F m).toNat + 152 ≤ (alP m + BitVec.ofNat 64 (16 * i)).toNat ∨
      (alP m + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ (F m).toNat := by rw [hai]; omega
  have hAn : (alP m + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ 2 ^ 64 := by rw [hai]; omega
  have ham : Mapped st.data.dmem (alP m + BitVec.ofNat 64 (16 * i)) 16 := fun j hj => by
    rw [← add_ofNat_add]; exact hI.kept _ (hpre.alR _ (by omega)).1
  let E := Env.ofMachine st.data [(F m, 152), (alP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 61)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by
    have h0 : Match E (init [152, 16] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := alP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, ofInt_natLit, add_ofNat_zero]
    show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .rbp) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.r13, hH.rbp]
  ok_split wL_ok with ldi lsi ldx lcx l8 l9 lsp lk lww lr
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  have hsp1 : rspOf st1.data = F m := ((reg_of hm1 lsp).trans (eval_ptr rfl 0)).trans (add_ofNat_zero _)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    (frR hm1 hwf lww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_singleton] at hp
      subst hp
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hI1 := hI.keep8 hpre hf1 (hm1.kept hwf)
  have kr1 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r :=
    fun r hr => reg_all hm1 lk hr
  have hL1 : ∀ o, o + 8 ≤ 16 →
      E.load 1 o 8 = word st.data.dmem (alP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl ham ho
  have hal8 : ∀ o, o + 8 ≤ 16 → word st.data.dmem (alP m + BitVec.ofNat 64 (16 * i + o)) =
      word m.dmem (alP m + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
    roN_word hI.fr fun j hj => by rw [← add_ofNat_add]; exact hpre.alR _ (by omega)
  have hpub : FmAdd.pubOf st1.data = word m.dmem (rspOf m + 16#64) := by
    refine (reg_of hm1 lcx).trans ?_
    show E.load 0 144 8 = _
    rw [load_eq (r := 0) rfl hfm (by decide), roN_word hI.fr fun j hj => by
      rw [← add_ofNat_add]; exact args_at hpre (by omega) (by omega)]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← f128 m, ← add_ofNat_add]
  have hwo : FmAdd.wOf st1.data = (alOf m)[i]'(by rw [alOf_length]; exact hn2) := by
    show pair (reg st1.data .rdx) (reg st1.data .rsi) = _
    rw [show reg st1.data .rdx = _ from reg_of hm1 ldx, show reg st1.data .rsi = _ from reg_of hm1 lsi]
    show pair (E.load 1 8 8) (E.load 1 0 8) = _
    rw [hL1 8 (by decide), hL1 0 (by decide), ← add_ofNat_add, add_ofNat_zero, hal8 8 (by decide)]
    have h0 := hal8 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0]
    simp only [alOf, StackOpenDefs.esAt, List.getElem_map, List.getElem_range, StackOpenDefs.eAt]
  obtain ⟨hP1, hc1', ha⟩ := preAdd hpre hn1 hI1 ((reg_of hm1 ldi).trans hH.r14) hpub
    ((reg_of hm1 l8).trans hH.r15) ((reg_of hm1 l9).trans hH.rbx) hsp1 (hm1.df.trans (hH.df.trans hpre.stk.df))
  refine call_leaf (env := E) hpc1 hc.add hP1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hMc, hSv⟩ := hq2
  have hgp : FmAdd.gpw st1.data = FmAdd.gpw m := funext fun e => gpw_keep hpre hI1.fr (fun q h => roN_out h) e
  have hacc : (FmAdd.ents st1.data.dmem (FmAdd.ptrM st1.data) (FmAdd.lenM st1.data),
      FmAdd.kAt st1.data.dmem (FmAdd.kP st1.data)) = accN b m i := by
    unfold FmAdd.ptrM FmAdd.lenM
    rw [ha.v, ha.k, hI1.ents, hI1.k]
  have hal : i < (alOf m).length := by rw [alOf_length]; exact hn2
  have hres : FmAdd.res st1.data = accN b m (i + 1) := by
    rw [accN_succ m hn1 hal, FmAdd.res, hacc, hgp, hc1', hwo,
      show (FmAdd.pubOf st1.data).toNat = pubOf m by rw [hpub]; rfl]
  rw [hres] at hMc
  have hlen : lenAt st2.data.dmem (F m + BitVec.ofNat 64 48) ≤
      lenAt st1.data.dmem (F m + BitVec.ofNat 64 48) + FmAdd.cnt b.coords[i] := by
    have e2 := hMc.ents
    rw [ha.v] at e2
    have hl := FmAdd.fA_len (FmAdd.gpw m) (pubOf m) (alOf m)[i] b.coords[i] (accN b m i)
    rw [← accN_succ m hn1 hal, ← e2, FmAdd.ents_length, ← hI1.ents, FmAdd.ents_length] at hl
    exact hl
  have hI2 := inv_succ hpre hn1 hI1 ha hMc rfl rfl hlen
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hws1 : WordsAt st1.data.dmem (F m) (wsN m) := hH.words.keep hf1 fun p hp j hj h => by
    have := wsN_off m p hp
    rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hws2 : WordsAt st2.data.dmem (F m) (wsN m) := fun p hp => by
    have := wsN_off m p hp
    rw [frame_add hpre hI1 ha hMc.fr this.2.1 this.2.2 this.1]
    exact hws1 p hp
  have hfm2 := frameN hpre hI2.kept
  let E2 := Env.ofMachine st2.data [(F m, 152)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_auto
  have hm2 : Match E2 SC st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have kc : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hSv.1
  have hr12 : reg st2.data .r12 = BitVec.ofNat 64 (16 * nOf b m) :=
    (kc .r12 rfl).trans ((kr1 _ (by simp)).trans hH.r12)
  have hrbp : reg st2.data .rbp = BitVec.ofNat 64 (16 * i) := (kc .rbp rfl).trans ((kr1 _ (by simp)).trans hH.rbp)
  have hnb : 16 * nOf b m < 2 ^ 64 := by have := hpre.len; unfold nOf; omega
  have hcond : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st2.data .rbp) = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [hrbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, ← BitVec.ofNat_add, show 16 * i + 16 = 16 * (i + 1) by omega]
  have hdf2 : st2.data.df = m.df := hSv.2.2.trans (hm1.df.trans hH.df)
  have hW2 : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ wsN m → o + 8 ≤ 152 → E2.load 0 o 8 = v := fun hp ho => by
    rw [load_eq (r := 0) rfl hfm2 ho]
    exact hws2 _ hp
  ok_split wC_ok with csp cbp c14 ck cm0 dsi ddx dsp dbp dbx d15 cm1
  walk_leaves hp wC hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
  · have hne : ¬(reg st2.data .r12 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st2.data .rbp)) := by
      have h := hc3.1
      simp only at h
      rw [FmAdd.neT] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
    rw [hr12, hcond] at hne
    have hne' : nOf b m ≠ i + 1 := fun e => hne (by rw [e])
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 cm0
    have kr3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg st3.data r = reg st2.data r :=
      fun r hr => reg_all hm3 ck hr
    refine .done _ (.inl ⟨hpc3, by omega, (reg_of hm3 csp).trans (eval_ptr rfl 8), (reg_of hm3 cbp).trans hcond,
      ?_, ?_, ?_, ?_, ?_, by rw [hd3]; exact hws2, hm3.df.trans hdf2, by rw [hd3]; exact hI2⟩)
    · refine (reg_of hm3 c14).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st2.data .r14) = _
      rw [(kc .r14 rfl).trans ((kr1 _ (by simp)).trans hH.r14)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i + 32 = 32 * (i + 1) by omega]
    · rw [kr3 _ (by simp)]; exact hr12
    · rw [kr3 _ (by simp), kc .r13 rfl, kr1 _ (by simp)]; exact hH.r13
    · rw [kr3 _ (by simp), kc .r15 rfl, kr1 _ (by simp)]; exact hH.r15
    · rw [kr3 _ (by simp), kc .rbx rfl, kr1 _ (by simp)]; exact hH.rbx
  · have heq : reg st2.data .r12 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st2.data .rbp) := by
      have h := hc3.1
      simp only at h
      rw [FmAdd.neT] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      exact h
    rw [hr12, hcond] at heq
    have hn : nOf b m = i + 1 := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 cm1
    have hk2 := hI2.k
    unfold FmAdd.kAt at hk2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add] at hk2
    refine .done _ (.inr ⟨hpc3, (reg_of hm3 dsp).trans (eval_ptr rfl 8), ?_, ?_, ?_, ?_, ?_, ?_,
      hm3.df.trans hdf2, by rw [hd3, hn]; exact hI2⟩)
    · rw [show reg st3.data .rbp = _ from reg_of hm3 dbp, hn, ← hk2, FmAdd.lo_pair']
      exact load_eq (r := 0) rfl hfm2 (by decide)
    · rw [show reg st3.data .rbx = _ from reg_of hm3 dbx, hn, ← hk2, FmAdd.hi_pair']
      exact load_eq (r := 0) rfl hfm2 (by decide)
    · exact (reg_of hm3 d15).trans (hW2 (by simp [wsN]) (by decide))
    · exact (reg_of hm3 ddx).trans (hW2 (by simp [wsN]) (by decide))
    · exact (reg_of hm3 dsi).trans (hW2 (by simp [wsN]) (by decide))
    · rw [hd3]
      exact fun p hp => hws2 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))

end

end X86.Pilot.FmNew
