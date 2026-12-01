module

public import X86.Auto.RowsMem
public import X86.Auto.RowsEntry

/-!
# `PackFold::rows`: the round's head and the chunks' `transpose_bytes`
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- A stack range misses `out`. -/
theorem out_notStk (hpre : Pre m) {x : BitVec 64} {n : Nat} (hx : Within x n (W m) 11760) {a : BitVec 64}
    (ha : InRange (outP m) (16 * outN m) a) : ¬InRange x n a := by
  have hon := hpre.oNw
  have hw := hpre.wNw
  have ho := hpre.oW
  unfold NoWrap at hon hw
  unfold Apart at ho
  unfold Within at hx
  rw [inRange_iff hon] at ha
  rw [inRange_iff (by omega)]
  omega

/-- `transpose_bytes`' writes miss `out`. -/
theorem tb_notOut (hpre : Pre m) {d : MachineData} (hsp : rspOf d = FB m + BitVec.ofNat 64 8)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 4192) (a : BitVec 64) (ha : InRange (outP m) (16 * outN m) a) :
    ¬(InRange (TransposeBytes.outOf d) 1024 a ∨ InRange (TransposeBytes.W d) 4304 a) := by
  have := r_nat hpre
  have := fb_nat hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have ho : (TransposeBytes.outOf d).toNat = (rspOf m).toNat - 1096 := by
    unfold TransposeBytes.outOf; rw [hdi, toNat_add_ofNat _ _ (by omega)]; omega
  have hw : (TransposeBytes.W d).toNat = (rspOf m).toNat - 9584 := by
    unfold TransposeBytes.W; rw [toNat_below (by omega)]; omega
  rintro (h | h)
  · exact out_notStk hpre (inStk hpre (by omega) (by omega)) ha h
  · exact out_notStk hpre (inStk hpre (by omega) (by omega)) ha h

/-- `out`'s rows through a leaf writing off the heap and a call writing the stack. -/
theorem done_call (hpre : Pre m) {d0 d1 d2 : DataMem} {n0 n1 : Nat} (h : Done m d0 n0 n1) (hn0 : n0 ≤ 1600)
    (hn1 : n1 ≤ 1600) (hK : KeepH [(outP m, 16 * outN m)] d0 d1) {R : BitVec 64 → Prop}
    (hf : SameOutside d1 d2 R) (hR : ∀ a, InRange (outP m) (16 * outN m) a → ¬R a) : Done m d2 n0 n1 :=
  done_keep hpre h hn0 hn1 fun a ha => (hf a (hR a ha)).trans (hK _ (List.mem_singleton_self _) a ha)

/-- The frame's register values at a leaf. -/
theorem ev_frame {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m fsz (Ow m) A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (A.envAt k g st.data) = FB m + BitVec.ofNat 64 o :=
  eval_ptr (At2H.base0 hA hr0) o

/-- **The round's head**: `bytes` zeroed (dead), `transpose_bytes` of chunk 0. -/
theorem hStep (hp : Placed code k) (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) cH (IH m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cT 0) (IT 0 m) g' st2 ∧ jv g' = jv g) st := by
  obtain ⟨hargs, hctr, hdone⟩ := id hA.p
  have hH := heapH (c := cH) rfl (k := k) (g := g) (d := st.data) hargs hpre
  have hj := hargs.2.2.2.2
  have h19 := hargs.2.1
  have hb0 := At2H.base0 hA rfl
  refine At2H.walkAl hp hA rfl (fb_al hpre) wH (by walk_ret) ?_
  have hsi : (Sym.bin .add .W64 (.var 19) (.bin .shl .W64 (.var 22) (.lit 6))).eval (cH.envAt k g st.data) =
      blkP m + BitVec.ofNat 64 (64 * jv g + 1024 * 0) := by
    auto_ev
    rw [h19]
    congr 1
    simp only [jv] at hj ⊢
    auto_bv
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callN hA htb (B := cT 0) (P' := IT 0 m) hOk rfl
       (fun st1 hm hk hf hdf => tbPre hpre hk (hH ▸ hf) hdf (At2H.rsp_at hA hm rfl (o := 8) (by decide +kernel))
         (x := 64 * jv g + 1024 * 0) (by omega) ((hm.regs .rsi _ (by decide +kernel)).trans hsi)
         ((hm.regs .rdi _ (by decide +kernel)).trans (ev_frame hA rfl 4192)))
       (fun st1 st2 hm hf hq => ?_) st1 hl).mono fun st2 h => ⟨_, h, by auto_vc [jv]⟩
     have hsp := At2H.rsp_at hA hm rfl (o := 8) (by decide +kernel)
     have hdi := (hm.regs .rdi _ (by decide +kernel)).trans (ev_frame hA rfl 4192)
     have hsi' := (hm.regs .rsi _ (by decide +kernel)).trans hsi
     have hf' := hH ▸ hf
     have hK := hH ▸ At2H.keepLeaf hA hm hOff (writesWithin_limOf _)
     have ht := tbOut hpre hf' (j := jv g) (k := 0) (by omega) hsi' hdi hq
     have hd := done_call hpre hdone (by omega) (by omega) hK hq.2.1 (tb_notOut hpre hsp hdi)
     refine ⟨hq.2.1.mono fun a h => tbFrame hpre hb0 hsp hdi h, hq.2.2, ?_⟩
     auto_vc [IT, Args, jv]
     exact fun _ _ _ hp => absurd hp (by omega))

/-- The ghosts an edge from `A` to `B` keeps. -/
def Keeps (A B : Cut2H) (S : SState) (env : Env) (lo hi : Nat) : Prop :=
  ∀ d : MachineData, ∀ j, lo ≤ j → j ≤ hi → gCH [] [] [] A B (relinE [] A.toCut B.toCut S) env d j = env.vars j

theorem ev_add24 {env : Env} {c : Nat} :
    (Sym.bin .add .W64 (.lit c) (.var 24)).eval env = env.vars 24 + BitVec.ofNat 64 c := by
  simp only [ev_bin, ev_var, ev_lit, ap_add]
  exact BitVec.add_comm _ _

/-- **Back from `transpose_bytes` for chunk `kk < 3`**: chunk `kk` copied into `bytes`, `transpose_bytes` of chunk
`kk + 1`. Each `kk`'s walk and decisions are `RowsWalks`'; the ghosts the edge keeps (`Keeps`) are decided for each. -/
theorem tStep {kk : Nat} (hkk : kk < 3) {S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps rowStops (cT kk).i ((cT kk).toCut2.S.withAlign 0 4) = some [⟨cs, S, .call MapSums.tbL 46⟩])
    (hok : callOkN fsz (cT kk) (cT (kk + 1)) S climT = true) (hoff : offHeap (cT kk) (limOf S) = true)
    (hcp : copyOk kk (16 * (kk + 1)) S = true) (hS : S.regions[0]? = some 5296)
    (hrsp : S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hrdi : S.reg .rdi = some (.ptr 0 ((4192 : Nat) : Int)))
    (hrsi : S.reg .rsi = some (.bin .add .W64 (.lit (1024 * (kk + 1))) (.var 24)))
    (hp : Placed code k) (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cT kk) (IT kk m) g st)
    (hG : Keeps (cT kk) (cT (kk + 1)) S ((cT kk).envAt k g st.data) 18 24) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cT (kk + 1)) (IT (kk + 1) m) g' st2 ∧ jv g' = jv g)
      st := by
  have hI : IT kk m g st.data := hA.p
  obtain ⟨hargs, hctr, h24, hdone, htout, hbytes⟩ := hI
  have hH := heapH (c := cT kk) rfl (k := k) (g := g) (d := st.data) hargs hpre
  have hj := hargs.2.2.2.2
  have hb0 := At2H.base0 hA rfl
  have hsi : (Sym.bin .add .W64 (.lit (1024 * (kk + 1))) (.var 24)).eval ((cT kk).envAt k g st.data) =
      blkP m + BitVec.ofNat 64 (64 * jv g + 1024 * (kk + 1)) := by
    rw [ev_add24, vars_envAt, h24, addr_add]
  have hret : ((cT kk).envAt k g st.data).ret = (Host.addrOf (k + 46)).toBitVec := by
    show (Host.addrOf (k + (cT kk).ret)).toBitVec = _
    rw [show (cT kk).ret = 46 by simp only [cT, cut, hkk, ↓reduceIte]]
  refine At2H.walkAl hp hA rfl (fb_al hpre) hw ⟨hret, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  refine (At2H.callN hA htb (B := cT (kk + 1)) (P' := IT (kk + 1) m) hok rfl
    (fun st1 hm hk hf hdf => tbPre hpre hk (hH ▸ hf) hdf (At2H.rsp_at hA hm rfl hrsp)
      (x := 64 * jv g + 1024 * (kk + 1)) (by omega) ((hm.regs .rsi _ hrsi).trans hsi)
      ((hm.regs .rdi _ hrdi).trans (ev_frame hA rfl 4192)))
    (fun st1 st2 hm hf hq => ?_) st1 hl).mono fun st2 h => ⟨_, h, congrArg BitVec.toNat (hG _ 22 (by omega) (by omega))⟩
  have hsp := At2H.rsp_at hA hm rfl hrsp
  have hdi := (hm.regs .rdi _ hrdi).trans (ev_frame hA rfl 4192)
  have hsi' := (hm.regs .rsi _ hrsi).trans hsi
  have hf' := hH ▸ hf
  have hK := hH ▸ At2H.keepLeaf hA hm hoff (writesWithin_limOf _)
  have ht := tbOut hpre hf' (j := jv g) (k := kk + 1) (by omega) hsi' hdi hq
  have hd := done_call hpre hdone (by omega) (by omega) hK hq.2.1 (tb_notOut hpre hsp hdi)
  have hby : Bytes m st2.data.dmem (jv g) (16 * (kk + 1)) := by
    intro c hc p hp
    have := r_nat hpre
    have := fb_nat hpre
    rw [MapSums.memByte_same hq.2.1 (bytes_notTb hpre hsp hdi (by omega)), bytes_copy hA rfl hm hS hcp hc hp (by omega)]
    unfold srcOf
    split
    · exact hbytes c hc p (by omega)
    · rw [htout c hc (p - 16 * kk) (by omega)]
      congr 2
      omega
  refine ⟨hq.2.1.mono fun a h => tbFrame hpre hb0 hsp hdi h, hq.2.2, ?_⟩
  have e := fun j (h1 : 18 ≤ j) (h2 : j ≤ 24) => hG st2.data j h1 h2
  simp only [IT, Args, jv, e 18 (by omega) (by omega), e 19 (by omega) (by omega), e 20 (by omega) (by omega),
    e 21 (by omega) (by omega), e 22 (by omega) (by omega), e 23 (by omega) (by omega), e 24 (by omega) (by omega)]
  exact ⟨⟨hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1, hj.1, hj.2⟩, hctr, h24, hd, ht, hby⟩

theorem t0Step (hp : Placed code k) (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cT 0) (IT 0 m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cT 1) (IT 1 m) g' st2 ∧ jv g' = jv g) st :=
  tStep (by decide) wT0 t0Ok t0Off t0Copy (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp htb hpre hA fun d j h1 h2 => by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 :=
        by omega
      all_goals auto_vc

theorem t1Step (hp : Placed code k) (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cT 1) (IT 1 m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cT 2) (IT 2 m) g' st2 ∧ jv g' = jv g) st :=
  tStep (by decide) wT1 t1Ok t1Off t1Copy (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp htb hpre hA fun d j h1 h2 => by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 :=
        by omega
      all_goals auto_vc

theorem t2Step (hp : Placed code k) (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cT 2) (IT 2 m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cT 3) (IT 3 m) g' st2 ∧ jv g' = jv g) st :=
  tStep (by decide) wT2 t2Ok t2Off t2Copy (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp htb hpre hA fun d j h1 h2 => by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 :=
        by omega
      all_goals auto_vc

end

end

end X86.Auto.Rows
