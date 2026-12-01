module

public import X86.Auto.RowsT

/-!
# `PackFold::rows`: the halves' `map_sums`, the round's end
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- `out`'s rows after `map_sums` of half `h` at `j`: the new ones, the others kept. -/
theorem done_ms (hpre : Pre m) {d1 d2 : MachineData} {h j n0 n1 : Nat} (hh : h < 2) (hj : j + 64 ≤ 1600)
    (hD : Done m d1.dmem n0 n1) (hn0 : n0 ≤ 1600) (hn1 : n1 ≤ 1600)
    (hsep : ∀ h' < 2, ∀ x < (if h' = 0 then n0 else n1), 1600 * h' + x < 1600 * h + j ∨
      1600 * h + j + 64 ≤ 1600 * h' + x)
    (hsp : rspOf d1 = FB m + BitVec.ofNat 64 8)
    (h9 : d1.regs.get64 .r9 = outP m + BitVec.ofNat 64 (16 * (1600 * h + j)))
    (hf : SameOutside d1.dmem d2.dmem (fun a => InRange (MapSums.Fb d1) 6472 a ∨ InRange (MapSums.outA d1) 1024 a))
    (hnew : ∀ n < 64, ∀ b < 16, memByte d2.dmem (outP m + BitVec.ofNat 64 (16 * (1600 * h + j + n) + b)) =
      foldB m (1600 * h + j + n) b)
    {n0' n1' : Nat} (hmore : ∀ h' < 2, ∀ x < (if h' = 0 then n0' else n1'), x < (if h' = 0 then n0 else n1) ∨
      (h' = h ∧ j ≤ x ∧ x < j + 64)) : Done m d2.dmem n0' n1' := by
  have := r_nat hpre
  have := fb_nat hpre
  have hn := hpre.n
  have hon := hpre.oNw
  have hoW := hpre.oW
  unfold NoWrap at hon
  unfold Apart at hoW
  have := w_nat hpre
  have hr : (rspOf d1).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  intro h' hh' x hx b hb
  rcases hmore h' hh' x hx with hold | ⟨rfl, h1, h2⟩
  · rw [MapSums.memByte_same hf, hD h' hh' x hold b hb]
    have ha : (outP m + BitVec.ofNat 64 (16 * (1600 * h' + x) + b)).toNat =
        (outP m).toNat + (16 * (1600 * h' + x) + b) :=
      toNat_add_ofNat _ _ (by split at hold <;> omega)
    have hs := hsep h' hh' x hold
    rintro (hq | hq)
    · unfold MapSums.Fb at hq
      rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), ha] at hq
      split at hold <;> omega
    · unfold MapSums.outA at hq
      rw [h9, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), ha] at hq
      omega
  · have e := hnew (x - j) (by omega) b hb
    rwa [show 1600 * h' + j + (x - j) = 1600 * h' + x by omega] at e

/-- `map_sums`' writes miss `bytes`. -/
theorem bytes_notMs (hpre : Pre m) {d : MachineData} (hsp : rspOf d = FB m + BitVec.ofNat 64 8) {h j : Nat}
    (hj : 1600 * h + j + 64 ≤ 3200) (h9 : d.regs.get64 .r9 = outP m + BitVec.ofNat 64 (16 * (1600 * h + j)))
    {o : Nat} (ho : 64 ≤ o ∧ o < 4160) :
    ¬(InRange (MapSums.Fb d) 6472 (FB m + BitVec.ofNat 64 o) ∨
      InRange (MapSums.outA d) 1024 (FB m + BitVec.ofNat 64 o)) := by
  have := r_nat hpre
  have := fb_nat hpre
  have := w_nat hpre
  have hn := hpre.n
  have hon := hpre.oNw
  have hoW := hpre.oW
  unfold NoWrap at hon
  unfold Apart at hoW
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have ha : (FB m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5288 + o := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  rintro (hq | hq)
  · unfold MapSums.Fb at hq
    rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), ha] at hq
    omega
  · unfold MapSums.outA at hq
    rw [h9, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), ha] at hq
    omega

/-- `out`'s chunk at `y` inside `out`. -/
theorem chunk_in (hpre : Pre m) {y : BitVec 64} (hy : y.toNat + 64 ≤ 3200) :
    Within (outP m + y * 16#64) 1024 (outP m) (16 * outN m) := by
  have hon := hpre.oNw
  have hn := hpre.n
  unfold Within NoWrap at *
  auto_bv

def msL : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7kernels8map_sums"

theorem ev_r9 {env : Env} (h20 : env.vars 20 = outP m) :
    (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 22) (.lit 4))).eval env =
      outP m + BitVec.ofNat 64 (16 * (env.vars 22).toNat) := by
  simp only [ev_bin, ev_var, ev_lit, ap_add, ap_shl, h20]
  congr 1
  auto_bv

/-- **Back from `transpose_bytes` for chunk 3**: its copy, `out`'s chunk for half 0 carved, `map_sums` of half 0. -/
theorem t3Step (hp : Placed code k) (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cT 3) (IT 3 m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cM 0) (IM0 m) g' st2 ∧ jv g' = jv g) st := by
  have hI : IT 3 m g st.data := hA.p
  obtain ⟨hargs, hctr, h24, hdone, htout, hbytes⟩ := hI
  have hj := hargs.2.2.2.2
  have hn := hpre.n
  have h21 := hargs.2.2.2.1
  have hC := At2H.carveH hA 27 1024 0 (chunkX 0) (B := carved (cT 3)) (P' := ICv (IT 3 m) 0 m) c3Ok
    (by rw [heapH rfl hargs hpre]; rfl)
    (by auto_vc [chunkX]; rw [hargs.2.2.1]; exact chunk_in hpre (by have := hj.2; simp only [jv] at this; omega))
    (by auto_vc [ICv, IT, Args, jv, chunkX])
  have hIc := hC.p
  have hg22 : carveG (cT 3) (carved (cT 3)) 27 (chunkX 0) ((cT 3).envAt k g st.data) 22 = g 22 := by auto_vc
  generalize carveG (cT 3) (carved (cT 3)) 27 (chunkX 0) ((cT 3).envAt k g st.data) = gc at hC hIc hg22
  obtain ⟨⟨hargs', hctr', h24', hdone', htout', hbytes'⟩, h27⟩ := hIc
  have hj' := hargs'.2.2.2.2
  have hH := heapH (c := carved (cT 3)) rfl (k := k) (g := gc) (d := st.data) hargs' hpre
  have hb0 := At2H.base0 hC rfl
  have h9v : (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 22) (.lit 4))).eval
      ((carved (cT 3)).envAt k gc st.data) = outP m + BitVec.ofNat 64 (16 * (1600 * 0 + jv gc)) := by
    rw [ev_r9 hargs'.2.2.1, Nat.mul_zero, Nat.zero_add]
    rfl
  refine At2H.walkAl hp hC rfl (fb_al hpre) wT3 (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callN hC hms (B := cM 0) (P' := IM0 m) t3Ok rfl
       (fun st1 hm hk hf hdf => msPre hpre hk (hH ▸ hf) hdf (At2H.rsp_at hC hm rfl (o := 8) (by decide +kernel))
         (h := 0) (j := jv gc) (by omega) (by simp only [jv] at hj' ⊢; omega)
         ((hm.regs .rdi (.var 18) (by decide +kernel)).trans hargs'.1) (hm.regs .rsi (.lit 32) (by decide +kernel))
         ((hm.regs .rdx _ (by decide +kernel)).trans (ev_frame hC rfl 64))
         (hm.regs .rcx (.lit 512) (by decide +kernel)) (hm.regs .r8 (.lit 8) (by decide +kernel))
         ((hm.regs .r9 _ (by decide +kernel)).trans h9v))
       (fun st1 st2 hm hf hq => ?_) st1 hl).mono fun st2 h => ⟨_, h, by auto_vc [jv]⟩
     have hsp := At2H.rsp_at hC hm rfl (o := 8) (by decide +kernel)
     have hdi := (hm.regs .rdi (.var 18) (by decide +kernel)).trans hargs'.1
     have hsi := hm.regs .rsi (.lit 32) (by decide +kernel)
     have hdx := (hm.regs .rdx _ (by decide +kernel)).trans (ev_frame hC rfl 64)
     have h8 := hm.regs .r8 (.lit 8) (by decide +kernel)
     have h9 := (hm.regs .r9 _ (by decide +kernel)).trans h9v
     have hf' := hH ▸ hf
     have hK := hH ▸ At2H.keepLeaf hC hm t3Off (writesWithin_limOf _)
     have hjj : jv gc < 1600 := hj'.2
     have hb1 : Bytes m st1.data.dmem (jv gc) 64 := by
       intro c hc p hp
       rw [bytes_copy hC rfl hm (by decide +kernel) t3Copy hc hp (by omega)]
       unfold srcOf
       split
       · exact hbytes' c hc p (by omega)
       · rw [htout' c hc (p - 16 * 3) (by omega)]
         congr 2
         omega
     have hnew := msOut hpre hf' (h := 0) (by omega) (by omega) hdi hsi hdx h8 h9 hb1 hq
     have hD1 := done_keep hpre hdone' (by omega) (by omega) fun a ha => hK _ (List.mem_singleton_self _) a ha
     have hD2 := done_ms hpre (h := 0) (n0' := jv gc + 64) (n1' := jv gc) (by omega) (by omega) hD1 (by omega)
       (by omega) (fun h' hh' x hx => by split at hx <;> omega) hsp h9 hq.2.1 hnew fun h' hh' x hx => by
         rcases Nat.lt_or_ge x (jv gc) with h1 | h1
         · exact .inl (by split <;> omega)
         · exact .inr ⟨by split at hx <;> omega, h1, by split at hx <;> omega⟩
     have hby : Bytes m st2.data.dmem (jv gc) 64 := fun c hc p hp =>
       (MapSums.memByte_same hq.2.1 (bytes_notMs hpre hsp (h := 0) (j := jv gc) (by omega) h9 (by omega))).trans
         (hb1 c hc p hp)
     have hb1' : ((carved (cT 3)).envAt k gc st.data).regions[1]? = some (MapSums.outA st1.data, 1024) := by
       show some (gc 27, 1024) = _
       rw [h27, show MapSums.outA st1.data = _ from h9]
     have hnw : NoWrap (MapSums.outA st1.data) 1024 := by
       have hon := hpre.oNw
       unfold NoWrap at *
       unfold MapSums.outA
       rw [h9, toNat_add_ofNat _ _ (by omega)]
       omega
     refine ⟨hq.2.1.mono fun a h => msFrame hpre hb0 hb1' hsp h hnw, hq.2.2, ?_⟩
     auto_vc [IM0, Args, jv]
     exact low8_merge _ _)
    (auto_no [jv]
     all_goals (have := hargs'.2.2.2.1; have := hj'.2)
     all_goals first | omega | (simp only [beq_iff_eq] at hc; auto_bv))

omit [XHostV] in
/-- `test $1, %bpl` on a byte whose low bit is set. -/
theorem and1_ne {x : BitVec 64} (h : low .W8 x = low .W8 (BitVec.ofNat 64 1)) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low8_ext8, h]
  decide

omit [XHostV] in
/-- The traps of half 1's slice bound: `out.len() >= 1600 + j + 64`. -/
theorem trap1 {x y : BitVec 64} (hx : 3200 ≤ x.toNat) (hy : y.toNat % 64 = 0 ∧ y.toNat < 1600)
    (h : ((x - (y + 1600#64)).toNat < (63#64).toNat ∨ (x - (y + 1600#64) == 63#64) = true) ∨
      x.toNat < (y + 1600#64).toNat) : False := by
  have e1 : (y + 1600#64).toNat = y.toNat + 1600 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (x - (y + 1600#64)).toNat = x.toNat - (y.toNat + 1600) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1]; omega), e1]
  simp only [beq_iff_eq] at h
  rcases h with (h | h) | h
  · rw [e2] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  · have := congrArg BitVec.toNat h
    rw [e2] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [e1] at h
    omega

theorem ev_r9' {env : Env} (h20 : env.vars 20 = outP m) :
    (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.bin .add .W64 (.var 22) (.lit 1600)) (.lit 4))).eval env =
      outP m + BitVec.ofNat 64 (16 * (1600 * 1 + (env.vars 22).toNat)) := by
  simp only [ev_bin, ev_var, ev_lit, ap_add, ap_shl, h20]
  have e : (env.vars 22 + BitVec.ofNat 64 1600) * BitVec.ofNat 64 (2 ^ (4 % 64)) =
      BitVec.ofNat 64 (16 * (1600 * 1 + (env.vars 22).toNat)) := by
    rw [show (2 : Nat) ^ (4 % 64) = 16 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]

/-- **Back from `map_sums` for half 0**: `out`'s chunk for half 1 carved, `map_sums` of half 1. -/
theorem m0Step (hp : Placed code k) (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (Ow m) (cM 0) (IM0 m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz (Ow m) (cM 1) (IM1 m) g' st2 ∧ jv g' = jv g) st := by
  have hI : IM0 m g st.data := hA.p
  obtain ⟨hargs, hctr, h26, -, hdone, hbytes⟩ := hI
  have hj := hargs.2.2.2.2
  have hn := hpre.n
  have hC := At2H.carveH hA 27 1024 0 (chunkX 1) (B := carved (cM 0)) (P' := ICv (IM0 m) 1 m) cMOk
    (by rw [heapH rfl hargs hpre]; rfl)
    (by
      auto_vc [chunkX]
      rw [hargs.2.2.1]
      refine chunk_in hpre ?_
      have := hj.2
      have := hj.1
      simp only [jv] at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)
    (by
      have e : ∀ j, 18 ≤ j → j ≤ 26 → carveG (cM 0) (carved (cM 0)) 27 (chunkX 1) ((cM 0).envAt k g st.data) j = g j :=
        fun j h1 h2 => by
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨
            j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
          all_goals auto_vc
      have e27 : carveG (cM 0) (carved (cM 0)) 27 (chunkX 1) ((cM 0).envAt k g st.data) 27 =
          (chunkX 1).eval ((cM 0).envAt k g st.data) := by auto_vc [chunkX]
      have hI := hA.p
      simp only [ICv, IM0, Args, jv] at hI ⊢
      rw [e 18 (by omega) (by omega), e 19 (by omega) (by omega), e 20 (by omega) (by omega), e 21 (by omega)
        (by omega), e 22 (by omega) (by omega), e 23 (by omega) (by omega), e 25 (by omega) (by omega),
        e 26 (by omega) (by omega), e27]
      refine ⟨hI, ?_⟩
      simp only [chunkX, ev_bin, ev_var, ev_lit, ap_add, ap_mul, vars_envAt, hI.1.2.2.1]
      refine congrArg (outP m + ·) ?_
      apply BitVec.eq_of_toNat_eq
      have := hI.1.2.2.2.2.2
      rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)
  have hIc := hC.p
  have hg22 : carveG (cM 0) (carved (cM 0)) 27 (chunkX 1) ((cM 0).envAt k g st.data) 22 = g 22 := by auto_vc
  generalize carveG (cM 0) (carved (cM 0)) 27 (chunkX 1) ((cM 0).envAt k g st.data) = gc at hC hIc hg22
  obtain ⟨⟨hargs', hctr', h26', hbit', hdone', hbytes'⟩, h27⟩ := hIc
  have hj' := hargs'.2.2.2.2
  have hjj : jv gc < 1600 := hj'.2
  have hH := heapH (c := carved (cM 0)) rfl (k := k) (g := gc) (d := st.data) hargs' hpre
  have hb0 := At2H.base0 hC rfl
  have h9v : (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.bin .add .W64 (.var 22) (.lit 1600)) (.lit 4))).eval
      ((carved (cM 0)).envAt k gc st.data) = outP m + BitVec.ofNat 64 (16 * (1600 * 1 + jv gc)) :=
    ev_r9' hargs'.2.2.1
  refine At2H.walkAl hp hC rfl (fb_al hpre) wM0 (by walk_ret) ?_
  have hb := and1_ne hbit'
  auto_leaves (auto_no [jv]; rw [hb] at hc; simp at hc) (auto_no [jv]; rw [hb] at hc; simp at hc)
    (refine fun st1 hl => (At2H.callN hC hms (B := cM 1) (P' := IM1 m) m0Ok rfl
       (fun st1 hm hk hf hdf => msPre hpre hk (hH ▸ hf) hdf (At2H.rsp_at hC hm rfl (o := 8) (by decide +kernel))
         (h := 1) (j := jv gc) (by omega) (by simp only [jv] at hj' ⊢; omega)
         ((hm.regs .rdi (.var 18) (by decide +kernel)).trans hargs'.1) (hm.regs .rsi (.lit 32) (by decide +kernel))
         ((hm.regs .rdx _ (by decide +kernel)).trans (ev_frame hC rfl 2112))
         (hm.regs .rcx (.lit 256) (by decide +kernel)) (hm.regs .r8 (.lit 8) (by decide +kernel))
         ((hm.regs .r9 _ (by decide +kernel)).trans h9v))
       (fun st1 st2 hm hf hq => ?_) st1 hl).mono fun st2 h => ⟨_, h, by auto_vc [jv]⟩
     have hsp := At2H.rsp_at hC hm rfl (o := 8) (by decide +kernel)
     have hdi := (hm.regs .rdi (.var 18) (by decide +kernel)).trans hargs'.1
     have hsi := hm.regs .rsi (.lit 32) (by decide +kernel)
     have hdx := (hm.regs .rdx _ (by decide +kernel)).trans (ev_frame hC rfl 2112)
     have h8 := hm.regs .r8 (.lit 8) (by decide +kernel)
     have h9 := (hm.regs .r9 _ (by decide +kernel)).trans h9v
     have hf' := hH ▸ hf
     have hK := hH ▸ At2H.keepLeaf hC hm m0Off (writesWithin_limOf _)
     have hb1 : Bytes m st1.data.dmem (jv gc) 64 := by
       intro c hc p hp
       rw [bytes_copy hC rfl hm (by decide +kernel) m0Keep hc hp (by omega)]
       unfold srcOf
       simp only [show p < 16 * 4 by omega, ↓reduceIte]
       exact hbytes' c hc p hp
     have hnew := msOut hpre hf' (h := 1) (by omega) (by omega) hdi hsi hdx h8 h9 hb1 hq
     have hD1 := done_keep hpre hdone' (by omega) (by omega) fun a ha => hK _ (List.mem_singleton_self _) a ha
     have hD2 := done_ms hpre (h := 1) (n0' := jv gc + 64) (n1' := jv gc + 64) (by omega) (by omega) hD1 (by omega)
       (by omega) (fun h' hh' x hx => by split at hx <;> omega) hsp h9 hq.2.1 hnew fun h' hh' x hx => by
         rcases Nat.lt_or_ge x (if h' = 0 then jv gc + 64 else jv gc) with h1 | h1
         · exact .inl h1
         · exact .inr ⟨by split at hx <;> split at h1 <;> omega, by split at h1 <;> omega, by split at hx <;> omega⟩
     have hb1' : ((carved (cM 0)).envAt k gc st.data).regions[1]? = some (MapSums.outA st1.data, 1024) := by
       show some (gc 27, 1024) = _
       rw [h27, show MapSums.outA st1.data = _ from h9]
     have hnw : NoWrap (MapSums.outA st1.data) 1024 := by
       have hon := hpre.oNw
       unfold NoWrap at *
       unfold MapSums.outA
       rw [h9, toNat_add_ofNat _ _ (by omega)]
       omega
     refine ⟨hq.2.1.mono fun a h => msFrame hpre hb0 hb1' hsp h hnw, hq.2.2, ?_⟩
     have e : ∀ j, 18 ≤ j → j ≤ 26 → gCH [] [] [] (carved (cM 0)) (cM 1)
         (relinE [] (carved (cM 0)).toCut (cM 1).toCut wM0.S2) ((carved (cM 0)).envAt k gc st.data) st2.data j =
           gc j := fun j h1 h2 => by
       obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨
         j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
       all_goals auto_vc
     simp only [IM1, Args, jv, e 18 (by omega) (by omega), e 19 (by omega) (by omega), e 20 (by omega) (by omega),
       e 21 (by omega) (by omega), e 22 (by omega) (by omega), e 23 (by omega) (by omega), e 26 (by omega) (by omega)]
     exact ⟨hargs', hctr', h26', hD2⟩)
    (clear h9v h27
     auto_no [jv]
     all_goals have h21 := hargs'.2.2.2.1
     all_goals first | exact trap1 (h21 ▸ hn) hj' (.inr hc.1) | exact trap1 (h21 ▸ hn) hj' (.inl hc.1))


omit [XHostV] in
theorem m1Off0 : offHeap (cM 1) (limOf wM1.S0) = true := by decide +kernel
omit [XHostV] in
theorem m1Off1 : offHeap (cM 1) (limOf wM1.S1) = true := by decide +kernel

end

end

end X86.Auto.Rows
