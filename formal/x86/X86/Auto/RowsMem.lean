module

public import X86.Auto.RowsCallees

/-!
# `PackFold::rows`: the frame's and `out`'s bytes through leaves and calls
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {m : MachineData}

omit [XHostV] in
theorem inLim0 {env : Env} {lim : List (Nat × Nat × Nat)} {r lo hi : Nat} (hq : (r, lo, hi) ∈ lim) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {a : BitVec 64} (h1 : b.toNat + lo ≤ a.toNat)
    (h2 : a.toNat < b.toNat + hi) : InLim env lim a :=
  ⟨_, hq, b, sz, hb, h1, h2⟩

theorem inOw (hpre : Pre m) {a : BitVec 64} (h1 : (rspOf m).toNat - 11752 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m).toNat - 5288) : InOuter (Ow m) a := by
  have := w_nat hpre
  have := r_nat hpre
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [inRange_iff (by simp only; omega)]
  simp only
  omega

/-- What `transpose_bytes` writes, as the call's ranges. -/
theorem tbFrame (hpre : Pre m) {env : Env} (hb : env.regions[0]? = some (FB m, 5296)) {d : MachineData}
    (hsp : rspOf d = FB m + BitVec.ofNat 64 8) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 4192) {a : BitVec 64}
    (h : InRange (TransposeBytes.outOf d) 1024 a ∨ InRange (TransposeBytes.W d) 4304 a) :
    InLim env climT a ∨ InOuter (Ow m) a := by
  have := r_nat hpre
  have hF := fb_nat hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  rcases h with h | h
  · unfold TransposeBytes.outOf at h
    rw [hdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact .inl (inLim0 (List.mem_cons_self ..) hb (by omega) (by omega))
  · unfold TransposeBytes.W at h
    rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    by_cases ha : a.toNat < (rspOf m).toNat - 5288
    · exact .inr (inOw hpre (by omega) ha)
    · exact .inl (inLim0 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hb (by omega) (by omega))

/-- What `map_sums` writes, as the call's ranges: `out`'s chunk is region 1. -/
theorem msFrame (hpre : Pre m) {env : Env} (hb : env.regions[0]? = some (FB m, 5296)) {d : MachineData}
    (hb1 : env.regions[1]? = some (MapSums.outA d, 1024)) (hsp : rspOf d = FB m + BitVec.ofNat 64 8)
    {a : BitVec 64} (h : InRange (MapSums.Fb d) 6472 a ∨ InRange (MapSums.outA d) 1024 a)
    (hnw : NoWrap (MapSums.outA d) 1024) : InLim env climM a ∨ InOuter (Ow m) a := by
  have := r_nat hpre
  have hF := fb_nat hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  rcases h with h | h
  · unfold MapSums.Fb at h
    rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    by_cases ha : a.toNat < (rspOf m).toNat - 5288
    · exact .inr (inOw hpre (by omega) ha)
    · exact .inl (inLim0 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hb (by omega) (by omega))
  · rw [inRange_iff hnw] at h
    exact .inl (inLim0 (List.mem_cons_self ..) hb1 (by omega) (by omega))

/-- `out`'s rows kept where `out`'s bytes are. -/
theorem done_keep (hpre : Pre m) {d d' : DataMem} {n0 n1 : Nat} (h : Done m d n0 n1) (hn0 : n0 ≤ 1600)
    (hn1 : n1 ≤ 1600) (hk : ∀ a, InRange (outP m) (16 * outN m) a → d'.get? a = d.get? a) : Done m d' n0 n1 := by
  intro hh hh2 x hx b hb
  have hn := hpre.n
  have hon := hpre.oNw
  unfold NoWrap at hon
  rw [← h hh hh2 x hx b hb]
  unfold VecBytes.memByte
  rw [hk _ (by
    rw [inRange_iff hon, toNat_add_ofNat _ _ (by split at hx <;> omega)]
    split at hx <;> omega)]

/-- `transpose_bytes`' writes miss `bytes`. -/
theorem bytes_notTb (hpre : Pre m) {d : MachineData} (hsp : rspOf d = FB m + BitVec.ofNat 64 8)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 4192) {o : Nat} (ho : 64 ≤ o ∧ o < 4160) :
    ¬(InRange (TransposeBytes.outOf d) 1024 (FB m + BitVec.ofNat 64 o) ∨
      InRange (TransposeBytes.W d) 4304 (FB m + BitVec.ofNat 64 o)) := by
  have := r_nat hpre
  have := fb_nat hpre
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have ha : (FB m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5288 + o := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  rintro (h | h)
  · unfold TransposeBytes.outOf at h
    rw [hdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), ha] at h
    omega
  · unfold TransposeBytes.W at h
    rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), ha] at h
    omega

/-- A byte of `bytes` after a leaf whose copies `copyOk` decides. -/
theorem bytes_copy {k : Nat} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {S : SState} (hA : At2H k m fsz (Ow m) A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st1.data) (hS : S.regions[0]? = some 5296) {kk n : Nat}
    (hc : copyOk kk n S = true) {c p : Nat} (hcl : c < 64) (hp : p < n) (hn : n ≤ 64) :
    memByte st1.data.dmem (FB m + BitVec.ofNat 64 (64 + 64 * c + p)) =
      memByte st.data.dmem (FB m + BitVec.ofNat 64 (srcOf kk c p)) := by
  have h := List.all_eq_true.mp hc c (List.mem_range.mpr hcl)
  have h := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  have hb := Env.base_eq (At2H.base0 hA hr0)
  have e := region_moved hm hA.wf hS (o := 64 + 64 * c + p) (by omega) (f := 16) (r' := 0) (o' := srcOf kk c p)
    fun t ht => by simpa using List.all_eq_true.mp h t (List.mem_range.mpr ht)
  rw [hb] at e
  exact e

end

end

end X86.Auto.Rows
