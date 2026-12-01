module

public import X86.Cfg.SpecWMapSumsKit

/-!
# `kernels::map_sums`, every step's writes confined: the maps' loop, `memset`, `transpose_bytes`

The pilot's `turn`, `quarter`, `toM`, `callT` over `wstep (Wt m)`: the walks write the frame (`covF`; a turn's walk by
`hwa`), `memset` and `transpose_bytes` parts of the frame (`hWs`, `hWt`).
-/

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- **A turn**: a trap is refuted; the next turn's head, or the last turn's exit (`h3`). -/
theorem turnW (hp : Placed code k) (hpre : Pre m) {o : Nat} (ho : o < 4) {S0 S1 S2 S3 : SState} {s3 : Stop}
    (hw : run code jumps [22, 46] 46 (cI o).S = some (lvI S0 S1 S2 S3 s3))
    (hwa : allWithin (run code jumps [22, 46] 46 (cI o).S) [(0, 0, 6472)] = true) (hv : vregsOk S2 = true)
    (hmem : S2.mem = []) (hok : edgeOk σC (cI o) (cI o) 2 S2 [] = true)
    (hret3 : ∀ (g : Nat → BitVec 64) (d : MachineData), Stop.RetOk ((cI o).envAt k g d) k s3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) {R : MachineState → Prop}
    (h3 : ∀ st', Leaf.Holds ((cI o).envAt k g st.data) k ⟨[(cC, false), (cB, false), (cA, false)], S3, s3⟩ st' →
      iOf g + 1 = nOf m → Eventually (wstep (Wt m)) R st') :
    Eventually (wstep (Wt m))
      (fun st' => R st' ∨ ∃ g', At k m 6472 (cI o) (XM m) (PI m o) g' st' ∧ iOf g' = iOf g + 1) st := by
  have hP := hA.p
  have hn := hpre.nums
  have hfx := hA.fixed
  have hb0 : ((cI o).envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hfx]; rfl
  refine hA.walkW hp hw ⟨trivial, trivial, trivial, hret3 g st.data, trivial⟩
    (allWithin_box hw hwa (r := 0) (lo := 0) (hi := 6472) hb0 (by decide) (covF hn))
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' hh => ?_, trivial⟩
  · have := cA_false hpre hP (ret := (Host.addrOf (k + (cI o).ret)).toBitVec)
    exact absurd (hc.1.symm.trans this) (by decide)
  · have := cB_false hpre hfx hP (ret := (Host.addrOf (k + (cI o).ret)).toBitVec)
    exact absurd (hc.1.symm.trans this) (by decide)
  · have hne : iOf g + 1 ≠ nOf m := fun h => by
      have := (cC_eq hfx hP hn hc.1).mpr h
      cases this
    have hi1 : iOf g + 1 < nOf m := by have := hP.lt; omega
    obtain ⟨hiq, t22, e20, e23, e24, e25⟩ := nextG hpre hfx hP hi1 (E := (cI o).envAt k g st.data) fun _ => rfl
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hA.wf hmem
    have e17 : gOf σC ((cI o).envAt k g st.data) 17 = Fb m :=
      (show gOf σC ((cI o).envAt k g st.data) 17 = g 17 from rfl).trans (fb17 hfx)
    have e9 : gOf σC ((cI o).envAt k g st.data) 9 = outA m :=
      (show gOf σC ((cI o).envAt k g st.data) 9 = g 9 from rfl).trans (out9 hfx)
    have e18 : gOf σC ((cI o).envAt k g st.data) 18 = g 18 := rfl
    have e21 : gOf σC ((cI o).envAt k g st.data) 21 = g 21 := rfl
    have hm8 : 8 * sOf m * (iOf g + 1) = 8 * (sOf m * (iOf g + 1)) := Nat.mul_assoc _ _ _
    have hPn : PI m o (gOf σC ((cI o).envAt k g st.data)) st'.data := by
      refine ⟨by rw [e18]; exact hP.q, by rw [hiq]; exact t22, by rw [hiq]; exact hi1, by rw [hiq]; exact e20,
        by rw [e21]; exact hP.rbp, by rw [hiq]; exact e23, by rw [hiq]; exact e24, by rw [hiq]; exact e25,
        fun f hf h hh p hp => ?_, fun r hr b hb t ht => by rw [hd]; exact hP.sums r hr b hb t ht⟩
      rw [hm'.vregs _ _ (vregsOk_at hv hf hh), hiq]
      exact accV_bit hpre ho hP hA.frame hf hh hp
    have hfr := fresh_head hpre ho hi1 e17 e9 (by rw [e24, hm8]) e25 o
    have h23 : gOf σC ((cI o).envAt k g st.data) 23 = gOf σC ((cI o).envAt k g st.data) 24 + BitVec.ofNat 64 32 := by
      rw [e23, e24, addr_add, show 32 + 8 * sOf m * (iOf g + 1) = 8 * sOf m * (iOf g + 1) + 32 by omega]
    have h21 : gOf σC ((cI o).envAt k g st.data) 21 + gOf σC ((cI o).envAt k g st.data) 22 =
        gOf σC ((cI o).envAt k g st.data) 25 + BitVec.ofNat 64 24 := by
      rw [e21, hP.rbp, e25]
      have e22 : gOf σC ((cI o).envAt k g st.data) 22 = BitVec.ofNat 64 (128 * (iOf g + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [t22, BitVec.toNat_ofNat]
        have := hn.M
        omega
      rw [e22, addr_add, addr_add, show 24 + 32 * o + 128 * (iOf g + 1) = 128 * (iOf g + 1) + 32 * o + 24 by omega]
    have hpc2 : st'.pc = Host.addrOf (k + (cI o).i) := hpc'
    have hal : ∀ q ∈ (cI o).aliases, q.1.eval ((cI o).envAt k (gOf σC ((cI o).envAt k g st.data)) st'.data) =
        ((cI o).envAt k (gOf σC ((cI o).envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
      aliases_head h23 h21
    have hX : ∀ a, XM m g a ∨ InLim ((cI o).envAt k g st.data) [] a → XM m (gOf σC ((cI o).envAt k g st.data)) a :=
      xm_nil
    have hnext : At k m 6472 (cI o) (XM m) (PI m o) (gOf σC ((cI o).envAt k g st.data)) st' :=
      hA.next hm' hpc2 hok hfr hal hX hPn
    exact .done _ (.inr ⟨_, hnext, hiq⟩)
  · have hl : iOf g + 1 = nOf m := (cC_eq hfx hP hn hh.2.1.1).mp rfl
    exact Eventually.monoW (h3 st' hh hl) fun _ h => .inl h

end

end

end X86.Pilot.MapSums

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- **The loop over the maps**: from any turn's head, the last turn's exit. -/
theorem quarterW (hp : Placed code k) (hpre : Pre m) {o : Nat} (ho : o < 4) {S0 S1 S2 S3 : SState} {s3 : Stop}
    (hw : run code jumps [22, 46] 46 (cI o).S = some (lvI S0 S1 S2 S3 s3))
    (hwa : allWithin (run code jumps [22, 46] 46 (cI o).S) [(0, 0, 6472)] = true) (hv : vregsOk S2 = true)
    (hmem : S2.mem = []) (hok : edgeOk σC (cI o) (cI o) 2 S2 [] = true)
    (hret3 : ∀ (g : Nat → BitVec 64) (d : MachineData), Stop.RetOk ((cI o).envAt k g d) k s3)
    {R : MachineState → Prop}
    (hexit : ∀ g st, At k m 6472 (cI o) (XM m) (PI m o) g st → ∀ st',
      Leaf.Holds ((cI o).envAt k g st.data) k (lf3 S3 s3) st' → iOf g + 1 = nOf m → Eventually (wstep (Wt m)) R st')
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) :
    Eventually (wstep (Wt m)) R st :=
  Sym.loop (tr := wstep (Wt m)) (Q := R) (fun nn st => ∃ g, nn = nOf m - iOf g ∧ At k m 6472 (cI o) (XM m) (PI m o) g
      st)
    (fun _ st ⟨g, hnn, hA⟩ => Eventually.monoW (turnW hp hpre ho hw hwa hv hmem hok hret3 hA (hexit g st hA)) fun _ h =>
      h.elim .inl fun ⟨g', hA', hi'⟩ => .inr ⟨_, by have := hA'.p.lt; omega, g', rfl, hA'⟩) ⟨g, rfl, hA⟩

end

end

end X86.Pilot.MapSums

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- **To `memset` and back**: the sums zero. -/
theorem toMW (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) (hpre : Pre m)
    :
    Eventually (wstep (Wt m)) (fun st => ∃ g, At k m 6472 cM (XM m) (PM m) g st) ⟨m, Host.addrOf k⟩ := by
  have hn := hpre.nums
  have hF := hn.F
  obtain ⟨hal, -⟩ := fb_al hpre
  have hwf : (cE.envAt k (fixedG m 6472) m).WF :=
    Env.wf_of ⟨⟨hpre.fMap, hpre.fNw⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.oF.symm)
  have hE := At.entry (X := XM m) (P := fun _ _ => True) (k := k) hwf trivial
  have hb0 : (cE.envAt k (fixedG m 6472) m).regions[0]? = some (Fb m, 6480) := rfl
  refine hE.walkW hp wE (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 6472) hb0 (by decide) (covF hn)) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_,
        trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hr := wE_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hr
  have hdi : Memset.dst st1.data = Fb m + BitVec.ofNat 64 4320 :=
    (hm1.regs .rdi (.ptr 0 4320) r1).trans (eval_ptr hb0 4320)
  have hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 4312 :=
    (hm1.regs .rsp (.ptr 0 4312) r2).trans (eval_ptr hb0 4312)
  have hdx : Memset.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx (.lit 1024) r3]
    rfl
  have hsi : st1.data.regs.get64 .rsi = 0#64 := hm1.regs .rsi (.lit 0) r4
  have hz : Memset.zone st1.data = Fb m + BitVec.ofNat 64 4272 := by
    unfold Memset.zone
    rw [hsp, fb_sub (by omega) (by omega)]
  have hpm : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (hm1.df.trans rfl).trans hpre.df⟩
    · rw [hdi, hdx]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hdi, hdx]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hz]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hz]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hdi, hdx, hz]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · rw [hsp, toN (by omega)]; omega
  have hWs : ∀ p, Memset.Wt st1.data p → Wt m p := by
    rintro p (h | h)
    · rw [hdi, hdx] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact .inl (inRange_of_nat (by omega) (by omega) (by omega))
    · rw [hz] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact .inl (inRange_of_nat (by omega) (by omega) (by omega))
  refine Eventually.monoW (hE.callW (X' := XM m) (P' := PM m) hm1 hpc1 hms hpm hWs (clim := [(0, 4272, 4312), (0, 4320,
      5344)])
    (fun d2 hq => ⟨?_, hq.2.2.2⟩) rfl okM fun st2 hq =>
      ⟨fresh_none (by decide), fun q hq => absurd hq (by simp [cM]), ?_, ?_⟩) fun st2 h => ⟨_, h⟩
  · refine hq.2.2.1.mono fun a h => ?_
    rcases h with h | h
    · rw [hdi, hdx] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 4320) (hi := 5344) (by simp) hb0 h1 (by omega)
    · rw [hz] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 4272) (hi := 4312) (by simp) hb0 h1 (by omega)
  · exact xm_frame3 hb0 hn (by decide) (by decide)
  · intro j hj
    have h := congrArg (fun l => l[j]?) hq.1
    simp only [bytesOf, hdi, hdx, List.getElem?_map, List.getElem?_range hj, List.getElem?_replicate, hj,
      ite_true, Option.map_some, Option.some.injEq] at h
    unfold VecBytes.memByte
    rw [addr_add] at h
    rw [h]
    unfold Memset.byte
    rw [show reg st1.data .rsi = 0#64 from hsi]
    rfl

/-- **`transpose_bytes`**: with every row's sums in the frame, its columns. -/
theorem callTW (hpre : Pre m) (htb : SpecW (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Wt TransposeBytes.Post)
    {A : Cut}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 A (XM m) P g st) (hb0 : (A.envAt k g st.data).regions[0]? = some (Fb m, 6480))
    {S : SState} {st1 : MachineState} (hm1 : Match (A.envAt k g st.data) S st1.data)
    (hpc1 : Stop.Ok (A.envAt k g st.data) k st1 (.call tbL 96)) (htbS : tbOk S = true)
    {lim : List (Nat × Nat × Nat)} (hok : callOk [] [] A cT 2 S lim climT = true)
    (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 6472)) = true)
    (hrows : ∀ r < 16, ∀ b < 64, ∀ t < 8,
      (memByte st1.data.dmem (Fb m + BitVec.ofNat 64 (4320 + 64 * r + b))).getLsbD t = sumBit m (nOf m) r b t) :
    Eventually (wstep (Wt m)) (fun st2 => ∃ g', At k m 6472 cT (XM m) (PT m) g' st2) st1 := by
  have hn := hpre.nums
  have hF := hn.F
  have hO := hn.O
  have hr := htbS
  simp only [tbOk, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨r1, r2⟩, r3⟩ := hr
  have hww : writesWithin S lim = true := by
    simp only [callOk, Bool.and_eq_true] at hok
    exact hok.2
  have hrow : TransposeBytes.rowsOf st1.data = Fb m + BitVec.ofNat 64 4320 :=
    (hm1.regs .rsi _ r1).trans (eval_ptr hb0 4320)
  have hout : TransposeBytes.outOf st1.data = Fb m + BitVec.ofNat 64 5376 :=
    (hm1.regs .rdi _ r2).trans (eval_ptr hb0 5376)
  have hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 4312 := (hm1.regs .rsp _ r3).trans (eval_ptr hb0 4312)
  have hW : TransposeBytes.W st1.data = Fb m + BitVec.ofNat 64 8 := by
    unfold TransposeBytes.W
    rw [hsp, fb_sub (by omega) (by omega)]
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm1.kept hA.wf)
  have hso : SameOutside m.dmem st1.data.dmem (fun a => XM m g a ∨ InLim (A.envAt k g st.data) lim a) :=
    hA.frame.trans (hA.leaf hm1 hww).2
  have hkeep : ∀ {T : BitVec 64} {n : Nat}, Apart T n (Fb m) 6480 → Apart T n (outA m) 1024 → NoWrap T n →
      ∀ i < n, st1.data.dmem.get? (T + BitVec.ofNat 64 i) = m.dmem.get? (T + BitVec.ofNat 64 i) := by
    intro T n h1 h2 h3 i hi
    refine hso _ fun h => ?_
    unfold Apart NoWrap at *
    have ht : (T + BitVec.ofNat 64 i).toNat = T.toNat + i := toN (by omega)
    rcases xm_frame3 (g' := g) hb0 hn hlim (by decide : ([] : List (Nat × Nat × Nat)).all _ = true) _
      (h.elim .inl fun h => .inr (.inl h)) with h | h
    · rw [inRange_iff (by omega)] at h
      omega
    · rw [inRange_iff (by omega)] at h
      omega
  have hpc : TransposeBytes.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp, toN (by omega)]; omega
    · rw [hW]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hW]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hrow]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hrow]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hout]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hout]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hrow, hW]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · rw [hout, hW]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · intro i hi
      rw [hkeep hpre.t1F hpre.t1O hpre.t1Nw i hi]
      exact hpre.t1At i hi
    · exact hpre.t1Nw
    · exact hpre.t1Al
    · rw [hW]; have := hpre.t1F; unfold Apart at this ⊢; rw [toN (by omega)]; omega
    · intro i hi
      rw [hkeep hpre.t2F hpre.t2O hpre.t2Nw i hi]
      exact hpre.t2At i hi
    · exact hpre.t2Nw
    · rw [hW]; have := hpre.t2F; unfold Apart at this ⊢; rw [toN (by omega)]; omega
    · exact hpre.t12
    · exact (hm1.df.trans hA.df).trans hpre.df
  have hWt : ∀ p, TransposeBytes.Wt st1.data p → Wt m p := by
    rintro p (h | h)
    · rw [hout] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact .inl (inRange_of_nat (by omega) (by omega) (by omega))
    · rw [hW] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact .inl (inRange_of_nat (by omega) (by omega) (by omega))
  refine Eventually.monoW (hA.callW (X' := XM m) (P' := PT m) hm1 hpc1 htb hpc hWt (clim := climT) (fun d2 hq => ⟨?_,
      hq.2.2⟩) rfl hok
    fun st2 hq => ⟨fresh_none (by decide), fun q hq => absurd hq (by simp [cT]), xm_frame3 hb0 hn hlim (by decide),
      ?_⟩) fun st2 h => ⟨_, h⟩
  · refine hq.2.1.mono fun a h => ?_
    rcases h with h | h
    · rw [hout] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 5376) (hi := 6400) (by simp [climT]) hb0 h1 (by omega)
    · rw [hW] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 8) (hi := 4312) (by simp [climT]) hb0 h1 (by omega)
  · intro nn hnn b hb t ht
    have h := hq.1 nn hnn b hb
    rw [hout, hrow, addr_add, addr_add] at h
    rw [show 5376 + 16 * nn + b = 5376 + (16 * nn + b) by omega, h,
      show 4320 + (64 * b + nn) = 4320 + 64 * b + nn by omega]
    exact hrows b hb nn hnn t ht

end

end

end X86.Pilot.MapSums
