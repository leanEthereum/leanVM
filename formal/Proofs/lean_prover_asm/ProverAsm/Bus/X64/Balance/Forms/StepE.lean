module

public import ProverAsm.Bus.X64.Balance.Forms.StepZ

/-!
# `prove_balance`'s forms: the end of a side

After table 5's `memset` (`cZ s 5`, `PZ s 5`) the leaf zeroes the coefficients' last element and writes table 5's
`BusForm`; the five tables before are the cut's words (`blockW 5`), which the leaf keeps (`wordsChk`). So the side
is finished (`side_done`: its six tables `FormOk` from the words, `formOk_of_words`). Then sides 0 and 1 call
`malloc(432)` for the next side's forms' block (`malloc_cM`, to `cM (s + 1)` with `PM (s + 1)`), and side 2 reaches
the sides loop's head (`edge_cD`, `cD 0` with `PD`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- Table `t`'s form's words: in region 8, 8 bytes each, within the table's 72 bytes. -/
theorem formW_spec (t : Nat) (cv : Sym) :
    ∀ w ∈ formW t cv, w.r = 8 ∧ w.n = 8 ∧ 72 * t ≤ w.off ∧ w.off + 8 ≤ 72 * t + 72 := by
  intro w hw
  simp only [formW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩

/-- **A finished table from its words**: the nine words of `formW t cv` in memory at `b`. -/
theorem formOk_of_words [Kraken.Labels] {env : Env} {d : DataMem} {b : BitVec 64} {t : Nat} (ht : t < 6)
    {cv : Sym} (h : ∀ w ∈ formW t cv, ∀ i < 8,
      d.get? (b + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i)) :
    FormOk d b t (cv.eval env) := by
  have hu : ∀ w ∈ formW t cv, UsizeAt d (off b w.off) (w.v.eval env).toNat := fun w hw =>
    usizeAt_of_bytes fun i hi => by rw [addr_add]; exact h w hw i hi
  have hv : ∀ o n, (⟨8, o, 8, .lit n⟩ : Write) ∈ formW t cv → n ≤ 137 → UsizeAt d (off b o) n :=
    fun o n hm hn => by
      have := hu _ hm
      rwa [show ((Sym.lit n).eval env).toNat = n by
        show (BitVec.ofNat 64 n).toNat = n
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]] at this
  have hw := (wd_pos ht).2
  refine ⟨hv _ _ (by simp [formW]) hw, hu ⟨8, 72 * t + 8, 8, cv⟩ (by simp [formW]), hv _ _ (by simp [formW]) hw,
    hv _ _ (by simp [formW]) (by omega), hv _ _ (by simp [formW]) (by omega), fun j hj => ?_⟩
  interval_cases j
  · exact hv (72 * t + 40) 0 (by simp [formW]) (by omega)
  · exact hv (72 * t + 48) 0 (by simp [formW]) (by omega)
  · exact hv (72 * t + 56) 0 (by simp [formW]) (by omega)
  · exact hv (72 * t + 64) 0 (by simp [formW]) (by omega)

/-- The finished sides, among more blocks. -/
theorem SidesOk.mono {d : DataMem} {L L' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {s : Nat}
    (h : SidesOk d L g s) (hL : ∀ x ∈ L, x ∈ L') : SidesOk d L' g s := fun s' hs' =>
  let ⟨hb, hal, ht⟩ := h s' hs'
  ⟨hL _ hb, hal, fun t' ht' => let ⟨p, hc, hf⟩ := ht t' ht'; ⟨p, ⟨hL _ hc.1, hc.2⟩, hf⟩⟩

/-- The current side's finished tables, among more blocks. -/
theorem CurOk.mono {d : DataMem} {L L' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {t : Nat}
    (h : CurOk d L g t) (hL : ∀ x ∈ L, x ∈ L') : CurOk d L' g t := fun t' ht' =>
  ⟨hL _ (h t' ht').1, (h t' ht').2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **Side `s` finished** after the leaf from `cZ s 5`: the older sides and side `s` (its forms' block, ghost
`78 + s`), among the blocks `L`, in the leaf's memory. -/
theorem side_done (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ s 5) (PZ rt S σ0 m0 a X s 5) g st)
    {σ : RtState} {Lt Lo : List (BitVec 64 × Nat)}
    (hs : StateOk rt S σ0 m0 a X σ (((g 200, 24 * wd 5) :: Lt ++ [(g (78 + s), 432)]) ++ Lo) g st.data)
    (hside : SidesOk st.data.dmem Lo g s) (hb16 : (g (78 + s)).toNat % 16 = 0) (hcur : CurOk st.data.dmem Lt g 5)
    (hal8 : (g 200).toNat % 8 = 0) (hnz : g 200 ≠ 0)
    (hby : BytesAt st.data.dmem (g 200) (List.replicate (24 * wd 5 - 24) 0))
    {Sy : SState} (hm : Match ((cZ s 5).envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk (cZ s 5) entryRs lim = true)
    (hz : zeroOrKeep Sy 9 (24 * wd 5) (24 * wd 5 - 24) = true)
    (hf : wordsChk Sy true (blockW 5) = true ∧ wordsChk Sy false (formW 5 (.ptr 9 0)) = true) :
    SidesOk st'.data.dmem (((g 200, 24 * wd 5) :: Lt ++ [(g (78 + s), 432)]) ++ Lo) g (s + 1) := by
  set env := (cZ s 5).envAt k g st.data
  set blk := (g (78 + s), 432)
  set cb := (g 200, 24 * wd 5)
  have hargs := hA.p.2.1
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hB := hs.2.2.2.1
  have hrs : (cZ s 5).rs = rsBlk s ++ [(200, 24 * wd 5)] := rfl
  have hb8 : env.regions[8]? = some (g (78 + s), 432) := by
    show ((cZ s 5).regions g)[8]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by rw [rsBlk_length]; omega), rsBlk_8]
    rfl
  have hb9 : env.regions[9]? = some (g 200, 24 * wd 5) := by
    show ((cZ s 5).regions g)[9]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_right (by rw [rsBlk_length]), rsBlk_length]
    rfl
  -- the leaf keeps the older blocks
  have hp2 : (Lt ++ [blk] ++ Lo).Perm (blk :: (Lt ++ Lo)) := by
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  have hK := leaf_keep h hS hA (Lw := [cb, blk])
    (regOk_blk h hA hrs rfl h29 (by simp [blk]) fun x hx => by simp only [List.mem_singleton] at hx; simp [hx, cb])
    (hB.perm (List.Perm.cons cb hp2)) hm hw hl
  have hnw : ∀ x ∈ (cb :: Lt ++ [blk]) ++ Lo, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hsub : ∀ x ∈ Lt ++ Lo, x ∈ (cb :: Lt ++ [blk]) ++ Lo := fun x hx => by
    simp only [List.mem_append] at hx; rcases hx with hx | hx <;> simp [hx]
  have hagK : ∀ {K : List (BitVec 64 × Nat)}, (∀ y ∈ K, y ∈ Lt ++ Lo) →
      ∀ q, InBlk K q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun hK' q hq => hK q (hq.mono hK')
  have hLo := hside.keep (fun x hx => hnw x (hsub x (List.mem_append_right _ hx)))
    (hagK fun y hy => List.mem_append_right _ hy) fun _ _ => rfl
  have hLt := hcur.keep (fun x hx => hnw x (hsub x (List.mem_append_left _ hx)))
    (hagK fun y hy => List.mem_append_left _ hy) fun _ _ => rfl
  -- table `t`'s words after the leaf
  have hword : ∀ (keep : Bool) (ws : List Write), wordsChk Sy keep ws = true → ∀ (t : Nat), t < 6 →
      ∀ cv, (∀ w ∈ formW t cv, w ∈ ws) → (keep = true → ∀ w ∈ formW t cv, w ∈ (cZ s 5).words) →
      ∀ w ∈ formW t cv, ∀ i < 8, st'.data.dmem.get? (g (78 + s) + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval env) i) := by
    intro keep ws hc t ht cv hin hkw w hw i hi
    obtain ⟨hr, hn, -, ho⟩ := formW_spec t cv w hw
    refine word_after hm hc (hin w hw) (by rw [hr]; exact hb8) (by omega) (fun hk i hi => ?_) i (by omega)
    have := hA.m.known w (hkw hk w hw) i hi
    rwa [hr, Env.base_eq hb8] at this
  intro s' hs'
  rcases Nat.lt_or_ge s' s with hlt | hge
  · exact (hLo.mono fun x hx => by simp [hx]) s' hlt
  rw [show s' = s by omega]
  refine ⟨by simp [blk], hb16, fun t' ht' => ?_⟩
  rcases Nat.lt_or_ge t' 5 with hlt | hge
  · refine ⟨g (210 + t'), (hLt.mono fun x hx => by simp [hx]) t' hlt, ?_⟩
    have := formOk_of_words (env := env) (by omega) (cv := .var (210 + t'))
      (hword true (blockW 5) hf.1 t' (by omega) _
        (fun w hw => List.mem_flatMap.mpr ⟨t', List.mem_range.mpr hlt, hw⟩)
        fun _ w hw => by
          show w ∈ blkW s 5
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t', List.mem_range.mpr hlt, hw⟩))
    exact this
  · obtain rfl : t' = 5 := by omega
    have hp : (Sym.ptr 9 0).eval env = g 200 := by
      show env.base 9 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb9, BitVec.ofInt_ofNat, BitVec.add_zero]
    refine ⟨g 200, ⟨by simp [cb], hnz, hal8, zero_bytes hm hb9 le_rfl hby hz⟩, ?_⟩
    have := formOk_of_words (env := env) (by omega) (cv := .ptr 9 0)
      (hword false _ hf.2 5 (by omega) _ (fun w hw => hw) fun hk => absurd hk (by decide))
    rwa [hp] at this

/-- The forms' block, region 8 of `cZ s t`. -/
theorem cZ_b8 {s t : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    ((cZ s t).envAt k g d).regions[8]? = some (g (78 + s), 432) := by
  show ((cZ s t).regions g)[8]? = _
  rw [Cut.regions_get, show (cZ s t).rs = rsBlk s ++ [(200, 24 * wd t)] from rfl,
    List.getElem?_append_left (by rw [rsBlk_length]; omega), rsBlk_8]
  rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **Side `s`'s end, then the next side's `malloc(432)`** (`s` 0 or 1): from `cZ s 5` with `PZ s 5`, the side
finished, to `cM (s + 1)` with `PM (s + 1)`. -/
theorem malloc_cM (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    {s : Nat} (hs2 : s < 2) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ s 5) (PZ rt S σ0 m0 a X s 5) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match ((cZ s 5).envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok ((cZ s 5).envAt k g st.data) k st1 (.call l i)) (hl : l = "malloc")
    (hi : (cM (s + 1)).i = i)
    (hok : callChk [(78 + s, .ptr 8 0)] [(.rax, 201)] (cZ s 5) (cM (s + 1)) 8 Sy (limZ 5) [(.rdi, .lit 432)] = true)
    (hz : zeroOrKeep Sy 9 (24 * wd 5) (24 * wd 5 - 24) = true)
    (hf : wordsChk Sy true (blockW 5) = true ∧ wordsChk Sy false (formW 5 (.ptr 9 0)) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM (s + 1))
      (PM rt S σ0 m0 a X (s + 1)) g st2) st1 := by
  subst hl
  have hS : fsz ≤ S := by omega
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hb16, Lt, hLc, hcur, hal8, hnz, hby⟩ := hA.p
  subst hLc
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hreg : RegOk σ0 S m0 (cZ s 5) entryRs g (((g 200, 24 * wd 5) :: Lt ++ [(g (78 + s), 432)]) ++ Lo) :=
    regOk_blk h hA rfl rfl h29 (by simp) (by simp)
  obtain ⟨hw, hlo⟩ := callChk_parts hok
  have hdone := side_done h hS hA hs hside hb16 hcur hal8 hnz hby hm hw hlo hz hf
  have hrdi : (reg st1.data .rdi).toNat = 432 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (callChk_arg hok (v := .lit 432) List.mem_cons_self)]
    rfl
  have hcM : (cM (s + 1)).rs = rsSp := by
    show (if s + 1 = 0 then c0.rs else rsSp) = rsSp
    split <;> first | omega | rfl
  have hcMa : (cM (s + 1)).aliases = spA := by
    show (if s + 1 = 0 then [] else spA) = spA
    split <;> first | omega | rfl
  refine (alloc_step h hSr hA rfl hdf hreg hs hm hpc (hmal σ)
    (fun h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 432) (by decide) (al := MallocAligned 432)
    (fun d2 hq => by rw [hrdi] at hq; exact hq) hi hok
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact Nat.le_add_right _ _) (by decide)
    (fun _ => fresh2_none (by rw [hcM]; decide))
    (fun _ q hq => spA_ok (by rw [hcM]; rfl) q (by rwa [hcMa] at hq)) rfl ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ1 hs2 hX2 hkeep hal hdf2
  have hg2 : ∀ s' < s + 1, gC [(78 + s, .ptr 8 0)] [(.rax, 201)] [] ((cZ s 5).envAt k g st.data) st2.data
      (78 + s') = g (78 + s') := fun s' hs' => by
    rcases Nat.lt_or_ge s' s with hlt | hge
    · exact gC_keep (by omega) (fun q hq he => by rw [List.mem_singleton.mp hq] at he; simp only at he; omega) _ _
    · rw [show s' = s by omega, gC_set (by omega) (v := .ptr 8 0) (by simp [List.lookup])]
      show ((cZ s 5).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq cZ_b8, BitVec.ofInt_ofNat, BitVec.add_zero]
  refine ⟨hdf2, ArgsG.keepX hargs hX2, σ1, got (reg st2.data .rax) 432,
    ((g 200, 24 * wd 5) :: Lt ++ [(g (78 + s), 432)]) ++ Lo, hs2,
    hdone.keep (fun x hx => (hs.2.2.2.1.2 x hx).2.1.2.1) hkeep hg2, by rw [gC_res], by
      rw [gC_res]; exact malloc_align16 hal⟩

/-- **Side 2's end, to the sides loop's head**: from `cZ 2 5` with `PZ 2 5`, the three sides finished and the claims'
`Vec` empty, at `cD 0` with `PD`. `halign` is `alignD`'s facts at a cut whose region 0 is the frame. -/
theorem edge_cD (halign : ∀ {c : Cut2} {g : Nat → BitVec 64} {d : MachineData},
      (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) →
      ∀ q ∈ alignD, (q.1.eval (c.envAt k g d)).toNat < q.2)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 5) (PZ rt S σ0 m0 a X 2 5) g st)
    {Sy : SState} (hm : Match ((cZ 2 5).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cD 0).i))
    (hok : edgeChk [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)] (cZ 2 5) (cD 0) 7 Sy (limZ 5) = true)
    (hz : zeroOrKeep Sy 9 (24 * wd 5) (24 * wd 5 - 24) = true)
    (hf : wordsChk Sy true (blockW 5) = true ∧ wordsChk Sy false (formW 5 (.ptr 9 0)) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD 0) (PD rt S σ0 m0 a X)
      (gOf [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)] ((cZ 2 5).envAt k g st.data)) st' := by
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hb16, Lt, hLc, hcur, hal8, hnz, hby⟩ := hA.p
  subst hLc
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hreg : RegOk σ0 S m0 (cZ 2 5) entryRs g (((g 200, 24 * wd 5) :: Lt ++ [(g (78 + 2), 432)]) ++ Lo) :=
    regOk_blk h hA rfl rfl h29 (by simp) (by simp)
  simp only [edgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨he2, hcov⟩, hl⟩ := hok
  have hw : writesWithin Sy (limZ 5) = true := by
    have he := he2
    unfold edgeOk2 at he
    simp only [Bool.and_eq_true] at he
    exact he.1.1.2
  have hdone := side_done h hS hA hs hside hb16 hcur hal8 hnz hby hm hw hl hz hf
  have hgx := gOf_x (σ := [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)]) (by decide)
    ((cZ 2 5).envAt k g st.data)
  have hg : ∀ s' < 2 + 1, gOf [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)]
      ((cZ 2 5).envAt k g st.data) (78 + s') = g (78 + s') := fun s' hs' => by
    interval_cases s'
    · rfl
    · rfl
    · show ((cZ 2 5).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq cZ_b8, BitVec.ofInt_ofNat, BitVec.add_zero]
  refine hA.next hm hpc he2 (fresh2_none (by decide))
    (fun q hq => by rw [show (cD 0).aliases = [] from rfl] at hq; cases hq) (halign ?_)
    (fun x hx => cov_blk (fun _ _ => rfl) hreg (fun q hq => (blk_byte hs.2.2.2.1 hq).1) hcov x hx)
    ⟨hm.df.trans hdf, ArgsG.keepX hargs hgx, σ, [], _, StateOk.leaf h hS hA hreg hs hm hw hl hgx,
      hdone.keep (fun x hx => (hs.2.2.2.1.2 x hx).2.1.2.1) (fun _ _ => rfl) hg, rfl, rfl, rfl, rfl⟩
  show ((cD 0).regions _)[0]? = _
  rw [Cut.regions_get, show (cD 0).rs[0]? = some (17, fsz + 72) from rfl, Option.map_some,
    show gOf [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)] ((cZ 2 5).envAt k g st.data) 17 = g 17
      from rfl, base17 hA]

/-! ## Each walk -/

/-- Side 0's end, then side 1's `malloc`. -/
theorem step_cZ05 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 5) (PZ rt S σ0 m0 a X 0 5) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 1)
      (PM rt S σ0 m0 a X 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ05 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => malloc_cM (s := 0) hmal hSr h (by decide) hA hm hpc rfl rfl wZ05_ok wZ05_z wZ05_f, trivial⟩

/-- Side 1's end, then side 2's `malloc`. -/
theorem step_cZ15 (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 5) (PZ rt S σ0 m0 a X 1 5) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cM 2)
      (PM rt S σ0 m0 a X 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ15 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => malloc_cM (s := 1) hmal hSr h (by decide) hA hm hpc rfl rfl wZ15_ok wZ15_z wZ15_f, trivial⟩

/-- **Side 2's end, to the sides loop's head** `cD 0` with `PD`. -/
theorem step_cZ25 (hp : Placed code k) (halign : ∀ {c : Cut2} {g : Nat → BitVec 64} {d : MachineData},
      (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) →
      ∀ q ∈ alignD, (q.1.eval (c.envAt k g d)).toNat < q.2)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 5) (PZ rt S σ0 m0 a X 2 5) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cD 0)
      (PD rt S σ0 m0 a X) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ25 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, edge_cD halign h hS hA hm hpc wZ25_ok wZ25_z wZ25_f⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
