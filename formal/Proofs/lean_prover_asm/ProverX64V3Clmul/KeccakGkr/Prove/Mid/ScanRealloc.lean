module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPushB
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanGrowG
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanLoopG
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Witness::prove`'s slot scans: phase `b`'s growth by `realloc` (x86-64)

A full `Vec` of table `t` grows (`RawVec::grow_amortized`, inlined): `realloc(buf, 8 · 2 cap)`
through its GOT slot (`callq *realloc@GOTPCREL(%rip)`), the new capacity `growCap cap = 2 cap`
(ghost `78`), the result (ghost `77`) null or the new block, which replaces the old one among the
run's blocks and holds the slots (`ReallocSpec`).

- `dCap_eval`, `growCap_eval`: the code's doubling;
- `RtPost.monoG`: a call's post with a bigger gift;
- `usizesAt_moved`: `usize`s at a new address holding the old one's bytes;
- `realloc_stepB`: the call, to `c398` (`c564`) with `PRe`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW)
open ProverX64V3Clmul.Trace (eval_load ofNat_toNat')

public section

variable [Kraken.Labels]

/-- The doubling before its floor `4`: `cap + cap`, `cap` nonzero. -/
theorem dCap_eval {env : Env} {j a : Nat} (h : env.vars j = BitVec.ofNat 64 a) (ha0 : a ≠ 0)
    (ha : 2 * a < 2 ^ 64) :
    (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)) (.lit 1)
      (.bin .add .W64 (.var j) (.var j))).eval env = BitVec.ofNat 64 (2 * a) := by
  have hz := zero_cond (x := .var j) (env := env) (a := a) h (by omega)
  have hadd : (Sym.bin .add .W64 (.var j) (.var j)).eval env = BitVec.ofNat 64 (2 * a) := by
    show BinOp.apply .add .W64 (env.vars j) (env.vars j) = _
    simp only [BinOp.apply, low_W64, ext_W64, h, ← BitVec.ofNat_add, two_mul]
  show (if (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env
    then (Sym.lit 1).eval env else (Sym.bin .add .W64 (.var j) (.var j)).eval env) = _
  rw [hz, hadd]
  simp [ha0]

/-- **The growth's new capacity** from a capacity `a ≥ 4`: `2 a`. -/
theorem growCap_eval {env : Env} {j a : Nat} (h : env.vars j = BitVec.ofNat 64 a) (ha : 4 ≤ a)
    (ha' : 2 * a < 2 ^ 64) : (growCap (.var j)).eval env = BitVec.ofNat 64 (2 * a) := by
  have key : ∀ D : Sym, D.eval env = BitVec.ofNat 64 (2 * a) →
      (Sym.ite (.not (.cmp .ult .W64 D (.lit 5))) D (.lit 4)).eval env = BitVec.ofNat 64 (2 * a) := by
    intro D hD
    have hu := ult_cond hD (lit_eval 5) ha' (by norm_num)
    have hn : (SBool.not (.cmp .ult .W64 D (.lit 5))).eval env = true := by
      show (!(SBool.cmp .ult .W64 D (.lit 5)).eval env) = true
      rw [hu]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      omega
    show (if (SBool.not (.cmp .ult .W64 D (.lit 5))).eval env then D.eval env
      else (Sym.lit 4).eval env) = _
    rw [hn]
    exact hD
  exact key _ (dCap_eval h (by omega) ha')

/-- A call's post with a bigger gift. -/
theorem RtPost.monoG {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') (hG : ∀ p, G p → G' p) :
    RtPost rt S σ σ' G' m m' :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp ↦ h.2.2.2.1 p fun hx ↦
      hp (hx.imp_right (Or.imp_right (Or.imp_left (hG p)))),
    fun p hp ↦ (h.2.2.2.2.1 p hp).imp_right (Or.imp_right (hG p)), h.got, h.threads⟩

omit [Kraken.Labels] in
/-- **`usize`s at a new address** whose bytes are the old ones'. -/
theorem usizesAt_moved {d d' : DataMem} {a a' : BitVec 64} {xs : List Nat} (h : UsizesAt d a xs)
    (hcp : ∀ i < 8 * xs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hw : a'.toNat + 8 * xs.length ≤ 2 ^ 64) : UsizesAt d' a' xs := by
  refine ⟨hw, fun i hi ↦ usizeAt_moved (h.2 i hi) fun j hj ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc a, ← BitVec.ofNat_add]
  exact hcp _ (by omega)


/-- **The growth's bound** (`movabsq $isize::MAX/8`): the doubled capacity `2 a` at most
`2^60 - 1`, the code's test failing. -/
theorem cap_bound {env : Env} {j a : Nat} (h : env.vars j = BitVec.ofNat 64 a) (ha : 4 ≤ a)
    (ha' : 2 * a < 2 ^ 64)
    (hc : (SBool.and (.not (.cmp .ult .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j))
        (.lit 0)) (.lit 1) (.bin .add .W64 (.var j) (.var j))) (.lit 1152921504606846975)))
      (.not (.cmp .eq .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0))
        (.lit 1) (.bin .add .W64 (.var j) (.var j))) (.lit 1152921504606846975)))).eval env = false) :
    2 * a < 2 ^ 60 := by
  have hd := dCap_eval h (by omega) ha'
  have hu := ult_cond hd (lit_eval 1152921504606846975) ha' (by norm_num)
  have he := eq_cond hd (lit_eval 1152921504606846975) ha' (by norm_num)
  have : (!(SBool.cmp .ult .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j))
        (.lit 0)) (.lit 1) (.bin .add .W64 (.var j) (.var j))) (.lit 1152921504606846975)).eval env &&
      !(SBool.cmp .eq .W64 (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0))
        (.lit 1) (.bin .add .W64 (.var j) (.var j))) (.lit 1152921504606846975)).eval env) = false := hc
  rw [hu, he] at this
  simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at this
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **`realloc`'s call** from phase `b`'s inner loop (`c361`, `c523`), the `Vec` full, slot `s`
weighted: to `B` (`c398`, `c564`) with `PRe`, the result null or the new block holding the slots. -/
theorem realloc_stepB (he : Entry c) (hre : ReallocSpec c.rt c.S) {A B : Cut2} {t : Nat}
    (ht : t ≤ 1) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PBi c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8), (65, 1536)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias]) {b n cp : Nat}
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n)
    (hcV : ∀ g, slotsCap g t = g cp)
    (hBrs : B.rs = rs0 ++ [(76, 8)]) (hBal : B.aliases = [reAlias])
    (hBbd : B.bounds = [alignFact 0 16])
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt (.load 8 0 8) B.i))
    (hWm : writesWithin S limMu = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : S.reg .rdi = some (.var b))
    (hrsi : S.reg .rsi = some (.bin .mul .W64 (growCap (.var cp)) (.lit 8)))
    (hrcx : S.reg .rcx = some (growCap (.var cp)))
    (hok : callOk2 (σcap S) [(.rax, 77)] [] A B 9 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered (σcap S) (exOf [(.rax, 77)] []) A B) = true)
    (hfull : g n = g cp) (h2cap : 2 * (slotsCap g t).toNat < 2 ^ 60)
    (hwt : slotW (wM c t) (sOf g) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH B (PRe c t) g' st2 (rtRel (RelC c)) ∧ sOf g' = sOf g) st1 := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hK1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hWm
  have hr1 := rsp_call hA hA0 hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans hP.sk.k.df
  have h76 : g 76 = gotAddr "realloc" := g76_eq hA hArs hAal
  have hPB1 : PB c t g st1.data := hP.toPB.walk he ht hb0 hK1 hs1 hm.df
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hPB1.sk.run
  set L := (slotsUpto (wM c t) (sOf g)).length with hL
  set cap := (slotsCap g t).toNat with hcapD
  have hcap4 : 4 ≤ cap := hP.vb.cap4
  have hle : L ≤ cap := hP.vb.le
  have hcpv : env.vars cp = BitVec.ofNat 64 cap := by
    show g cp = _
    rw [← hcV g, hcapD, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hgc : (growCap (.var cp)).eval env = BitVec.ofNat 64 (2 * cap) :=
    growCap_eval hcpv hcap4 (by omega)
  -- the old block and the blocks kept
  set ob : Region := (slotsBuf g t, 8 * cap) with hobD
  have htb : tblBl g t = [ob] := tblBl_of hP.vb
  set bl := scanBl c g (preBl g t ++ tblBl g t) with hblD
  set keep := scanBl c g (preBl g t) with hkeepD
  have hbl_eq : bl = keep ++ [ob] := by rw [hblD, hkeepD, htb]; simp [scanBl]
  have hob : ob ∈ bl := by rw [hbl_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hkb : ∀ x ∈ keep, x ∈ bl := fun x hx ↦ by rw [hbl_eq]; exact List.mem_append_left _ hx
  have hdj' := hdj
  rw [hbl_eq, List.pairwise_append] at hdj'
  have hko : ∀ x ∈ keep, x ≠ ob := fun x hx hxo ↦ by
    have hap := hdj'.2.2 x hx ob (List.mem_singleton_self _)
    have := hpos x (hkb x hx)
    rw [hxo] at hap this
    unfold Apart at hap
    omega
  have hobpos : 0 < ob.2 := hpos ob hob
  obtain ⟨hmap, hnw', -, h63⟩ := hr.frame.2.2.1.2.2 ob (hr.blocks ob hob).1
  have hrdi1 : reg st1.data .rdi = slotsBuf g t := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    exact (hbV g).symm
  have hrsi1 : (reg st1.data .rsi).toNat = 16 * cap := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (BinOp.apply .mul .W64 ((growCap (.var cp)).eval env) (BitVec.ofNat 64 8)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, hgc, ← BitVec.ofNat_mul]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  -- `realloc`'s address in its GOT slot
  have ht15 : Int64.ofBitVec ((Sym.load 8 0 8).eval env) = Kraken.label! "realloc" := by
    obtain ⟨⟨lines0, σ0, hr0⟩, -, -⟩ := hP.sk.run
    have hgw := (hr0.frame.2.2.2.2.2.1.1 "realloc" (by simp [runtimeSyms])).1
    have hb8 : env.base 8 = g 76 := Env.base_eq (n := 8) (by
      show (A.regions g)[8]? = _
      rw [Cut.regions_get, hArs]
      rfl)
    show Int64.ofBitVec (env.load 8 0 8) = _
    rw [eval_load (v := (Kraken.label! "realloc").toBitVec.toNat)
      (by rw [hb8, h76, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw)]
    rw [ofNat_toNat']
    rfl
  have hpre : RtPre c.rt c.S σc st1.data ∧ (reg st1.data .rdi, 8 * cap) ∈ σc.live ∧
      Mapped st1.data.dmem (reg st1.data .rdi) (8 * cap) ∧ NoWrap (reg st1.data .rdi) (8 * cap) ∧
      (∀ i < 8 * cap, ¬scratchRet st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg st1.data .rsi).toNat ∧ st1.data.df = false := by
    rw [hrdi1, hrsi1]
    exact ⟨hr.rtPre he hr1, (hr.blocks ob hob).1, hmap, hnw',
      fun i hi h ↦ he.block_not_stack hr hob (inRange_of_lt ob.1 hi) (scratchRet_call he hr1 h),
      by omega, hdf1⟩
  refine (At2.callAt (B := B) (P' := PRe c t) (H' := NoH) hA hm hpc ht15 (hre σc (8 * cap)) hpre
    rfl (σ := σcap S) (res := [(.rax, 77)]) (resM := []) (p := 9) (lim := lim0) (clim := [cstk])
    (cp := []) (Rc := RcOf c env) hok fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h, by
      simp only [sOf]
      rw [gC_keep (by simp [σcap]) (by simp) (by simp)]
      rfl⟩
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  set g' := gC (σcap S) [(.rax, 77)] [] env st2.data with hg'
  have hkeepG : ∀ i, i ≠ 77 → i ≠ 78 → g' i = g i := fun i h1 h2 ↦
    gC_keep (fun q hq ↦ by
        simp only [σcap, List.mem_singleton] at hq
        subst hq
        exact Ne.symm h2)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm h1)
      fun q hq ↦ by cases hq
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ hkeepG i (by omega) (by omega)
  have eT : TblG g' g := fun i hi ↦ hkeepG i (by simp at hi; omega) (by simp at hi; omega)
  have e64' : g' 64 = g 64 := hkeepG 64 (by decide) (by decide)
  have hg77 : g' 77 = reg st2.data .rax := by simp [hg', gC]
  have hg78 : g' 78 = BitVec.ofNat 64 (2 * cap) := by
    rw [← hgc]
    simp [hg', gC, σcap, sv, List.lookup, regOf, hrcx]
  -- the call's effect: a gift inside the old block, the old block replaced by `nb`
  have hG : RtPostFree c.rt c.S σc σ2 (InRange ob.1 ob.2) st1.data st2.data := by
    rcases hcase with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
    · exact (RtPost.monoG hp fun _ h ↦ h.elim).toFree
    · rw [hrdi1] at hp; exact hp
  have hf := Frame.of_postRel hG fun _ h ↦ h
  have hag : AgreeBl keep st1.data.dmem st2.data.dmem :=
    (hr.mono hkb).agree_frame hf fun x hx p hp ↦ ⟨fun hw ↦
      he.block_not_stack hr (hkb x hx) hp (he.scratch_call hr1 hw), fun hg ↦
        ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj'.2.2 x hx ob (List.mem_singleton_self _))
          (hr.blockNw (hkb x hx)) (hr.blockNw hob) hg hp⟩
  have hagS : ∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hns ↦
    hf.2.2.2.1 p fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · rcases hr.frame.2.2.2.2.1 p hx with h | h | h
        · exact he.rt.2.2.2.1 p hp h
        · exact not_isNone_of_isSome (he.stack_mapped hp) h
        · exact (he.oldLine_off h).1 hp
      · exact hns hx
      · exact he.block_not_stack hr hob hx hp
      · exact not_isNone_of_isSome (hr.stackMapped he hp) hx
  have hmu := mu_call he hr1 hagS
  -- the run after the call, the old block replaced by `nb`
  have hrun : ∀ nb : List Region, (∀ x ∈ σc.live, x ∉ [ob] → x ∈ σ2.live) →
      (∀ x ∈ nb, x ∈ σ2.live ∧ 0 < x.2 ∧ ∀ p, InRange x.1 x.2 p →
        σc.own p ∨ (st1.data.dmem.get? p).isNone ∨ ∃ y ∈ [ob], InRange y.1 y.2 p) →
      (nb.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) → (∀ x ∈ σ2.live, x ∈ σc.live ∨ x ∈ nb) →
      MidRun c (keep ++ nb) st2.data := by
    intro nb hlive hnb hnbd hnew
    have hr2 := hr.replace he hr1 hpos (fun x hx ↦ by rw [List.mem_singleton] at hx; rw [hx]; exact hob)
      (G := InRange ob.1 ob.2) hf (fun p h ↦ .inr ⟨ob, List.mem_singleton_self _, h⟩) hlive
      (fun x hx ↦ ⟨(hnb x hx).1, .inr (hnb x hx).2.2⟩) hnew
    have hdj2 := replace_disj hr hdj hpos
      (fun x hx ↦ by rw [List.mem_singleton] at hx; rw [hx]; exact hob)
      (fun x hx ↦ ⟨(hnb x hx).2.1, .inr (hnb x hx).2.2⟩) hnbd
    have hrepl : replBl bl [ob] nb = nb ++ keep := by
      simp only [replBl]
      congr 1
      rw [hbl_eq, List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ by simpa using hko x hx),
        List.filter_eq_nil_iff.mpr (fun x hx ↦ by simp at hx ⊢; exact hx), List.append_nil]
    rw [hrepl] at hr2 hdj2
    exact MidRun.perm1 ⟨⟨lines, σ2, hr2⟩, fun x hx ↦ (List.mem_append.mp hx).elim
      (fun hx ↦ (hnb x hx).2.1) fun hx ↦ hpos x (hkb x hx), hdj2⟩ List.perm_append_comm
  have hsk0 : ScanK c (preBl g t) g st1.data := hPB1.sk.sub (List.sublist_append_left _ _)
  have hskOf : MidRun c keep st2.data → ScanK c (preBl g' t) g' st2.data := fun hrk ↦ by
    rw [preBl_congr eT]
    exact (hsk0.keep hag hmu hdf2 hrk).congr e64
  have hcnt : slotsCnt g t = BitVec.ofNat 64 L := hP.vb.cnt
  have hL64 : L < 2 ^ 64 := by omega
  have hfull' : L = cap := by
    have h1 : BitVec.ofNat 64 L = slotsCap g t := by rw [← hcnt, hnV, hcV, hfull]
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64] at this
  have hsO : sOf g' = sOf g := by simp only [sOf, e64']
  have hPre : ∀ (hres : g' 77 = 0 ∨ g' 77 ≠ 0 ∧
      MidRun c (scanBl c g' (preBl g' t ++ [(g' 77, 8 * (g' 78).toNat)])) st2.data ∧
      UsizesAt st2.data.dmem (g' 77) (slotsUpto (wM c t) (sOf g'))), MidRun c keep st2.data →
      PRe c t g' st2.data := fun hres hrk ↦
    ⟨hskOf hrk,
      (hPB1.prior.keep fun _ hj ↦ hag.of_sub fun x hx ↦ ex_scanBl x (prior_mem ht hj x hx)).congr eT,
      by rw [hsO]; exact hP.lt, by rw [hsO]; exact hwt,
      by rw [hsO, slotsCnt_congr eT]; exact hcnt,
      by rw [hsO, slotsCap_congr eT]; exact hfull',
      by rw [slotsCap_congr eT]; exact hcap4,
      ⟨by rw [hg78, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), slotsCap_congr eT],
        by rw [hg78, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩, hres⟩
  refine ⟨callEff_rt he hA hA0 hr hr1 (clim := [cstk]) (List.mem_singleton_self _)
      (Wx := InRange ob.1 ob.2) (fun p h ↦ .inr (.inl ⟨ob, hob, h⟩))
      (fun p hp ↦ ?_) hG.1.2 hG.2.2.2.1 hG.1.1 _ _
      (fun q h ↦ ⟨(hr.blocks ob hob).2 q h, fun hin ↦ ?_⟩),
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBrs, rs0_eq]; decide),
    reAlias_at (show B.rs = rs0 ++ (76, 8) :: [] from hBrs)
      ((hkeepG 76 (by decide) (by decide)).trans h76) hBal (fun _ h ↦ by cases h),
    fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok (σcap S) [(.rax, 77)] [] env st2.data) hcv
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · -- the cut's regions: the entry's, `realloc`'s GOT slot, the slot (in `committed_weights`')
    rcases scan_regByte he hA hArs hAlab h76 (by omega) hP.base hP.lt hP.sk hp with h | h
    · exact .inl h
    · refine .inr ⟨⟨_, cw_scanBl, h⟩, fun hx ↦ (MidRun.off_ex hr hdj (b := (g 61, 24 * (g 60).toNat))
        (by simp) (x := ob) (by rw [htb]; simp) hx h).elim⟩
  · rcases scan_regByte he hA hArs hAlab h76 (by omega) hP.base hP.lt hP.sk hin with h' | h'
    · exact (born_out ((hr.blocks ob hob).2 q h)).elim h'.1 (not_unm_of_isSome h'.2)
    · exact (MidRun.off_ex hr hdj (b := (g 61, 24 * (g 60).toNat)) (by simp) (x := ob) (by rw [htb]; simp) h h').elim
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, hBrs]
    show some (g' 17, 2016) = _
    rw [hkeepG 17 (by decide) (by decide), hA.fixed.base_eq]
  · rcases hcase with ⟨h0, -, hl2⟩ | ⟨hne, -, hh, -, hbytes, hl2⟩
    · -- `realloc` failed: the old block dropped from the scans' blocks
      have hrk := hrun [] (fun x hx _ ↦ by rw [hl2]; exact hx) (fun x hx ↦ by cases hx)
        List.Pairwise.nil fun x hx ↦ .inl (by rwa [hl2] at hx)
      rw [List.append_nil] at hrk
      exact hPre (.inl (by rw [hg77]; exact h0)) hrk
    · -- the new block, holding the slots
      set q := reg st2.data .rax
      rw [hrdi1, hrsi1] at hh hbytes hl2
      obtain ⟨hmapq, hnwq, hown⟩ := hh
      have hrk := hrun [(q, 16 * cap)]
        (fun x hx hxo ↦ by
          rw [hl2]
          exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne (by simpa using hxo)).mpr hx))
        (fun x hx ↦ by
          rw [List.mem_singleton] at hx
          subst hx
          refine ⟨by rw [hl2]; exact List.mem_cons_self, by simp only; omega, fun p hp ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
          exact ((hown i hi).1).imp_right (Or.imp_right fun h ↦ ⟨ob, List.mem_singleton_self _, h⟩))
        (List.pairwise_singleton _ _) fun x hx ↦ by
          rw [hl2] at hx
          exact (List.mem_cons.mp hx).elim (fun h ↦ .inr (List.mem_singleton.mpr h)) fun h ↦ .inl (List.mem_of_mem_erase h)
      have hkr : MidRun c keep st2.data := hrk.sublist (List.sublist_append_left _ _)
      have hn78 : 8 * (g' 78).toNat = 16 * cap := by
        rw [hg78, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hsc : scanBl c g' (preBl g' t ++ [(g' 77, 8 * (g' 78).toNat)]) = keep ++ [(q, 16 * cap)] := by
        rw [hg77, hn78, preBl_congr eT, scanBl_congr e64, hkeepD]
        simp [scanBl]
      -- the slots, copied
      have hu1 : UsizesAt st1.data.dmem (slotsBuf g t) (slotsUpto (wM c t) (sOf g)) := hPB1.vb.slots
      have hcp : ∀ i < 8 * L, st2.data.dmem.get? (q + BitVec.ofNat 64 i) =
          st1.data.dmem.get? (slotsBuf g t + BitVec.ofNat 64 i) := fun i hi ↦ by
        have hb := hbytes i (by simp [NativeRustcX64.bytesOf]; omega)
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
        rw [hb]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap i (show i < 8 * cap by omega))
        have hv' : st1.data.dmem[slotsBuf g t + BitVec.ofNat 64 i]? = some v := hv
        show some (st1.data.dmem[slotsBuf g t + BitVec.ofNat 64 i]?.getD 0) =
          st1.data.dmem[slotsBuf g t + BitVec.ofNat 64 i]?
        rw [hv']
        rfl
      have hu2 : UsizesAt st2.data.dmem q (slotsUpto (wM c t) (sOf g)) :=
        usizesAt_moved hu1 hcp (by unfold NoWrap at hnwq; omega)
      exact hPre (.inr ⟨by rw [hg77]; exact hne, by rw [hsc]; exact hrk,
        by rw [hg77, hsO]; exact hu2⟩) hkr

/-- **After `realloc`, the new block** (`c398` to `c414`, `c564` to `c584`): the `Vec` at the new
buffer (ghost `77`, capacity `78`), room in it; region `9` the push's entry. The edge sets the
table's buffer `b` and capacity `cp` (`hpre`: the tables before `t` read neither). -/
theorem regrow_push (he : Entry c) {A B : Cut2} {t : Nat} (ht : t ≤ 1) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PRe c t) g st (rtRel (RelC c)))
    (hArs : A.rs = rs0 ++ [(76, 8)]) (hAlab : A.labels = entryC.labels)
    (hAal : A.aliases = [reAlias]) {b n cp : Nat}
    (hbV : ∀ g, slotsBuf g t = g b) (hnV : ∀ g, slotsCnt g t = g n)
    (hcV : ∀ g, slotsCap g t = g cp) (hb : 76 < b) (hcp : 76 < cp) (hbcp : b ≠ cp)
    (hn : n ∉ [75, b, cp])
    (hpre : ∀ g' : Nat → BitVec 64, (∀ i, i ∉ [75, b, cp] → g' i = g i) →
      preBl g' t = preBl g t ∧ ∀ j < t, slotsBuf g' j = slotsBuf g j ∧
        slotsCap g' j = slotsCap g j ∧ slotsCnt g' j = slotsCnt g j)
    (hBrs : B.rs = rs0 ++ [(76, 8), (75, 8)]) (hBal : B.aliases = reAlias :: [(pushAt b n, 9, 0)])
    (hBbd : B.bounds = [alignFact 0 16]) (hBro : B.ro = entryC.ro ++ [8]) (hBborn : B.born = [9])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hWm : writesWithin S limMu = true)
    (hok : edgeOkF 18 [(75, pushAt 77 n), (b, .var 77), (cp, .var 78)] A B 9 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [(75, pushAt 77 n), (b, .var 77), (cp, .var 78)] [] A B)
      = true)
    (hne : g 77 ≠ 0) :
    ∃ g', At2 k c.m0 2008 (Out c) NoH B (PPush c t) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g := by
  have hP := hA.p
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hArs]; rfl
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hs := hm.sameOutside_within hA.wf hWm
  have hk1 := hm.kept_ro hA.wf
  obtain ⟨-, hrun, hu⟩ := hP.res.resolve_left hne
  set L := (slotsUpto (wM c t) (sOf g)).length with hL
  have hcap4 := hP.cap4
  have hfull : L = (slotsCap g t).toNat := hP.full
  obtain ⟨h78, h78lt⟩ := hP.ncap
  set nb : Region := (g 77, 8 * (g 78).toNat) with hnbD
  have hsk0 : ScanK c (preBl g t ++ [nb]) g st.data := { hP.sk with run := hrun }
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hsk0.run
  have hnbm : nb ∈ scanBl c g (preBl g t ++ [nb]) := ex_scanBl _ (by simp)
  let σ : List (Nat × Sym) := [(75, pushAt 77 n), (b, .var 77), (cp, .var 78)]
  have hkeep : ∀ i, i ∉ [75, b, cp] → gOf σ env i = g i := fun i hi ↦ gOf_keep fun q hq h ↦ hi (by
    simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [← h])
  set g' := gOf σ env with hg'
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ hkeep i (by simp; omega)
  have e64' : g' 64 = g 64 := hkeep 64 (by simp; omega)
  have hgb : g' b = g 77 := gOf_get (show List.lookup b [(75, pushAt 77 n), (b, Sym.var 77),
    (cp, Sym.var 78)] = some (.var 77) by
      have h1 : (b == 75) = false := by simp; omega
      simp [List.lookup, h1])
  have hgcp : g' cp = g 78 := gOf_get (show List.lookup cp [(75, pushAt 77 n), (b, Sym.var 77),
    (cp, Sym.var 78)] = some (.var 78) by
      have h1 : (cp == 75) = false := by simp; omega
      have h2 : (cp == b) = false := by simp; omega
      simp [List.lookup, h1, h2])
  have hgn : g' n = g n := hkeep n hn
  have h76 : g' 76 = gotAddr "realloc" := (hkeep 76 (by simp; omega)).trans (g76_eq hA hArs hAal)
  have hsO : sOf g' = sOf g := by simp only [sOf, e64']
  have hsb : slotsBuf g' t = g 77 := by rw [hbV]; exact hgb
  have hsc : slotsCap g' t = g 78 := by rw [hcV]; exact hgcp
  have hsn : slotsCnt g' t = slotsCnt g t := by rw [hnV, hnV]; exact hgn
  have h78ne : g 78 ≠ 0 := fun h0 ↦ by rw [h0] at h78; simp at h78; omega
  have htb : tblBl g' t = [nb] := by rw [tblBl, hsb, hsc, capBl_of_ne h78ne]
  obtain ⟨hpre', hprj⟩ := hpre g' hkeep
  -- the entry: `77 + 8 L`, in the new block
  have hcnt : g n = BitVec.ofNat 64 L := by rw [← hnV g]; exact hP.cnt
  have h75 : g' 75 = g 77 + BitVec.ofNat 64 (8 * L) := by
    rw [hg', gOf_get (x := pushAt 77 n) (by simp [σ, List.lookup]),
      pushAt_eval (show env.vars n = _ from hcnt)]
    rfl
  obtain ⟨hmap, hnw, hown⟩ := hr.sub_owned hnbm (o := 8 * L) (n := 8)
    (show 8 * L + 8 ≤ 8 * (g 78).toNat by omega)
  have hfr : Fresh2 c.m0 st'.data (Out c) B g' 8 :=
    fresh_scan he le_rfl (hA.kept.trans hk1) (regions_pre_of hA hArs hAlab hBrs e64)
      (by rw [hBro]; exact fun r hr ↦ List.mem_append_left _ hr)
      (by simp [Cut.regions, hBrs, rs0_eq]) (by rw [regions8 hBrs, h76])
      (by rw [hBro]; simp) (by rw [hBborn]; decide) (regions9 hBrs) (by decide)
      (by rw [h75]; exact fun i hi ↦ hk1 _ (hmap i hi)) (by rw [h75]; exact hnw)
      (.inl ⟨by rw [hBborn]; simp, by rw [h75]; exact hown⟩)
  refine ⟨g', edge_stepX (B := B) (σ := σ) he hA hm hpc (writesWithin_of_edgeOkF hok) hok hcv
    (fun q hq ↦ by
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp only <;> omega)
    (by rw [hBrs]; rfl) (fun r hr ↦ hfr r (by omega))
    (reAlias_at (hBrs.trans rfl) h76 hBal fun q hq ↦ ?_) (bnds := []) hBbd
    (fun q hq ↦ by cases hq) fun hk _ hdf ↦ ?_, hsO⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    show (pushAt b n).eval (B.envAt k g' st'.data) = (B.envAt k g' st'.data).base 9 + _
    rw [Env.base_eq (n := 8) (regions9 hBrs), show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero, pushAt_eval (show g' n = _ by rw [hgn, hcnt]), h75]
    show g' b + _ = _
    rw [hgb]
  · have hsk2 : ScanK c (preBl g t ++ [nb]) g st'.data := hsk0.write he hk hs
      (fun _ ↦ limMu_stack he hb0) (agree_muWalk he hb0 hs) (hdf.trans hP.sk.k.df)
    have hag2 := hsk0.run.agree_stack he hs fun _ ↦ limMu_stack he hb0
    have hpr2 : Prior c t g st'.data := hP.prior.keep fun _ hj ↦ hag2.of_sub fun x hx ↦
      ex_scanBl x (List.mem_append_left _ (prior_mem ht hj x hx))
    have hu2 : UsizesAt st'.data.dmem (g 77) (slotsUpto (wM c t) (sOf g)) :=
      usizesAt_keepCap hu (show L ≤ (g 78).toNat by omega)
        (by
          rw [capBl_of_ne h78ne]
          exact hag2.of_sub fun x hx ↦ by
            rw [List.mem_singleton] at hx
            rw [hx]
            exact hnbm)
    refine ⟨by rw [hpre', htb]; exact hsk2.congr e64,
      fun j hj ↦ (hpr2 j hj).congr' (hprj j hj).1 (hprj j hj).2.1 (hprj j hj).2.2,
      by rw [hsO]; exact hP.lt, by rw [hsO]; exact hP.w,
      ⟨by rw [hsO, hsb]; exact hu2, by rw [hsO, hsn]; exact hP.cnt, by rw [hsO]; omega,
        by rw [hsO, hsc]; omega, by rw [hsc]; omega, by rw [hsc]; exact h78lt⟩,
      by rw [hsO, hsc]; omega⟩

end

#guard_axioms realloc_stepB
end ProverX64V3Clmul.KeccakGkr.Prove
