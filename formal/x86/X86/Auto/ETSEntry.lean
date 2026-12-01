module

public import X86.Auto.ETSInv
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the entry and `calloc`

`entry0`: the entry cut, `r` a heap range. `entry`: the size check, `calloc(16 << n, 1)`, back at `cA` with the zero
table.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB pow_lt)

@[expose] public section

/-- A word of zero bytes. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    word d a = 0#64 := by
  rw [X86.word_eq (fun i hi => by rw [h i hi]; rfl),
    List.map_congr_left (g := fun _ => (0 : UInt8)) (fun t ht => by rw [h t (List.mem_range.mp ht)]; rfl)]
  decide

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem lenLt (hpre : PreH m) : 16 * lenOf m ≤ 2 ^ 62 := pow_lt hpre.n58

/-- The window `calloc` and the frame use. -/
theorem awin (hpre : PreH m) : AllocWin m 96 0 :=
  ⟨hpre.stk.sp, hpre.stk.wMap.mono (by omega), hpre.stk.wNw, hpre.stk.wG, hpre.stk.df⟩

/-- **The entry**: the frame, the output's header, `r` a heap range. -/
theorem entry0 (hpre : PreH m) :
    At2H k m 96 (allocO m 96 0 ++ []) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
  have hw := awin hpre
  have hsp : stack + 0 + 96 ≤ (rspOf m).toNat := hw.sp
  have hnw : (winBase m 96 0).toNat + (stack + 0 + 96 + 8) ≤ 2 ^ 64 := hw.nw
  have hg : (winBase m 96 0).toNat + (stack + 0 + 96 + 8) ≤ base.toNat ∨
    base.toNat + size ≤ (winBase m 96 0).toNat := hw.g
  have ho : (outOf m).toNat + 24 ≤ (winBase m 96 0).toNat ∨
    (winBase m 96 0).toNat + (stack + 0 + 96 + 8) ≤ (outOf m).toNat := hpre.oW
  have hoG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat := hpre.oG
  have hb : (winBase m 96 0).toNat = (rspOf m).toNat - (stack + 0 + 96) := toNat_below hsp
  have hf : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hW : (MallocKit.W 96 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  have h0 := entryO (k := k) (m0 := m) (fsz := 96) (O := allocO m 96 0 ++ []) (rest := [(5, 24)]) (ret := cE.ret)
    (Env.wf_of ⟨⟨fun i hi => ?_, (by unfold NoWrap; omega : NoWrap (rspOf m - BitVec.ofNat 64 96) (96 + 8))⟩,
      ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ ?_) (fun r b n hb' o ho' => ?_) (by rw [List.append_nil]; exact hw.onw)
  · have hr := hpre.rNw
    unfold NoWrap at hr
    refine at2H_cut rfl (At2H.addHeap h0 rfl (P' := fun _ _ => True) (e := (.var 4, x16 (.var 3)))
      (x := rP m) (l := 16 * nOf m) ?_ hpre.rNw hpre.rMap (fun hl o ho => ?_) (fun _ h => nomatch h) ?_ trivial)
    · have hn := hpre.n58
      refine Prod.ext ?_ ?_
      · simp only [ev_var, vars_envAt]
        rw [Fixed.rsi h0.fixed]
        rfl
      · simp only [x16, ev_bin, ev_var, ev_lit, vars_envAt]
        rw [Fixed.rdx h0.fixed, shlB _ (by decide)]
        simp only [BitVec.toNat_ofNat]
        unfold nOf reg at hn ⊢
        omega
    · simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · have h := hpre.rW
        show Apart (rP m) (16 * nOf m) (MallocKit.W 96 m) (stack + 0)
        unfold SepH at h
        unfold Apart at h ⊢
        omega
      · exact hpre.rG
    · intro r b n hb'
      have hb'' : [(rspOf m - BitVec.ofNat 64 96, 96 + 8), (outOf m, 24)][r]? = some (b, n) := hb'
      have hrW := hpre.rW
      have hrO := hpre.rO
      unfold SepH Apart at hrW hrO
      unfold SepH Apart
      rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> (try dsimp only) <;> omega
  · have hi' : i < 96 + 8 := hi
    show (m.dmem.get? (rspOf m - BitVec.ofNat 64 96 + BitVec.ofNat 64 i)).isSome
    rw [addr_eq (b := winBase m 96 0) (j := stack + 0 + i) (by omega) (by omega)]
    exact hpre.stk.wMap _ (by omega)
  · show List.Pairwise (fun e e' => Apart e.1 e.2 e'.1 e'.2) [(rspOf m - BitVec.ofNat 64 96, 96 + 8), (outOf m, 24)]
    exact List.pairwise_pair.mpr (show Apart (rspOf m - BitVec.ofNat 64 96) (96 + 8) (outOf m) 24 by
      unfold Apart; omega)
  · simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho'
    have hb'' : [(rspOf m - BitVec.ofNat 64 96, 96 + 8), (outOf m, 24)][r]? = some (b, n) := hb'
    unfold Apart
    rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> rcases ho' with rfl | rfl <;>
      (try dsimp only) <;> omega

omit [AllocModel] in
theorem ev_rdx {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {c : Cut2H} (hA : At2H k m 96 O c P g st) :
    (Sym.var 3).eval (c.envAt k g st.data) = reg m .rdx := by
  rw [ev_var, vars_envAt, Fixed.rdx hA.fixed]

omit [XHostV] [AllocModel] in
/-- `n & 63` is `n`. -/
theorem nM_eval [Labels] {env : Env} {x : BitVec 64} (hx : (Sym.var 3).eval env = x) (h : x.toNat ≤ 58) :
    (nM (.var 3)).eval env = x := by
  rw [nM, ev_bin, ev_un, hx, ev_lit]
  exact kS_val x h

omit [XHostV] [AllocModel] in
/-- `16 << n` and `1 << n` as the code computes them. -/
theorem shE [Labels] {env : Env} {m : MachineData} (h : env.vars 3 = reg m .rdx) (hn : nOf m ≤ 58) (c : Nat)
    (hc : c < 2 ^ 6) :
    (Sym.bin .shl .W64 (.lit c) (nM (.var 3))).eval env = BitVec.ofNat 64 (c * 2 ^ nOf m) := by
  have hn' : (reg m .rdx).toNat ≤ 58 := hn
  rw [ev_bin, ev_lit, nM, ev_bin, ev_un, ev_var, h, ev_lit, kS_val _ hn', EqTableSerial.ofNatTo (reg m .rdx),
    shlB _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

omit [XHostV] [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [XHostV] [AllocModel] in
/-- The zero table from `calloc`'s zero bytes. -/
theorem tbl_zero {d : DataMem} {q : BitVec 64} (h : ∀ i < szOf m, d.get? (q + BitVec.ofNat 64 i) = some 0) :
    TblAt d q (fun _ => (0, 0)) (lenOf m) := by
  intro j hj
  have e : ∀ o, o < 16 → q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (16 * j + o) :=
    fun o _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨word_zero fun i hi => ?_, word_zero fun i hi => ?_⟩
  · rw [e i (by omega)]
    exact h _ (by unfold szOf; omega)
  · rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact h _ (by unfold szOf; omega)

/-- **The entry**: the size check, `calloc(16 << n, 1)`; back at `cA`. -/
theorem entry (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : PreH m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 96 (allocO m 96 0 ++ []) cA (InvA m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hpre
  have hn := hpre.n58
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (intro st1 hl
     have hm1 := relinE_match named cE.toCut cA.toCut hl.1
     refine (At2H.callocH hE (awin hpre) (fun o ho => by cases ho) hm1 hl.2.2 hlibc.callocOk rfl
       (σ0 := named) (res := [(.rax, 23)]) (resM := []) (lim := limOf wE.S0) callocOk callocFc
       fun st2 hq => ?_).mono fun _ h => ⟨_, h⟩
     have hv3 : (cE.envAt k (entryG m 96 []) m).vars 3 = reg m .rdx := Fixed.rdx hE.fixed
     have hdi : reg st1.data .rdi = BitVec.ofNat 64 (szOf m) :=
       (hm1.regs .rdi (.bin .shl .W64 (.lit 16) (nM (.var 3))) (by decide +kernel)).trans
         ((shE hv3 hn 16 (by decide)).trans rfl)
     have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := hm1.regs .rsi (.lit 1) (by decide +kernel)
     have hl62 := lenLt hpre
     have hsz : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = szOf m := by
       rw [hdi, hsi]
       unfold szOf at *
       simp only [BitVec.toNat_ofNat]
       omega
     have g23 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 23 = reg st2.data .rax := gCH_res
     have g18 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 18 = outOf m := by
       rw [gCH_lin (t := .var 5) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt, Fixed.rdi hE.fixed]
       rfl
     have g19 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 19 = rP m := by
       rw [gCH_lin (t := .var 4) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt, Fixed.rsi hE.fixed]
       rfl
     have g20 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 20 = reg m .rdx := by
       rw [gCH_lin (t := .var 3) (by decide) (by decide) (by decide +kernel), ev_var, vars_envAt]
       exact Fixed.rdx hE.fixed
     have g21 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 21 = BitVec.ofNat 64 (szOf m) := by
       rw [gCH_lin (t := .bin .shl .W64 (.lit 16) (nM (.var 3))) (by decide) (by decide) (by decide +kernel)]
       exact (shE hv3 hn 16 (by decide)).trans rfl
     have g22 : gCH named [(.rax, 23)] [] cE cA (relinE named cE.toCut cA.toCut wE.S0) (cE.envAt k (entryG m 96 []) m)
       st2.data 22 = BitVec.ofNat 64 (lenOf m) := by
       rw [gCH_lin (t := .bin .shl .W64 (.lit 1) (nM (.var 3))) (by decide) (by decide) (by decide +kernel)]
       exact (shE hv3 hn 1 (by decide)).trans (by rw [Nat.one_mul]; rfl)
     have hk1 : Kept m.dmem st1.data.dmem := hE.kept.trans (hl.1.kept hE.wf)
     have hl1 : live st1.data.dmem = live m.dmem :=
       leafLive hE hl.1 (by decide +kernel) (by simp [allocO])
     obtain ⟨⟨-, hok2, -⟩, h0⟩ := hq
     obtain ⟨-, hF, hz, hal, hAd, hfr⟩ := hok2 h0
     rw [hsz] at hF hz hAd
     refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ⟨⟨⟨g18, g19, g20, g21, g22⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
     · rw [show cA.heap.drop cE.heap.length = [tH] by decide +kernel]
       simp only [heapOf, tH, List.map_cons, List.map_nil, ev_var, vars_envAt]
       rw [hsz, g23, g21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold szOf; omega)]
     · rw [g23]; exact h0
     · rw [g23]; exact hal
     · rw [g23]
       exact ⟨hF.1, fun i hi => none_of_kept hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩
     · rw [g23]
       exact ⟨hAd.1, fun q hq => (hAd.2 q hq).trans (by rw [hl1]), by rw [← hl1]; exact hAd.3⟩
     · intro x hx a ha
       rw [List.mem_singleton] at hx
       subst hx
       have hb0 : (cE.envAt k (entryG m 96 []) m).regions[0]? = some (entryG m 96 [] 17, 104) := by
         show (cE.regions _)[0]? = _
         rw [Cut.regions_get]
         rfl
       have g17 : entryG m 96 [] 17 = rspOf m - BitVec.ofNat 64 96 := Fixed.base_eq hE.fixed
       have hsp := hpre.stk.sp
       have hrW := hpre.rW
       have hrG := hpre.rG
       have hrn := hpre.rNw
       have hW : (MallocKit.W 96 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
       have hf : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
       unfold SepH at hrW
       unfold Apart at hrW hrG
       unfold NoWrap at hrn
       have h1 : st1.data.dmem.get? a = m.dmem.get? a :=
         leafApart hE hl.1 (by decide +kernel) hpre.rNw (fun q hq b n hb => by
           have h0 : q.1 = 0 := by
             have := List.all_eq_true.mp (show (limOf wE.S0).all (·.1 == 0) = true by decide +kernel) q hq
             simpa using this
           rw [h0] at hb
           have hb' : (cE.regions (entryG m 96 []))[0]? = some (entryG m 96 [] 17, 104) := hb0
           rw [hb'] at hb
           obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
           unfold SepH Apart
           rw [g17, hf]
           omega) a ha
       refine (hfr a fun h => ?_).trans h1
       rw [inRange_iff hrn] at ha
       rcases h with h | h | h
       · have hs := sep_fresh (hpre.rMap.of_kept hk1) hF.2.1
         rw [hsz] at h
         unfold SepH Apart at hs
         rw [inRange_iff hF.1] at h
         omega
       · rw [inRange_iff base_nw] at h
         omega
       · have hr1 : rspOf st1.data = entryG m 96 [] 17 + BitVec.ofNat 64 0 :=
           (hl.1.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans (eval_ptr hb0 0)
         unfold win at h
         rw [hr1, BitVec.add_zero, g17] at h
         rw [inRange_iff (by rw [toNat_below (by rw [hf]; omega), hf]; omega), toNat_below (by rw [hf]; omega),
           hf] at h
         omega
     · rw [g23]
       exact tbl_zero hz)
    (refine leafNo fun hc => ?_
     have hc1 : _ = _ := hc.1
     have hn' : (m.regs.get64 .rdx).toNat ≤ 58 := hn
     simp only [sev_not, sev_cmp, ev_ite, ev_bin, ev_un, ev_lit, ev_var, vars_envAt, Fixed.rdx hE.fixed,
       kS_val _ hn'] at hc1
     have c1 : CmpOp.apply .ult .W64 (reg m .rdx) (BitVec.ofNat 64 60) = true := by
       simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
         show Width.W64.bits = 64 from rfl, reg]
       omega
     have c2 : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) (reg m .rdx))
         (BitVec.ofNat 64 9223372036854775801) = true := by
       rw [EqTableSerial.ofNatTo (reg m .rdx), shlB _ (by unfold nOf at hn; omega)]
       have := lenLt hpre
       unfold lenOf nOf at this
       simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
         show Width.W64.bits = 64 from rfl, reg] at this ⊢
       omega
     rw [RustAlloc.flags, c1, c2] at hc1
     exact absurd hc1 (by decide))

end

end

end X86.Auto.ETS
