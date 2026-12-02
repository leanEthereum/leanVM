module

public import X86.Auto.ADS458Walks
public import X86.Auto.ADS458Inv
public import X86.Auto.ADS458Post
public import X86.Auto.ADSOc458
public import X86.Auto.VcL
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public import X86.Auto.LinkCall
public import X86.Auto.HintsVMov
public meta import X86.Auto.ADSTpl
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`, step `c458`: the call to `round`

From the loop head to the return of `round` (`At2H.callOJ`: `round` frees the old blocks, which are outer bytes `J`),
with `round`'s precondition from `rd_pre458` and `Hi` after it from `rd_post458`.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Sym X86.Cfg X86.Auto X86.Auto.V X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `round`'s contract with the held-challenge word zero and the registry kept (`ADHigh.PostZ`). -/
abbrev HrdZ (Kc : Nat) : Prop := Spec (Labels.label rdL) (X86.Pilot.ADRound.Pre Kc) (X86.Pilot.ADHigh.PostZ Kc)

/-- The leaf from the loop head to the call: `Hi` and the registers `round` takes. -/
theorem leaf458 {k : Nat} {K Kc : Nat} {m : MachineData} (hpre : X86.Pilot.ADDefs.Pre K Kc m) {n j : Nat}
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 m) 800 (OA Kc m ++ J) t458 (I458 K m n j) g st)
    (hm : Match (t458.envAt k g st.data) w458.S0 st1.data) :
    Hi K m n j st1.data.dmem ∧ reg st1.data .rdi = fa m 512 ∧ reg st1.data .rsi = fa m 184 ∧
      reg st1.data .rdx = fa m 72 ∧ reg st1.data .rcx = fa m 144 ∧ reg st1.data .r8 = fa m 96 := by
  have hHi := hA.p.hi
  have hg17 : g 17 = rspOf m - 800#64 := Fixed.frame (m0 := E0 m) hA.fixed
  have hsw := hm.sameOutside_within hA.wf (writesWithin_limOf w458.S0)
  have hX : ∀ q, InLim (t458.envAt k g st.data) (limOf w458.S0) q →
      (rspOf m).toNat - 800 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 792 := by
    intro q hq
    rw [limRd] at hq
    obtain ⟨p, hp, b, sz, hb, h1', h2'⟩ := hq
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨rfl, -⟩ := region (A := t458) (r := 0) (j := 17) (sz := 808) rfl hb
    rw [hg17, rsp800 hpre] at h1' h2'
    dsimp only at h1' h2'
    have hR := hpre.stk.sp
    have hR2 := hpre.kLo
    omega
  refine ⟨hi_keep458 hpre hHi hsw hX (hm.kept hA.wf), ?_, ?_, ?_, ?_, ?_⟩
  · rw [At2H.argP hm (r := 0) rfl .rdi 520 sRdi, hg17]
    unfold fa
    bv_omega
  · rw [At2H.argP hm (r := 0) rfl .rsi 192 sRsi, hg17]
    unfold fa
    bv_omega
  · rw [At2H.argP hm (r := 0) rfl .rdx 80 sRdx, hg17]
    unfold fa
    bv_omega
  · rw [At2H.argP hm (r := 0) rfl .rcx 152 sRcx, hg17]
    unfold fa
    bv_omega
  · rw [At2H.argP hm (r := 0) rfl .r8 104 sR8, hg17]
    unfold fa
    bv_omega

omit [AllocModel] in
/-- A byte of a range `footIn` admits is in the frame or a heap range (`inLim_foot` without the outer ranges). -/
theorem inLim_frame458 {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) {l : List (Nat × Nat × Nat)}
    (hl : footIn A fsz l = true) {a : BitVec 64} (h : InLim (A.envAt k g st.data) l a) :
    InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a ∨ InOuter (A.H k g st.data) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 _ _ hb
  rcases hq' with ⟨h0, hle⟩ | ⟨hH, hle⟩
  · rw [h0] at hb
    have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, hr]; rfl
    have hb' : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := hb0
    rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.base_eq] at h1 h2 hnw
    refine .inl ?_
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · unfold isH at hH
    obtain ⟨e, he, he1⟩ := List.any_eq_true.mp hH
    rw [beq_iff_eq] at he1
    obtain ⟨x, hx, hw⟩ := hA.hin e he b sz (by rw [he1]; exact hbA)
    rw [sizeAt_of hbA] at hle
    unfold Within at hw
    refine .inr ⟨x, List.mem_of_getElem? hx, ?_⟩
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega

/-- A frame range of `round`'s output ranges, as `InLim`. -/
theorem inLimR458 {k : Nat} {K Kc : Nat} {m : MachineData} (hpre : X86.Pilot.ADDefs.Pre K Kc m) {n j : Nat}
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 800 (OA Kc m ++ J) t458 (I458 K m n j) g st) {lo hi : Nat}
    (hmem : (0, lo, hi) ∈ climR) {a : BitVec 64} (h1 : (rspOf m).toNat - 800 + lo ≤ a.toNat)
    (h2 : a.toNat < (rspOf m).toNat - 800 + hi) : InLim (t458.envAt k g st.data) climR a := by
  refine ⟨(0, lo, hi), hmem, rspOf (E0 m) - BitVec.ofNat 64 800, 808, At2H.base0 hA rfl, ?_, ?_⟩
  · show (rspOf m - 800#64).toNat + lo ≤ a.toNat
    rw [rsp800 hpre]; exact h1
  · show a.toNat < (rspOf m - 800#64).toNat + hi
    rw [rsp800 hpre]; exact h2

/-- **The old blocks are outer bytes**: `round` may free them. -/
theorem blkJ458 {k : Nat} {K Kc : Nat} {m : MachineData} (hpre : X86.Pilot.ADDefs.Pre K Kc m) {n j : Nat}
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 m) 800 (OA Kc m ++ J) t458 (I458 K m n j) g st) (hg20 : g 20 = sv m)
    (hHi1 : Hi K m n j st1.data.dmem)
    (hfoot : SameOutside (E0 m).dmem st1.data.dmem
      (LeafFoot t458 k g st.data (allocO (E0 m) 800 Kc ++ J) w458.S0)) :
    ∀ q, InAny ((hdS m).map (blkR st1.data.dmem · 16)) q → InOuter J q := by
  have hH20 : t458.H k g st.data = [(sv m, 24)] := by
    show heapOf t458.heap _ = _
    show heapOf [hS] _ = _
    simp [heapOf, hS, ev_var, ev_lit, vars_envAt, hg20]
  have hg17 : g 17 = rspOf m - 800#64 := Fixed.frame (m0 := E0 m) hA.fixed
  obtain ⟨h1, h2, h3, hw, -⟩ := X86.Pilot.ADKit.geo hpre
  have hH := hHi1.hp
  intro q hq
  have hq' := hq
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
  have hb0 : (blkR st1.data.dmem u 16).2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  have hvec := hH.vec u (hsHi_hdS hu)
  obtain ⟨hmap, hnw, hbase⟩ := X86.Pilot.ADGrind.blk_map hvec hb0
  have hnew := hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hsHi_hdS hu)))
  have e := X86.Pilot.ADHigh.off_eq q (blkR st1.data.dmem u 16).1
  have hhe : XB m q ∨ m.dmem.get? q = none := by
    by_cases hs : XB m q
    · exact .inl hs
    · have := hnew _ hin (by rw [e]; exact hs)
      rw [e] at this
      exact .inr this
  have hd : (st1.data.dmem.get? q).isSome := by
    have := hmap (q - (blkR st1.data.dmem u 16).1).toNat hin
    rwa [e] at this
  have hwin := blk_win458 hpre hH hq'
  refine X86.Auto.V.inJ_of_frame (m0 := m) (X := XB m)
    (R := fun a => InRange (rspOf (E0 m) - BitVec.ofNat 64 800) 800 a ∨
      InOuter (t458.H k g st.data) a) (O := allocO (E0 m) 800 Kc) (J := J) (d := st1.data.dmem) ?_ hhe hd ?_ ?_
  · refine hfoot.mono fun a h => ?_
    rcases h with h | h | h
    · rcases inLim_frame458 hA rfl okFoot h with h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
    · exact .inr h
    · exact .inl (.inr h)
  · have e8 := rsp800 hpre
    have hq0 : InRange (blkR st1.data.dmem u 16).1 (blkR st1.data.dmem u 16).2 q := hin
    have hlt : (q - (blkR st1.data.dmem u 16).1).toNat < (blkR st1.data.dmem u 16).2 := hin
    intro h
    rcases h with h | ⟨o, ho, hin'⟩
    · have h' : InRange (rspOf m - 800#64) 800 q := h
      rw [inRange_iff (by rw [e8]; omega_only [h1, h2, h3])] at h'
      rw [e8] at h'
      omega_only [h', hwin, hw, h1, h2]
    · rw [hH20] at ho
      obtain rfl := List.mem_singleton.mp ho
      have aS := X86.Pilot.ADGrind.heap_fix hH (hsHi_hdS hu) (r := (sv m, 24))
        (by simp [X86.Pilot.ADGrind.fixL]) hb0 (by simp)
      have := X86.not_inRange_of_apart aS hnw hpre.sNw hlt
      rw [e] at this
      exact this hin'
  · intro h
    obtain ⟨o, ho, hin'⟩ := h
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · have eb : (winBase (E0 m) 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) := by
        unfold winBase
        exact toNat_below (x := rspOf m) (by omega_only [h1, h2])
      have hnw' : (winBase (E0 m) 800 Kc).toNat + (stack + Kc) ≤ 2 ^ 64 := by omega_only [eb, h1, h2, h3]
      have h' := (inRange_iff hnw').mp hin'
      omega_only [h', hwin, hw, h1, h2, eb]
    · have hlt : (q - (blkR st1.data.dmem u 16).1).toNat < (blkR st1.data.dmem u 16).2 := hin
      have := X86.not_inRange_of_apart hbase hnw AllocModel.base_nw hlt
      rw [e] at this
      exact this hin'

theorem rdStep {k : Nat} {K Kc : Nat} (hp : Placed code k) (hrd : HrdZ Kc) (hKc : 784 ≤ Kc) {m : MachineData}
    (hpre : X86.Pilot.ADDefs.Pre K Kc m) {n j : Nat} {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 m) J)
    {g : Nat → BitVec 64} {st : MachineState} (hg20 : g 20 = sv m)
    (hA : At2H k (E0 m) 800 (OA Kc m ++ J) t458 (I458 K m n j) g st) :
    Eventually stepX (fun st2 => ∃ J', J1 (E0 m) J' ∧
      ∃ g', At2H k (E0 m) 800 (OA Kc m ++ J') r1 (IA K m n j) g' st2) st := by
  obtain ⟨hvw, hlt, hleft, hHi⟩ := hA.p
  have hH20 : t458.H k g st.data = [(sv m, 24)] := by
    show heapOf t458.heap _ = _
    show heapOf [hS] _ = _
    simp [heapOf, hS, ev_var, ev_lit, vars_envAt, hg20]
  have hg17 : g 17 = rspOf m - 800#64 := Fixed.frame (m0 := E0 m) hA.fixed
  refine hA.walk hp w458 (by walk_ret) ?_
  auto_leaves
    call (
      refine fun st1 hl => (At2H.callOJ hA hJ (allocWin458 hpre) hrd (σ0 := []) (res := []) (resM := [])
        (clim := climR) okRd rfl (K := stack + Kc) (by omega) ?_ ?_ st1 hl).mono
        fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
      · intro st1 hm hk hfoot hdf hrsp hK0 hWm hWn hWg
        obtain ⟨hHi1, hdi, hsi, hdx, hcx, h8⟩ := leaf458 hpre hA hm
        have hH : Heap K m st1.data.dmem (hsHi m) [] := hHi1.hp
        have hfoot' : SameOutside (E0 m).dmem st1.data.dmem (Foot (E0 m) 800 (OA Kc m ++ J) [(sv m, 24)]) :=
          hfoot.mono fun a h => by
            rcases h with h | h | h
            · have := inLim_foot hA rfl okFoot h
              rwa [hH20] at this
            · exact .inr (.inl h)
            · rw [hH20] at h
              exact .inr (.inr h)
        have hfr := fr_of_foot hpre hJ hfoot'
        have hko : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := fun q hq => erase_kept hk q hq
        have hdf' : st1.data.df = false := by rw [hdf]; exact hpre.df
        obtain ⟨hu2, hlen, hfit1, hfit2⟩ := rd_lens458 hpre hHi1 hlt
        obtain ⟨hgr, hpd⟩ := X86.Pilot.ADHigh.rhi_fs gS (I0 m) n j
        have hfs : Tr m st1.data.dmem (rhi gS (I0 m) n j).2.2.1 := hHi1.fs
        exact rd_pre458 hpre hKc (env0_of hpre hfr hko hdf') (img458 hpre hfr) hH hrsp hK0 hdi hsi hdx hcx h8
          hWm hWn hWg hfs hgr hpd hu2 hlen ⟨hfit1, hfit2⟩
      · intro st1 st2 hm hfoot hq
        obtain ⟨hHi1, hdi, hsi, hdx, hcx, h8⟩ := leaf458 hpre hA hm
        have hko : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := fun q hq' =>
          erase_kept (hA.kept.trans (hm.kept hA.wf)) q hq'
        have hsp : rspOf st1.data = rspOf m - 800#64 := hA.rsp_call hm okFc
        have eH : RoundAD.hdrs st1.data = hdS m := by
          simp only [RoundAD.hdrs, RoundAD.msOf, RoundAD.csOf, RoundAD.uOf, RoundAD.mOf, hsi, hdx, hcx, h8, hdS]
        have hHi2 := rd_post458 hpre hHi1 hko hsp hdi eH hcx h8 hsi hdx hq
        have hJb := blkJ458 hpre hA hg20 hHi1 hfoot
        have eB : RoundAD.blks st1.data = (hdS m).map (blkR st1.data.dmem · 16) := by
          unfold RoundAD.blks; rw [eH]
        obtain ⟨⟨hfs2, hvec2, -, -, -, -, -, hso2, hsv2⟩, hg02, hlv2⟩ := hq
        have hR := hpre.stk.sp
        have hR2 := hpre.kLo
        refine ⟨?_, hsv2.1, fun q hnJ hq1 => hsv2.2.1 q (fun hb => hnJ (hJb q (by rw [eB] at hb; exact hb))) hq1,
          hsv2.2.2, ?_⟩
        · refine hso2.mono fun a h => ?_
          have hW : (MallocKit.W Kc st1.data).toNat = (rspOf m).toNat - 800 - (stack + Kc) := by
            unfold MallocKit.W
            have e8 := rsp800 hpre
            rw [hsp, toNat_below (by rw [e8]; omega_only [hR, hR2]), e8]
          rcases dty_cases hpre hsp hdi eH h with h | ⟨o, ho, h⟩ | h | h | h | h
          · exact .inl (inLimR458 hpre hA (lo := 192) (hi := 752) (by simp [climR]) (by omega) (by omega))
          · rcases ho with rfl | rfl | rfl | rfl
            · exact .inl (inLimR458 hpre hA (lo := 192) (hi := 752) (by simp [climR]) (by omega) (by omega))
            · exact .inl (inLimR458 hpre hA (lo := 80) (hi := 176) (by simp [climR]) (by omega) (by omega))
            · exact .inl (inLimR458 hpre hA (lo := 80) (hi := 176) (by simp [climR]) (by omega) (by omega))
            · exact .inl (inLimR458 hpre hA (lo := 80) (hi := 176) (by simp [climR]) (by omega) (by omega))
          · exact .inr (.inr (.inr (.inr (hJb a h))))
          · exact .inr (.inr (.inl h))
          · refine .inr (.inl ?_)
            show InRange (MallocKit.W Kc st1.data) (stack + Kc) a
            rw [inRange_iff (by omega_only [hW, hR, hR2, hpre.aLt])]
            omega_only [h, hW, hR, hR2]
          · exact .inr (.inr (.inr (.inl h)))
        · refine ⟨?_, hlt, ?_, hHi2⟩
          · auto_ghosts
            exact hvw
          · auto_ghosts
            exact hleft)

end

end

end X86.Auto.ADS
