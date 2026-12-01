module

public import X86.Pilot.Reserve
public import X86.Pilot.GrowNNAmortized
public meta import X86.Sym

/-!
# Pilot: `Vec::reserve` from allocators that succeed

`Reserve.spec` again from `grow_amortized`'s `GrowAmortized.PostNN`: when a growth's `len + additional` does not
overflow and its new layout is valid (`PreNN`), no copy reaches its `ud2`, and the contract is `Spec`. The walks are
`Reserve`'s.
-/

namespace X86.Pilot.Reserve

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit
open X86.Pilot.FinishGrow (gt_iff)

@[expose] public section

section
variable [AllocModel]

/-- `Pre`, and a growth's `len + additional` not overflowing and its new layout valid (the capacity overflow Rust
traps on). -/
structure PreNN (a e : Nat) (m : MachineData) : Prop where
  pre : Pre e m
  fit : grows m → lenOf m + addOf m < 2 ^ 64 ∧ newCap e m * e ≤ 2 ^ 63 - a

/-- **The contract from allocators that succeed**: placed anywhere, a copy whose walk is `callOk a e` and `retOk` and
whose walk back is the reference copy's returns with `reserve`'s result. -/
theorem specNN [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {l : Label} {a e : Nat} {S S1 : SState}
    (hp : Placed c k) (ha : a = 2 ^ a.log2) (ha64 : a < 2 ^ 64) (he : e ≠ 0) (he64 : e < 2 ^ 64)
    (hA : run c jt [] 0 SA = some [⟨[(grC, true)], S, .call l 15⟩, ⟨[(grC, false)], S1, .ret (.load 1 16 8)⟩])
    (hS : callOk a e S = true) (hS1 : retOk S1 = true) (hB : run c jt [] 15 SB = run rc rj [] 15 SB)
    (hga : Spec (Labels.label l) GrowAmortized.PreNN GrowAmortized.PostNN) :
    Spec (Host.addrOf k) (PreNN a e) (Post a e) := by
  intro m ⟨hpre, hfit⟩
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp; have hal0 := hpre.al
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›); have s0 := hpre.sNw
  have sg := hpre.sG; have sw := hpre.sW
  unfold NoWrap at w0 b0 s0
  unfold Apart at g sg sw
  obtain ⟨hFm, hFn⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := F m) (n := 24) (by omega) (by omega)
  have hsF : Apart (selfOf m) 24 (F m) 24 := by unfold Apart; omega
  have hwf : (Env.ofMachine m [(selfOf m, 24), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [hsF])
  have hm : Match (Env.ofMachine m [(selfOf m, 24), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec) SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(ptr0 rfl).symm, ((eval_ptr rfl 16).trans (f16 m)).symm, trivial⟩
      trivial trivial trivial
  have hS' := hS
  unfold callOk at hS'
  ok_split hS' with hdi hsi hdx hcx hr8 hsp hcs hww hrg
  refine walk_then hp hA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st ⟨hm0, hc0, hpc0⟩ => .done _ ?noGrow, trivial⟩
  case noGrow =>
    have hS1' := hS1
    unfold retOk at hS1'
    ok_split hS1' with rsp1 rcs1 rww1 rrg1
    have hc : grC.eval (Env.ofMachine m [(selfOf m, 24), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec) =
      false := hc0.1
    have hng : ¬grows m := fun h => by rw [(grC_eval hpre.sMap rfl).mpr h] at hc; exact absurd hc (by decide)
    have hfr : SameOutside m.dmem st.data.dmem (InRange (F m + BitVec.ofNat 64 8) 8) :=
      hm0.sameOutside_range hwf rww1 (r := 1) (sz := 24) (lo := 8) (hi := 16) rfl (hFn.mono (by decide)) (by decide)
    have hfr' : SameOutside m.dmem st.data.dmem (InRange (W m) (stack + 216)) :=
      hfr.mono fun q h => by revert h; range_omega
    refine ⟨exit_ret (r := 1) (o := 16) rfl hFm (by decide) (by rw [f16]) hpc0,
      exit_rsp hm0 (r := 1) (k := 24) rfl rsp1 (f24 m), fun _ => ⟨live_of_same hfr' fun i hi h => by
        revert h; range_omega, hfr'⟩, fun h => absurd h hng,
      ⟨hm0.calleeSaved rcs1, fun q _ hs => hm0.kept hwf q hs, hm0.df⟩⟩
  have hgr : grows m := (grC_eval hpre.sMap rfl).mp hc1.1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 16) := by
    have e1 := hm1.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := 16) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e1
    exact e1
  have hself : ∀ q, InRange (selfOf m) 24 q → st1.data.dmem.get? q = m.dmem.get? q := fun q h =>
    hfr1 q fun h' => by revert h h'; range_omega
  have hsp1 : rspOf st1.data = F m := (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = selfOf m := (hm1.regs .rdi _ hdi).trans (ptr0 rfl)
  have hw0 : word st1.data.dmem (selfOf m) = word m.dmem (selfOf m) := word_congr fun i hi => by
    rw [← BitVec.add_zero (selfOf m)]
    exact hself _ (by rw [BitVec.add_zero]; exact inRange_add hpre.sNw (by omega))
  have hw8 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 8) = word m.dmem (selfOf m + BitVec.ofNat 64 8) :=
    word_congr fun i hi => hself _ (by range_omega)
  have hsi1 : reg st1.data .rsi = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    exact load_eq (m := m) (R := [(selfOf m, 24), (F m, 24)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 15)).toBitVec) (r := 0) (off := 16) rfl hpre.sMap (by decide)
  -- `grow_amortized`'s accessors at its entry.
  have hGs : GrowAmortized.selfOf st1.data = selfOf m := hdi1
  have hGc : GrowAmortized.capOf st1.data = capOf m := by
    show (word st1.data.dmem (reg st1.data .rdi)).toNat = _; rw [hdi1, hw0]; rfl
  have hGp : GrowAmortized.ptrOf st1.data = ptrOf m := by
    show word st1.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 8) = _; rw [hdi1, hw8]; rfl
  have hGl : GrowAmortized.lenOf st1.data = lenOf m := by
    show (reg st1.data .rsi).toNat = _; rw [hsi1]; rfl
  have hGa : GrowAmortized.addOf st1.data = addOf m := by
    show (reg st1.data .rdx).toNat = _; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hGal : GrowAmortized.alignOf st1.data = a := by
    show (reg st1.data .rcx).toNat = _; rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ hcx]
    exact Nat.mod_eq_of_lt ha64
  have hGe : GrowAmortized.elemOf st1.data = e := by
    show (reg st1.data .r8).toNat = _; rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ hr8]
    exact Nat.mod_eq_of_lt he64
  have hGW : GrowAmortized.W st1.data = W m := by
    apply BitVec.eq_of_toNat_eq
    unfold GrowAmortized.W
    rw [hsp1, toNat_below (by omega), hF, hW]
    omega
  have hGo : GrowAmortized.osz st1.data = osz e m := by
    unfold GrowAmortized.osz osz; rw [hGc, hGe]
  have hGn : GrowAmortized.newCap st1.data = newCap e m := by
    unfold GrowAmortized.newCap newCap; rw [hGe, hGc, hGl, hGa]
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_of_same hfr1 fun i hi h => by revert h; range_omega
  have hpreG : GrowAmortized.Pre st1.data := by
    refine ⟨by rw [hGal]; exact ha, by rw [hGe]; exact he, by rw [hGc, hGe]; exact hpre.capOk,
      by rw [hsp1, hF]; omega, by rw [hsp1, hF]; omega, by rw [hGW]; exact (hpre.wMap.mono (by omega)).of_kept hk1,
      by rw [hGW]; exact hpre.wNw.mono (by omega), by rw [hGW]; exact hpre.wG.mono (by omega) (Nat.le_refl _),
      by rw [hGs]; exact (hpre.sMap.mono (by decide)).of_kept hk1, by rw [hGs]; exact hpre.sNw.mono (by decide),
      by rw [hGs]; exact hpre.sG.mono (by decide) (Nat.le_refl _),
      by rw [hGs, hGW]; exact hpre.sW.mono (by decide) (by omega), fun hc => ?_, hm1.df.trans hpre.df⟩
    rw [hGc] at hc
    rw [hGc, hGp, hGe, hGW, hGs]
    obtain ⟨hp0, hlive, hmap, hnw, hg, hw, hs⟩ := hpre.own hc
    exact ⟨hp0, by rw [hl1]; exact hlive, hmap.of_kept hk1, hnw, hg, hw.mono (Nat.le_refl _) (by omega),
      hs.mono (Nat.le_refl _) (by decide)⟩
  have hpreN : GrowAmortized.PreNN st1.data :=
    ⟨hpreG, by rw [hGl, hGa]; exact (hfit hgr).1, by rw [hGn, hGe, hGal]; exact (hfit hgr).2⟩
  refine call_leaf hpc1 hga hpreN fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hok, -, hsv⟩, haxG⟩ := hQ
  rw [hGs, hGn, hGp, hGo, hGe, hGal, hGW, hGl, hGa] at hok
  rw [hGp, hGo] at hsv
  -- The walk back.
  have hold : ∀ q, InRange (F m) 24 q → ¬InRange (ptrOf m) (osz e m) q := by
    intro q hq
    unfold osz
    split
    · exact Nat.not_lt_zero _
    · rename_i hc
      obtain ⟨-, -, -, hnw, -, hw, -⟩ := hpre.own hc
      unfold NoWrap at hnw
      unfold Apart at hw
      revert hq; range_omega
  have hFm2 : Mapped st2.data.dmem (F m) 24 := fun i hi =>
    hsv.2.1 _ (hold _ (inRange_add hFn hi)) (hk1 _ (hFm i hi))
  have hwfB : (Env.ofMachine st2.data [(selfOf m, 24), (F m, 24)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨fun i hi => hsv.2.1 _ (by
      unfold osz; split
      · exact Nat.not_lt_zero _
      · rename_i hc
        obtain ⟨-, -, -, hnw, -, -, hs⟩ := hpre.own hc
        unfold NoWrap at hnw; unfold Apart at hs
        range_omega) (hk1 _ (hpre.sMap i hi)), hpre.sNw⟩, ⟨hFm2, hFn⟩, trivial⟩ (by simp [hsF])
  have hmB : Match (Env.ofMachine st2.data [(selfOf m, 24), (F m, 24)] (fun _ => 0) 0) SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  ok_split wB_ok with sp3 cs3 mm3
  refine walk_then hp (hB.trans wB) hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_,
    fun st3 ⟨_, hc3, _⟩ => ?_, trivial⟩
  rotate_left
  · have e1 : CmpOp.apply .eq .W64 (reg st2.data .rax) (BitVec.ofNat 64 18446744073709551615) = false := hc3.1
    rw [haxG] at e1
    exact absurd e1 (by decide)
  have hc : (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)).eval
      (Env.ofMachine st2.data [(selfOf m, 24), (F m, 24)] (fun _ => 0) 0) = true := hc3.1
  have hax : reg st2.data .rax = BitVec.allOnes 64 := by
    have e1 : CmpOp.apply .eq .W64 (reg st2.data .rax) (BitVec.ofNat 64 18446744073709551615) = true := hc
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at e1
    exact e1
  obtain ⟨-, hs0, hmv, hso⟩ := hok hax
  have hd3 := Match.dmem_eq hm3 hwfB mm3
  -- The return address survives the callee.
  have hret : word st2.data.dmem (F m + BitVec.ofNat 64 16) = word m.dmem (rspOf m) := by
    rw [← f16 m]
    refine (word_congr fun i hi => ?_).trans (word_congr fun i hi => hfr1 _ fun h => by revert h; range_omega)
    have hq : InRange (F m) 24 (F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := by range_omega
    have hs1 : (st1.data.dmem.get? (F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)).isSome := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk1 _ (hFm _ (by omega))
    refine hso _ fun h => ?_
    rcases h with h | h | h | h | h
    · revert h; range_omega
    · exact hold _ hq h
    · exact hmv.not_new hs1 (hold _ hq) h
    · revert h; range_omega
    · revert h; range_omega
  refine ⟨exit_ret (r := 1) (o := 16) rfl hFm2 (by decide) hret hpc3,
    exit_rsp hm3 (r := 1) (k := 24) rfl sp3 (f24 m), fun h => absurd hgr h, fun _ => ⟨?_, ?_, ?_⟩,
    ⟨fun r hr => ?_, fun q hq hs => ?_, ?_⟩⟩
  · rw [hd3]; exact hs0
  · rw [hd3]
    exact hmv.pre hfr1 (fun q h => by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hFm ((q - F m).toNat) (h.mono (by omega)))
        rw [show F m + BitVec.ofNat 64 (q - F m).toNat = q by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at hy
        rw [hy]; rfl) hk1 hl1
      fun i hi h => hold _ (h.mono (by omega)) (by
        unfold osz at hi ⊢
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
        · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact inRange_add (hpre.own hc).2.2.2.1 hi)
  · rw [hd3]
    refine (hfr1.trans hso).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (by revert h; range_omega))))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (h.mono (by omega)))))
  · rw [show reg st3.data r = _ from hm3.calleeSaved cs3 r hr]
    exact (hsv.1 r hr).trans (hm1.calleeSaved hcs r hr)
  · rw [hd3]; exact hsv.2.1 q hq (hk1 q hs)
  · exact hm3.df.trans (hsv.2.2.trans (hm1.df.trans rfl))


end

end

end X86.Pilot.Reserve
