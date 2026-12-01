module

public import X86.Auto.PfFS
public import X86.Auto.PfFU
public import X86.Auto.PfFK
public import X86.Auto.AlignJ
public import X86.Auto.HintsPushV
public import X86.Auto.ThSV
public import X86.Auto.EvArith
public import X86.Auto.ViewBytes
public import X86.Auto.ViewLoad
public import X86.Auto.MlFMacros
public import X86.Auto.RulesHD
public import X86.Auto.PfxLeaf2
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: `malloc` and the block's carve
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH cM cB named vH bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The turn's children. -/
def prZ (m : MachineData) (z : Nat) : Dg × Dg := pairF (sOf m) z (foldZ m z) (sibOf m z)

/-- **After `malloc`**: the block `(g 26, 32)` joins the owned cells; the children's words in registers. -/
def IM (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 10 ∧ g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) ∧
    g 21 = pkP m ∧ g 22 = idxP m ∧ g 23 = cP m ∧ g 26 ≠ 0 ∧
    HintsV d.dmem (ownS m ++ [(g 26, 32)]) (ro m) (hOf m) (hsZ hs m (g 18).toNat) ∧
    HintsMov m.dmem d.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m (g 18).toNat) ∧
    (∀ a, In (g 26, 32) a → InHints m.dmem (hOf m) hs a ∨ m.dmem.get? a = none) ∧
    live d.dmem (g 26) = some 32 ∧ dgAt d.dmem (curOf m) = foldZ m (g 18).toNat ∧ Kp m d.dmem ∧
    (g 28, g 29) = (prZ m (g 18).toNat).1 ∧ (g 30, g 31) = (prZ m (g 18).toNat).2 ∧
    g 32 = BitVec.ofNat 64 (9 - (g 18).toNat) ∧ g 34 = g 19

/-- **The children's words** the head's walk keeps in registers: the leaf's block and the path's entry, ordered by
bit `z` of `s`. -/
theorem bornEq {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH (InvH' hs m) g st) :
    (Sym.eval (cH.envAt k g st.data) (.ite PfFC.bitC (.load 1 0 8) (.load 4 0 8)),
      Sym.eval (cH.envAt k g st.data) (.ite PfFC.bitC (.load 1 8 8) (.load 4 8 8))) = (prZ m (g 18).toNat).1 ∧
    (Sym.eval (cH.envAt k g st.data) (.ite PfFC.bitC (.load 4 0 8) (.load 1 0 8)),
      Sym.eval (cH.envAt k g st.data) (.ite PfFC.bitC (.load 4 8 8) (.load 1 8 8))) = (prZ m (g 18).toNat).2 := by
  obtain ⟨hz, h19, -, -, -, hV, -, hcur, hK, -⟩ := id hA.p
  have hS := hV.sep
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx (m0 := E0 hs m) hA.fixed
  have h4 : g 4 = curOf m + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact Fixed.rsi (m0 := E0 hs m) hA.fixed
  have hcnd : PfFC.bitC.eval (cH.envAt k g st.data) = !(sOf m).testBit (g 18).toNat := by
    have := X86.Auto.Pfx.cnd_eval (env := cH.envAt k g st.data) (by rw [vars_envAt]; omega)
    simpa [PfFC.bitC, X86.Auto.Pfx.cnd, vars_envAt, h3, sOf] using this
  have ldA := fun o (ho : o + 8 ≤ 16) => At2H.ldOwnW (k := k) (c := cH) hS (x := curOf m) (l := 16)
    (by simp [ownS, own]) (r := 1) rfl h4 (Nat.le_refl _) ho
  have ldB := fun o (ho : o + 8 ≤ 16) => At2H.ldOwnW (k := k) (c := cH) hS (x := pathOf m) (l := 160)
    (by simp [ownS, own]) (r := 4) rfl h19 (by omega) ho
  have hn : NoWrap (pathOf m) 160 := hV.sep.nw (pathOf m, 160) (by simp [ownS, own])
  have hsw : ∀ o, o + 8 ≤ 16 → word st.data.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + o)) =
      word m.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + o)) := fun o ho =>
    (hK.2.1 5 (pathOf m, 160) rfl (by omega)).word hn (o := 16 * (g 18).toNat + o) (by dsimp only; omega)
  have hc0 := congrArg Prod.fst hcur
  have hc8 := congrArg Prod.snd hcur
  unfold dgAt at hc0 hc8
  simp only at hc0 hc8
  refine ⟨?_, ?_⟩ <;>
  · simp only [hcnd, Sym.eval, ldA 0 (by omega), ldA 8 (by omega), ldB 0 (by omega), ldB 8 (by omega),
      hsw 8 (by omega),
      Nat.zero_add, Nat.add_zero, prZ, pairF, sibOf, dgAt, BitVec.add_zero]
    have hsw0 := hsw 0 (by omega)
    simp only [Nat.add_zero] at hsw0
    have e8 : pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) + 8#64 =
        pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases hb : (sOf m).testBit (g 18).toNat <;> simp [hb, e8, hsw0, hc0, hc8]

theorem stepM (hp : Placed code k) (hpre : PreV hs m) (hlibc : Alloc.Libc) {J : List (BitVec 64 × Nat)}
    (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cH (InvH' hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J') cM (IM hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hA' := At2H.pruneJ hA hJ
  have hJ' := J1.filter hJ fun o => decide ((st.data.dmem.get? o.1).isSome)
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  refine At2H.walkA hp hA' rfl hal vH (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     have hm1 := relinE_match bornC cH.toCut cM.toCut hl.1
     refine (At2H.mallocHL hA' (allocWinE hpre) (by decide) (fun o ho => ⟨hJ.2 o (List.mem_filter.mp ho).1,
       of_decide_eq_true (List.mem_filter.mp ho).2⟩) hm1 hl.2.2 hlibc.mallocOk rfl (σ0 := bornC)
       (res := [(.rax, 26)]) (resM := []) (lim := limOf vH.S0) (clim := [(0, 0, 8)]) (o := 8) (by decide +kernel)
       (by decide +kernel) (by simp) (by decide) fun st2 hq => ?_).mono fun _ h => ⟨_, hJ', _, h, by auto_ghosts⟩
     have hn32 : (reg st1.data .rdi).toNat = 32 := by
       have h := (hm1.regs .rdi (.lit 32) (by decide +kernel)).trans (ev_lit _ _)
       show (st1.data.regs.get64 .rdi).toNat = 32
       rw [h]
       rfl
     have hrsp := At2H.rsp_callAt hA' hm1 (by decide +kernel : frameCallAt cH.toCut
       (relinE bornC cH.toCut cM.toCut vH.S0) 232 8 = true)
     refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ?_⟩
     · have g26 : gCH bornC [(.rax, 26)] [] cH cM (relinE bornC cH.toCut cM.toCut vH.S0)
           (cH.envAt k g st.data) st2.data 26 = reg st2.data .rax := gCH_res
       rw [show cM.heap.drop cH.heap.length = [(.var 26, .lit 32)] from rfl]
       simp only [heapOf, List.map_cons, List.map_nil, ev_var, ev_lit, vars_envAt, g26, hn32]
       rfl
     · unfold IM
       auto_ghosts
       obtain ⟨hz, h19, h21, h22, h23, hV, hM, hcur, hK, h32⟩ := id hA'.p
       have hfr0 := At2H.leafFr hA' rfl hl.1 (by decide +kernel)
       have hso := frameSplit hpre hfr0
       obtain ⟨hV1, hM1, hown1, hro1, -⟩ := HintsV.leafM hV hM (fwAll hpre) hso (hl.1.kept hA'.wf) (iH := 4) rfl
         (by decide) (fun a h => .inl (fwFm hpre a h))
       obtain ⟨hfr, had, he⟩ := mallocEff hq
       rw [hn32] at hfr had
       have hw := winWi hpre hrsp
       have hFm2 : ∀ a, (∃ c ∈ [(rspOf st1.data - BitVec.ofNat 64 stack, stack)], In c a) →
           ∃ c ∈ Fw m, In c a :=
         fun a ⟨c, hc, h⟩ => by
           rw [List.mem_singleton.mp hc] at h
           exact wndFm hpre hw a h
       obtain ⟨hV2, hM2, hown2, hro2⟩ := HintsV.freshM hV1 hM1 he (I := [0]) (.cons ⟨_, rfl, hw⟩ .nil)
         (iH := 4) rfl (by decide) hfr (by omega) had (fun a h => .inl (hFm2 a h))
       have hcn : NoWrap (curOf m) 16 := hV.sep.nw (curOf m, 16) (by simp [ownS, own])
       have hcur2 : dgAt st2.data.dmem (curOf m) = foldZ m (g 18).toNat := by
         rw [dgAt_keep (hown2 2 (curOf m, 16) rfl (by decide)) hcn,
           dgAt_keep (hown1 2 (curOf m, 16) rfl (by decide)) hcn, hcur]
       have hK2 := Kp.mono (Kp.mono hK hown1 hro1 (I := [0, 1]) (by decide)) hown2 hro2 (I := [0]) (by decide)
       have hblk : ∀ a, In (reg st2.data .rax, 32) a → InHints m.dmem (hOf m) hs a ∨ m.dmem.get? a = none := by
         intro a ha
         obtain ⟨i, hi, rfl⟩ := in_off_eq ha
         have h0 : st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := hfr.2.1 i hi
         have h1 := none_of_kept (hA'.kept.trans (hl.1.kept hA'.wf)) h0
         rw [eraseM_get] at h1
         by_cases hX : XH hs m (reg st2.data .rax + BitVec.ofNat 64 i)
         · rcases hX with hh | hh
           · obtain ⟨j, hj, e⟩ := in_off_eq hh
             have := hV1.sep.map (hOf m, 24) (by simp [ownS, own]) j hj
             rw [← e, h0] at this
             cases this
           · exact .inl hh
         · right
           simpa [hX] using h1
       exact ⟨hz, h19, h21, h22, h23, hq.2, hV2, hM2, hblk, had.new, hcur2, hK2, (bornEq hA').1, (bornEq hA').2,
         h32, trivial⟩)

end

end

end X86.Auto.PfF
