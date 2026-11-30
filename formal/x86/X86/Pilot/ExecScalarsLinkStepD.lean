module

public import X86.Pilot.ExecScalarsLinkStepC

/-!
# `cpu::execute::execute_scalars`: the new chain pushed

`ld`: `wD` from `LD` (958), the chains' slot at their length a region: `(NO_EDGE, NO_EDGE)` written there, the
length one more, to `LE` with the `Mem` `lkC`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsDerefM
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem mul8' (x : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod 8 x, Nat.mul_comm]

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

theorem ld {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LD GR k m s a1 a2 a3 mw0 g j st) :
    Eventually stepX (LE GR k m s a1 a2 a3 mw0 g j) st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hok := hX.tg.ok
  have hn1 := ok_nch hok
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tB mw0 a2 a3 j := kk.dec.1
  have hBn : (tB mw0 a2 a3 j).nch = (tm mw0 a2 a3 j).nch := lkA_nch _ _
  have e56 : at' (at' (Fr m) 272) 56 = at' (Fr m) 328 := at_add (Fr m) 272 56
  generalize hn : (tm mw0 a2 a3 j).nch = n at hn1 hBn
  have hlen : lenAt st.data.dmem (at' (Fr m) 328) = n := by rw [← hBn, ← hdec, ← e56]; rfl
  have hroom := hX.room
  have hvc := bd.rep.chains
  have hc0 : capAt st.data.dmem (at' (Fr m) 328) ≠ 0 := by omega
  obtain ⟨-, -, -, vN, vG, vH⟩ := hvc.own hc0
  have hbm : vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8 ∈ memBlocks st.data.dmem (at' (Fr m) 272) :=
    List.mem_of_getElem? (mb_ch _ _)
  rw [e56] at hbm
  have hblk : (vblk st.data.dmem (at' (Fr m) 328) 8).2 = capAt st.data.dmem (at' (Fr m) 328) * 8 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hc0, ↓reduceIte]
  obtain ⟨sM, sN, sF, sE, -⟩ := slot bd hbm (o := 8 * n) (n := 8) (by rw [hblk]; omega) (by decide)
  simp only [vblk] at sM sN sF sE
  generalize hP : ptrAt st.data.dmem (at' (Fr m) 328) = P at sM sN sF sE vN vG vH
  generalize hsl : P + BitVec.ofNat 64 (8 * n) = sl at sM sN sF sE
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (sl, 8)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨sM, sN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact sF
  let E := Env.ofMachine st.data [(F8 m, 1752), (sl, 8)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hl344 : E.load 0 344 8 = P := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (344 : Nat) = 8 + 336 from rfl, f8_at hs 336, ← hP]
    unfold PushKit.ptrAt
    exact congrArg (word st.data.dmem) (at_add (Fr m) 328 8).symm
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 n := by rw [← hn]; exact hX.r12
  have hm : Match E SD st.data := by
    match_with using [SD] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    have hE : E.regs .r12 = BitVec.ofNat 64 n := h12
    rw [hl344, hE, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8', ← hsl]
    simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  walk_open hp wD hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wD_f with g1 g2 g3 g4 g5 g6 g7
  have sN' := sN
  unfold NoWrap at sN'
  have hC : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((F8 m).toNat + 352 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 360) ∨ InRange sl 8 q := by
    refine (hm1.sameOutside_within hwf g3).mono fun q hq => ?_
    obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
    change ([(F8 m, 1752), (sl, 8)] : List (BitVec 64 × Nat))[p.1]? = some (b, sz) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨h1, h2⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr ?_
      rw [X86.Sym.inRange_iff sN']
      dsimp only at h1 h2
      omega
  -- geometry
  have e3 := f8_nat hs
  have e2 := fr_nat hs
  have ew := wn_nat hs
  have hsp := hs.sp
  have hFn := fr_nw hs
  have hcS : cStk = 4096 := rfl
  have hWn := (win_facts hs).1
  unfold NoWrap nWn at hWn
  have sF' := sF
  unfold Apart at sF'
  have vN' := vN
  unfold NoWrap at vN'
  have hcap := hvc.capOk
  -- the slot in the chains' block
  have hsub : ∀ q, InRange sl 8 q →
      InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1 (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2 q :=
    fun q hq => by
      rw [e56]
      show InRange (ptrAt _ _) (blkAt _ _ _) q
      unfold blkAt
      simp only [hc0, ↓reduceIte]
      rw [hP, X86.Sym.inRange_iff vN']
      rw [X86.Sym.inRange_iff sN'] at hq
      have : n < capAt st.data.dmem (at' (Fr m) 328) := by omega
      omega
  -- frame bytes
  have hfr : ∀ o n', o + n' ≤ 1744 → (o + n' ≤ 344 ∨ 352 ≤ o) →
      Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n' := fun o n' hon hd i hi => hC _ fun hq => by
    have e4 : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hq with ⟨h1, h2⟩ | hq
    · omega_only [h1, h2, e4, e2, e3, hsp, hcS, hd, hi]
    · rw [X86.Sym.inRange_iff sN'] at hq
      omega_only [hq, e4, e2, e3, hsp, hcS, sF', hon, hi]
  have hfw : ∀ q, ((F8 m).toNat + 352 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 360) → InRange (Wn m) nWn q :=
    fun q h => by
      rw [X86.Sym.inRange_iff (show (Wn m).toNat + nWn ≤ 2 ^ 64 by unfold nWn; omega)]
      unfold nWn
      omega_only [h, e3, ew, hsp, hcS]
  -- a block's bytes other than the chains' are kept
  have hblk' : ∀ {b : BitVec 64 × Nat}, b ∈ memBlocks st.data.dmem (at' (Fr m) 272) → ∀ {i : Nat},
      (memBlocks st.data.dmem (at' (Fr m) 272))[i]? = some b →
      i ≠ lenAt st.data.dmem (at' (Fr m) 272) + 2 → ∀ q, InRange b.1 b.2 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun {b} hb {i} hi hne q hq => hC _ fun hcq => by
    rcases hcq with h | h
    · exact (blk_out8 bd hb hq).1 (hfw q h)
    · exact mb_disj hI hne hi (mb_ch _ _) hq (hsub q h)
  have hpg : ∀ j' < lenAt st.data.dmem (at' (Fr m) 272),
      Agree st.data.dmem st1.data.dmem (pptr st.data.dmem (at' (Fr m) 272) j') 1572864 := fun j' hj' i hi => by
    have hb := mb_pg hj'
    refine hblk' (List.mem_of_getElem? hb) hb (by omega) _ ?_
    obtain ⟨-, -, -, pn, -, -, -⟩ := hI.pages.own j' hj'
    exact inRange_add pn hi
  have hreg : ∀ i < size, st1.data.dmem.get? (base + BitVec.ofNat 64 i) =
      st.data.dmem.get? (base + BitVec.ofNat 64 i) := fun i hi => hC _ fun hq => by
    have hb := not_inRange_of_apart (win_facts hs).2 base_nw hWn hi
    rcases hq with h | h
    · exact hb (hfw _ h)
    · exact (blk_out8 bd (List.mem_of_getElem? (mb_ch _ _)) (hsub _ h)).2 (inRange_add base_nw hi)
  -- the new length and the slot's pair
  have hl1 : lenAt st1.data.dmem (at' (Fr m) 328) = n + 1 := by
    have hw := Match.word hm1 hwf (r := 0) (sz := 1752) (o := 352) (by rw [g2]; rfl) rfl (by decide)
    rw [g4] at hw
    unfold lenAt
    rw [show at' (Fr m) 328 + BitVec.ofNat 64 16 = F8 m + BitVec.ofNat 64 352 by
      rw [show (352 : Nat) = 8 + 344 from rfl, f8_at hs 344]; exact at_add (Fr m) 328 16, hw]
    show (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1)).toNat = _
    rw [h12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv : (u32 st1.data.dmem (at' P (8 * n)), u32 st1.data.dmem (at' P (8 * n + 4))) = (noEdge, noEdge) := by
    have w0 := match_wordN hm1 hwf (r := 1) (sz := 8) (o := 0) (n := 4) (by rw [g2]; rfl) rfl (by decide)
      (by decide)
    have w4 := match_wordN hm1 hwf (r := 1) (sz := 8) (o := 4) (n := 4) (by rw [g2]; rfl) rfl (by decide)
      (by decide)
    rw [g5, add_ofNat_zero] at w0
    rw [g6] at w4
    unfold u32
    rw [← at_add P (8 * n) 4]
    show ((wordN st1.data.dmem (P + BitVec.ofNat 64 (8 * n)) 4).toNat,
      (wordN st1.data.dmem (at' (P + BitVec.ofNat 64 (8 * n)) 4) 4).toNat) = _
    rw [hsl]
    show ((wordN st1.data.dmem sl 4).toNat, (wordN st1.data.dmem (sl + BitVec.ofNat 64 4) 4).toNat) = _
    rw [w0, w4]
    rfl
  have hinB : ∀ q : BitVec 64, P.toNat ≤ q.toNat → q.toNat < P.toNat + capAt st.data.dmem (at' (Fr m) 328) * 8 →
      InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1 (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2
        q := fun q h1 h2 => by
    rw [e56]
    show InRange (ptrAt _ _) (blkAt _ _ _) q
    unfold blkAt
    simp only [hc0, ↓reduceIte]
    rw [hP, X86.Sym.inRange_iff vN']
    exact ⟨h1, h2⟩
  have hncap : n < capAt st.data.dmem (at' (Fr m) 328) := by rw [← hlen]; exact hX.room
  have hk : ∀ j' < n, j' ≠ n → Agree st.data.dmem st1.data.dmem (at' P (8 * j')) 8 := fun j' hj' _ i hi =>
    hC _ fun hq => by
      have e4 : (at' P (8 * j') + BitVec.ofNat 64 i).toNat = P.toNat + 8 * j' + i := by
        unfold at'
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [vN', hncap, hj', hi])]
        omega
      rcases hq with h | h
      · exact (blk_out8 bd (List.mem_of_getElem? (mb_ch _ _)) (hinB _ (by omega) (by omega))).1 (hfw _ h)
      · rw [X86.Sym.inRange_iff sN'] at h
        omega
  have hl80 : lenAt st1.data.dmem (at' (at' (Fr m) 272) 80) = lenAt st.data.dmem (at' (at' (Fr m) 272) 80) := by
    rw [at_add]
    unfold lenAt
    exact congrArg BitVec.toNat ((hfr 352 24 (by decide) (.inr (by decide))).atR (o := 16) (by decide))
  have hed : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80))
      (lenAt st1.data.dmem (at' (at' (Fr m) 272) 80)) = (memOf st.data.dmem (at' (Fr m) 272)).edges := by
    rw [hl80]
    funext i
    exact pairAt_congr (vec_agree hI.edges hC fun q hq hcq => by
      rcases hcq with h | h
      · exact (blk_out8 bd (List.mem_of_getElem? (mb_ed _ _)) hq).1 (hfw _ h)
      · exact mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 2) (by omega) (mb_ch _ _) (mb_ed _ _)
          (hsub q h) hq) i
  have hW : WrIn st.data.dmem st1.data.dmem (at' (Fr m) 272) fun _ => False := by
    refine ⟨hI, hMC.hNw, hMC.hdr, hC.mono fun q hq => .inl ?_, fun _ h => h.elim, hm1.kept hwf,
      fun q => congrFun (AllocModel.live_congr hreg) q, ?_, ?_⟩
    · rcases hq with h | h
      · refine .inl ?_
        have e5 : (at' (Fr m) (272 + 72)).toNat = (Fr m).toNat + 344 := by
          unfold at'
          rw [toNat_add_ofNat _ _ (by omega_only [hFn])]
        rw [at_add, X86.Sym.inRange_iff (by rw [e5]; omega_only [hFn]), e5]
        omega_only [h, e2, e3, hsp, hcS]
      · exact .inr (.inr (.inr (.inl (hsub q h))))
    · rw [e56, hl1]
      have := hX.room
      rw [hlen] at this
      omega
    · rw [hl80, show at' (at' (Fr m) 272) 80 = at' (Fr m) 352 from at_add (Fr m) 272 80]
      exact bd.rep.edges.le
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := by
    have hch : (memOf st.data.dmem (at' (Fr m) 272)).chains = pairAt st.data.dmem P n := by
      show pairAt _ (ptrAt _ (at' (at' (Fr m) 272) 56)) (lenAt _ (at' (at' (Fr m) 272) 56)) = _
      rw [e56, hP, hlen]
    have hnew : tI mw0 a2 a3 j = (tB mw0 a2 a3 j).nch := by rw [hBn, ← hn]; exact hX.new
    have hC' : tC mw0 a2 a3 j = { tB mw0 a2 a3 j with
        chains := upd (tB mw0 a2 a3 j).chains n (noEdge, noEdge), nch := n + 1 } := by
      show lkC _ _ = _
      unfold lkC
      simp only [hnew, ↓reduceIte, hBn]
    rw [hW.dec, cellW_keep hpg, hed, hl80, e56, hP, hl1,
      pairAt_upd (n := n) (n' := n + 1) (i := n) (by omega) (Nat.le_refl n) hk hv, ← hch, hC', ← hdec]
    rfl
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keeps_reg hm1 g7 hq
  refine .done _ ⟨hpc1, lk_wr kk hW hmem hm1.df hrsp1 (fun o ho => hfr o 8 (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (hfr 60 4 (by decide) (.inl (by decide))) (hfr 80 16 (by decide) (.inl (by decide)))
    (by rw [reg, reg, hkp .r14 (by simp)]), ?_, ?_, ?_, hX.tg⟩
  · rw [reg, hkp .rbx (by simp)]; exact hX.rbx
  · rw [reg, hkp .r15 (by simp)]; exact hX.r15
  · rw [reg, hkp .rbp (by simp)]; exact hX.rbp

end

end X86.Pilot.ExecScalarsLink
