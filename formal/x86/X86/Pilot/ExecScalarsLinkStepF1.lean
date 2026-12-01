module

public import X86.Pilot.ExecScalarsLinkSlot

/-!
# `cpu::execute::execute_scalars`: the edge pushed, the memory after

`lf_post`: from `LF` (969), a change of the edges' length word to one more and of the edges' slot at their length to
`(y, NO_EDGE)` (what `wF` writes) leaves `LK` with the `Mem` `lkD`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- The edges' slot at their length: data memory, not wrapping, apart from the frame, in their block. -/
theorem eslot {k : Nat} {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw0 : MemW}
    {g : S.G} {j : Nat} (hX : LF GR k m s a1 a2 a3 mw0 g j st) :
    let P := ptrAt st.data.dmem (at' (Fr m) 352)
    let sl := P + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)
    Mapped st.data.dmem sl 8 ∧ NoWrap sl 8 ∧ Apart (F8 m) 1752 sl 8 ∧
      sl.toNat = P.toNat + 8 * (tC mw0 a2 a3 j).ned ∧ NoWrap P (capAt st.data.dmem (at' (Fr m) 352) * 8) ∧
      lenAt st.data.dmem (at' (Fr m) 352) = (tC mw0 a2 a3 j).ned ∧
      capAt st.data.dmem (at' (Fr m) 352) ≠ 0 ∧
      (∀ q, InRange sl 8 q → InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).1
        (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).2 q) := by
  dsimp only
  have kk := hX.lk
  have bd := kk.bd
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := kk.dec.1
  have e80 : at' (at' (Fr m) 272) 80 = at' (Fr m) 352 := at_add (Fr m) 272 80
  have hlen : lenAt st.data.dmem (at' (Fr m) 352) = (tC mw0 a2 a3 j).ned := by rw [← hdec, ← e80]; rfl
  have hroom := hX.room
  have hvc := bd.rep.edges
  have hc0 : capAt st.data.dmem (at' (Fr m) 352) ≠ 0 := by omega
  obtain ⟨-, -, -, vN, -, -⟩ := hvc.own hc0
  have hbm : vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8 ∈ memBlocks st.data.dmem (at' (Fr m) 272) :=
    List.mem_of_getElem? (mb_ed _ _)
  have hblk : (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).2 = capAt st.data.dmem (at' (Fr m) 352) * 8 := by
    rw [e80]
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hc0, ↓reduceIte]
  have hb1 : (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).1 = ptrAt st.data.dmem (at' (Fr m) 352) := by
    rw [e80]; rfl
  obtain ⟨sM, sN, sF, sE, -⟩ := slot bd hbm (o := 8 * (tC mw0 a2 a3 j).ned) (n := 8) (by rw [hblk]; omega)
    (by decide)
  rw [hb1] at sM sN sF sE
  have vN' := vN
  unfold NoWrap at vN'
  have sN' := sN
  unfold NoWrap at sN'
  refine ⟨sM, sN, sF, sE, vN, hlen, hc0, fun q hq => ?_⟩
  rw [hblk, hb1, X86.Sym.inRange_iff vN']
  rw [X86.Sym.inRange_iff sN'] at hq
  have : (tC mw0 a2 a3 j).ned < capAt st.data.dmem (at' (Fr m) 352) := by omega
  constructor <;> omega

/-- **The edge pushed.** -/
theorem lf_post {k : Nat} {m : MachineData} {s : StW S.G} {st st1 : MachineState} {a1 a2 a3 : Nat} {mw0 : MemW}
    {g : S.G} {j : Nat} (hX : LF GR k m s a1 a2 a3 mw0 g j st)
    (hC : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((F8 m).toNat + 376 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 384) ∨
        InRange (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 8 q)
    (hl : lenAt st1.data.dmem (at' (Fr m) 352) = (tC mw0 a2 a3 j).ned + 1)
    (hv : (u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (Fr m) 352)) (8 * (tC mw0 a2 a3 j).ned)),
      u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (Fr m) 352)) (8 * (tC mw0 a2 a3 j).ned + 4))) =
        (ty a2 a3 j, noEdge))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr14 : reg st1.data .r14 = reg st.data .r14) : LK GR m s a1 a2 a3 (tD mw0 a2 a3 j) g st1 := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := kk.dec.1
  have e80 : at' (at' (Fr m) 272) 80 = at' (Fr m) 352 := at_add (Fr m) 272 80
  obtain ⟨-, sN, sF, sE, vN, hlen, hc0, hsub⟩ := eslot GR hX
  generalize hn : (tC mw0 a2 a3 j).ned = n at hC hl hv sN sF sE hlen hsub
  generalize hP : ptrAt st.data.dmem (at' (Fr m) 352) = P at hC hv sN sF sE vN hsub
  generalize hsl : P + BitVec.ofNat 64 (8 * n) = sl at hC sN sF sE hsub
  have sN' := sN
  unfold NoWrap at sN'
  have vN' := vN
  unfold NoWrap at vN'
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
  have hroom := hX.room
  rw [hlen] at hroom
  have hfr : ∀ o n', o + n' ≤ 1744 → (o + n' ≤ 368 ∨ 376 ≤ o) →
      Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n' := fun o n' hon hd i hi => hC _ fun hq => by
    have e4 : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hq with ⟨h1, h2⟩ | hq
    · omega_only [h1, h2, e4, e2, e3, hsp, hcS, hd, hi]
    · rw [X86.Sym.inRange_iff sN'] at hq
      omega_only [hq, e4, e2, e3, hsp, hcS, sF', hon, hi]
  have hfw : ∀ q, ((F8 m).toNat + 376 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 384) → InRange (Wn m) nWn q :=
    fun q h => by
      rw [X86.Sym.inRange_iff (show (Wn m).toNat + nWn ≤ 2 ^ 64 by unfold nWn; omega)]
      unfold nWn
      omega_only [h, e3, ew, hsp, hcS]
  have hblk' : ∀ {b : BitVec 64 × Nat}, b ∈ memBlocks st.data.dmem (at' (Fr m) 272) → ∀ {i : Nat},
      (memBlocks st.data.dmem (at' (Fr m) 272))[i]? = some b →
      i ≠ lenAt st.data.dmem (at' (Fr m) 272) + 3 → ∀ q, InRange b.1 b.2 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun {b} hb {i} hi hne q hq => hC _ fun hcq => by
    rcases hcq with h | h
    · exact (blk_out8 bd hb hq).1 (hfw q h)
    · exact mb_disj hI hne hi (mb_ed _ _) hq (hsub q h)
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
    · exact (blk_out8 bd (List.mem_of_getElem? (mb_ed _ _)) (hsub _ h)).2 (inRange_add base_nw hi)
  have hk : ∀ j' < n, j' ≠ n → Agree st.data.dmem st1.data.dmem (at' P (8 * j')) 8 := fun j' hj' _ i hi =>
    hC _ fun hq => by
      have e4 : (at' P (8 * j') + BitVec.ofNat 64 i).toNat = P.toNat + 8 * j' + i := by
        unfold at'
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [vN', hroom, hj', hi])]
        omega
      rcases hq with h | h
      · refine (blk_out8 bd (List.mem_of_getElem? (mb_ed _ _)) ?_).1 (hfw _ h)
        rw [e80]
        show InRange (ptrAt _ _) (blkAt _ _ _) _
        unfold blkAt
        simp only [hc0, ↓reduceIte]
        rw [hP, X86.Sym.inRange_iff vN']
        omega
      · rw [X86.Sym.inRange_iff sN'] at h
        omega
  have hl56 : lenAt st1.data.dmem (at' (at' (Fr m) 272) 56) = lenAt st.data.dmem (at' (at' (Fr m) 272) 56) := by
    rw [at_add]
    unfold lenAt
    exact congrArg BitVec.toNat ((hfr 328 24 (by decide) (.inl (by decide))).atR (o := 16) (by decide))
  have hch : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56))
      (lenAt st1.data.dmem (at' (at' (Fr m) 272) 56)) = (memOf st.data.dmem (at' (Fr m) 272)).chains := by
    rw [hl56]
    funext i
    exact pairAt_congr (vec_agree hI.chains hC fun q hq hcq => by
      rcases hcq with h | h
      · exact (blk_out8 bd (List.mem_of_getElem? (mb_ch _ _)) hq).1 (hfw _ h)
      · exact mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 3) (by omega) (mb_ed _ _) (mb_ch _ _)
          (hsub q h) hq) i
  have hW : WrIn st.data.dmem st1.data.dmem (at' (Fr m) 272) fun _ => False := by
    refine ⟨hI, hMC.hNw, hMC.hdr, hC.mono fun q hq => .inl ?_, fun _ h => h.elim, hk1,
      fun q => congrFun (AllocModel.live_congr hreg) q, ?_, ?_⟩
    · rcases hq with h | h
      · refine .inr (.inl ?_)
        have e5 : (at' (Fr m) (272 + 96)).toNat = (Fr m).toNat + 368 := by
          unfold at'
          rw [toNat_add_ofNat _ _ (by omega_only [hFn])]
        rw [at_add, X86.Sym.inRange_iff (by rw [e5]; omega_only [hFn]), e5]
        omega_only [h, e2, e3, hsp, hcS]
      · exact .inr (.inr (.inr (.inr (hsub q h))))
    · rw [hl56, show at' (at' (Fr m) 272) 56 = at' (Fr m) 328 from at_add (Fr m) 272 56]
      exact bd.rep.chains.le
    · rw [e80, hl]
      omega
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = tD mw0 a2 a3 j := by
    have hed : (memOf st.data.dmem (at' (Fr m) 272)).edges = pairAt st.data.dmem P n := by
      show pairAt _ (ptrAt _ (at' (at' (Fr m) 272) 80)) (lenAt _ (at' (at' (Fr m) 272) 80)) = _
      rw [e80, hP, hlen]
    have hD' : tD mw0 a2 a3 j = { tC mw0 a2 a3 j with
        edges := upd (tC mw0 a2 a3 j).edges n (ty a2 a3 j, noEdge), ned := n + 1 } := by
      show lkD _ _ = _
      unfold lkD
      rw [hn]
    rw [hW.dec, cellW_keep hpg, hch, hl56, e80, hP, hl,
      pairAt_upd (n := n) (n' := n + 1) (i := n) (by omega) (Nat.le_refl n) hk hv, ← hed, hD', ← hdec]
    rfl
  exact lk_wr kk hW hmem hdf hrsp (fun o ho => hfr o 8 (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (hfr 60 4 (by decide) (.inl (by decide))) (hfr 80 16 (by decide) (.inl (by decide))) hr14

end

end X86.Pilot.ExecScalarsLink
