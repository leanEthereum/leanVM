module

public import X86.Pilot.ExecScalarsLinkStepG

/-!
# `cpu::execute::execute_scalars`: the last edge's next and the chain's tail

`pair_half`: a vector of pairs after the second half of slot `i` is written. `lh`: `wH` from `LH` (986), the chain's
last edge's next and its tail the new edge, to the turn's end.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorDefs
open X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- **A vector of pairs after slot `i`'s second half** is written `v`, the change otherwise outside its block. -/
theorem pair_half {d d1 : DataMem} {P : BitVec 64} {n c i v : Nat} {C : BitVec 64 → Prop}
    (hf : SameOutside d d1 C) (hN : P.toNat + c * 8 ≤ 2 ^ 64) (hn : n ≤ c) (hi : i < n)
    (hC : ∀ q, C q → (P.toNat + 8 * i + 4 ≤ q.toNat ∧ q.toNat < P.toNat + 8 * i + 8) ∨
      ¬(P.toNat ≤ q.toNat ∧ q.toNat < P.toNat + c * 8))
    (hv : u32 d1 (at' P (8 * i + 4)) = v) :
    pairAt d1 P n = upd (pairAt d P n) i ((pairAt d P n i).1, v) := by
  have e4 : ∀ j k, j < n → k < 8 → (at' P (8 * j) + BitVec.ofNat 64 k).toNat = P.toNat + 8 * j + k :=
      fun j k hj hk => by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  refine pairAt_upd (by omega) (by omega) (fun j hj hne k hk => hf _ fun h => ?_) ?_
  · rcases hC _ h with h | h
    · rw [e4 j k hj hk] at h
      omega
    · rw [e4 j k hj hk] at h
      omega
  · have hA : Agree d d1 (at' P (8 * i)) 4 := fun k hk => hf _ fun h => by
      rcases hC _ h with h | h
      · rw [e4 i k hi (by omega)] at h
        omega
      · rw [e4 i k hi (by omega)] at h
        omega
    have h0 := hA.u4 (o := 0) (by decide)
    rw [at0] at h0
    rw [h0, hv]
    unfold pairAt
    simp only [hi, ↓reduceIte]

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

omit [AllocModel] [XHost] in
theorem u32_half {d : DataMem} {P : BitVec 64} {i v : Nat} (hv : v < 2 ^ 32)
    (h : wordN d (P + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 v) :
    u32 d (at' P (8 * i + 4)) = v := by
  unfold u32
  rw [← at_add]
  show (wordN _ (P + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4) 4).toNat = _
  rw [h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The memory after `wH`'s writes**: `LK` with `link1`'s memory. -/
theorem lh_post {k : Nat} {m : MachineData} {s : StW S.G} {st st1 : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LH GR k m s a1 a2 a3 mw0 g j st)
    (hC : SameOutside st.data.dmem st1.data.dmem fun q =>
      InRange (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) +
        BitVec.ofNat 64 4) 4 q ∨
      InRange (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80) +
        BitVec.ofNat 64 (8 * ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2) + BitVec.ofNat 64 4) 4 q)
    (hw0 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) +
      BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned)
    (hw4 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80) +
      BitVec.ofNat 64 (8 * ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2) + BitVec.ofNat 64 4) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr14 : reg st1.data .r14 = reg st.data .r14) :
    LK GR m s a1 a2 a3 ((tm mw0 a2 a3 j).link1 (tx a2 a3 j) (ty a2 a3 j)) g st1 := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hok := hX.tg.ok
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tD mw0 a2 a3 j := kk.dec.1
  have e56 : at' (at' (Fr m) 272) 56 = at' (Fr m) 328 := at_add (Fr m) 272 56
  have e80 : at' (at' (Fr m) 272) 80 = at' (Fr m) 352 := at_add (Fr m) 272 80
  have hiC0 := ok_iC hok
  rw [← lkI_A] at hiC0
  have hiC : tI mw0 a2 a3 j < (tD mw0 a2 a3 j).nch := hiC0
  clear hiC0
  have hlen : lenAt st.data.dmem (at' (at' (Fr m) 272) 56) = (tD mw0 a2 a3 j).nch := by rw [← hdec]; rfl
  have hled : lenAt st.data.dmem (at' (at' (Fr m) 272) 80) = (tD mw0 a2 a3 j).ned := by rw [← hdec]; rfl
  have hDn : (tD mw0 a2 a3 j).ned = (tC mw0 a2 a3 j).ned + 1 := rfl
  have hlt := hX.lt
  generalize hL : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 = L at hlt hC hw4
  obtain ⟨cM, cN, cF, cE, csub, -⟩ := vslot kk (o := 56) (i := tI mw0 a2 a3 j) (.inl rfl) (by rw [hlen]; exact hiC)
  obtain ⟨eM, eN, eF, eE, esub, -⟩ := vslot kk (o := 80) (i := L) (.inr rfl) (by rw [hled, hDn]; omega)
  generalize hPc : ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) = Pc at cM cN cF cE csub hC hw0
  generalize hPe : ptrAt st.data.dmem (at' (at' (Fr m) 272) 80) = Pe at eM eN eF eE esub hC hw4
  have cN' := cN
  unfold NoWrap at cN'
  have eN' := eN
  unfold NoWrap at eN'
  have hce : Apart (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 (Pe + BitVec.ofNat 64 (8 * L)) 8 :=
    apart_of_bytes (by decide) (by decide) fun q h1 h2 =>
      mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 2) (j := lenAt st.data.dmem (at' (Fr m) 272) + 3)
        (by omega) (mb_ch _ _) (mb_ed _ _) (csub q h1) (esub q h2)
  have hn1 := ok_ned hok
  have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
    rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
  -- the blocks
  have hlc := hI.chains.le
  rw [hlen] at hlc
  have hle' := hI.edges.le
  rw [hled] at hle'
  obtain ⟨-, -, -, vNc, -, -⟩ := hI.chains.own (by omega)
  obtain ⟨-, -, -, vNe, -, -⟩ := hI.edges.own (by omega)
  rw [hPc] at vNc
  rw [hPe] at vNe
  unfold NoWrap at vNc vNe
  have c4 : (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4).toNat =
      (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)).toNat + 4 := toNat_add_ofNat _ _ (by omega)
  have e4' : (Pe + BitVec.ofNat 64 (8 * L) + BitVec.ofNat 64 4).toNat = (Pe + BitVec.ofNat 64 (8 * L)).toNat + 4 :=
    toNat_add_ofNat _ _ (by omega)
  have hcs : ∀ q, InRange (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4) 4 q →
      InRange (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 q := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [c4]; omega), c4] at h
    rw [X86.Sym.inRange_iff cN']
    omega
  have hes : ∀ q, InRange (Pe + BitVec.ofNat 64 (8 * L) + BitVec.ofNat 64 4) 4 q →
      InRange (Pe + BitVec.ofNat 64 (8 * L)) 8 q := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [e4']; omega), e4'] at h
    rw [X86.Sym.inRange_iff eN']
    omega
  have lk1 := lk_slots kk hC (fun q h => csub q (hcs q h)) (fun q h => esub q (hes q h)) hk1 hdf hrsp hr14
  have hcb : ∀ q, InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1
      (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2 q →
      InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).1
      (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).2 q → False := fun q h1 h2 =>
    mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 2) (j := lenAt st.data.dmem (at' (Fr m) 272) + 3)
      (by omega) (mb_ch _ _) (mb_ed _ _) h1 h2
  have hinc : ∀ q, Pc.toNat ≤ q.toNat → q.toNat < Pc.toNat + capAt st.data.dmem
      (at' (at' (Fr m) 272) 56) * 8 → InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1
        (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2 q := fun q h1 h2 => by
    show InRange (ptrAt _ _) (blkAt _ _ _) q
    unfold blkAt
    simp only [show capAt st.data.dmem (at' (at' (Fr m) 272) 56) ≠ 0 by omega, ↓reduceIte]
    rw [hPc, X86.Sym.inRange_iff vNc]
    exact ⟨h1, h2⟩
  have hine : ∀ q, Pe.toNat ≤ q.toNat → q.toNat < Pe.toNat + capAt st.data.dmem
      (at' (at' (Fr m) 272) 80) * 8 → InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).1
        (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).2 q := fun q h1 h2 => by
    show InRange (ptrAt _ _) (blkAt _ _ _) q
    unfold blkAt
    simp only [show capAt st.data.dmem (at' (at' (Fr m) 272) 80) ≠ 0 by omega, ↓reduceIte]
    rw [hPe, X86.Sym.inRange_iff vNe]
    exact ⟨h1, h2⟩
  have hch1 : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) (tD mw0 a2 a3 j).nch =
      upd (tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)
        (((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).1, (tC mw0 a2 a3 j).ned) := by
    have hc : (tD mw0 a2 a3 j).chains = pairAt st.data.dmem Pc (tD mw0 a2 a3 j).nch := by
      rw [← hlen, ← hPc, ← hdec]; rfl
    rw [hPc, hc]
    refine pair_half hC vNc hlc hiC (fun q h => ?_) (u32_half (by omega) hw0)
    rcases h with h | h
    · rw [X86.Sym.inRange_iff (by rw [c4]; omega), c4, cE] at h
      exact .inl ⟨by omega, by omega⟩
    · exact .inr fun ⟨h1, h2⟩ => hcb q (hinc q h1 h2) (esub q (hes q h))
  have hed1 : pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) (tD mw0 a2 a3 j).ned =
      upd (tD mw0 a2 a3 j).edges L (((tD mw0 a2 a3 j).edges L).1, (tC mw0 a2 a3 j).ned) := by
    have hc : (tD mw0 a2 a3 j).edges = pairAt st.data.dmem Pe (tD mw0 a2 a3 j).ned := by
      rw [← hled, ← hPe, ← hdec]; rfl
    rw [hPe, hc]
    refine pair_half hC vNe hle' (by omega) (fun q h => ?_) (u32_half (by omega) hw4)
    rcases h with h | h
    · exact .inr fun ⟨h1, h2⟩ => hcb q (csub q (hcs q h)) (hine q h1 h2)
    · rw [X86.Sym.inRange_iff (by rw [e4']; omega), e4', eE] at h
      exact .inl ⟨by omega, by omega⟩
  have hfin : { tD mw0 a2 a3 j with
      chains := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) (tD mw0 a2 a3 j).nch
      edges := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) (tD mw0 a2 a3 j).ned } =
      (tm mw0 a2 a3 j).link1 (tx a2 a3 j) (ty a2 a3 j) := by
    rw [hch1, hed1, ← fin_eq, fin_some hX.some, hL]
  rw [hfin] at lk1
  exact lk1

/-- **The last edge's next and the chain's tail** (`LH`, 986) to the turn's end. -/
theorem lh {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LH GR k m s a1 a2 a3 mw0 g j st) {Q : MachineState → Prop}
    (hT : j = 0 → ∀ st', LT GR k m s a1 a2 a3 mw0 g 1 st' → Eventually stepX Q st')
    (hO : j = 1 → ∀ st', DQ GR k m s a1 a2 a3 (mw0.link a2 a3) g st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hok := hX.tg.ok
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tD mw0 a2 a3 j := kk.dec.1
  have e56 : at' (at' (Fr m) 272) 56 = at' (Fr m) 328 := at_add (Fr m) 272 56
  have e80 : at' (at' (Fr m) 272) 80 = at' (Fr m) 352 := at_add (Fr m) 272 80
  have hiC0 := ok_iC hok
  rw [← lkI_A] at hiC0
  have hiC : tI mw0 a2 a3 j < (tD mw0 a2 a3 j).nch := hiC0
  clear hiC0
  have hlen : lenAt st.data.dmem (at' (at' (Fr m) 272) 56) = (tD mw0 a2 a3 j).nch := by rw [← hdec]; rfl
  have hled : lenAt st.data.dmem (at' (at' (Fr m) 272) 80) = (tD mw0 a2 a3 j).ned := by rw [← hdec]; rfl
  have hDn : (tD mw0 a2 a3 j).ned = (tC mw0 a2 a3 j).ned + 1 := rfl
  have hlt := hX.lt
  generalize hL : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 = L at hlt
  obtain ⟨cM, cN, cF, cE, csub, -⟩ := vslot kk (o := 56) (i := tI mw0 a2 a3 j) (.inl rfl) (by rw [hlen]; exact hiC)
  obtain ⟨eM, eN, eF, eE, esub, -⟩ := vslot kk (o := 80) (i := L) (.inr rfl) (by rw [hled, hDn]; omega)
  generalize hPc : ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) = Pc at cM cN cF cE csub
  generalize hPe : ptrAt st.data.dmem (at' (at' (Fr m) 272) 80) = Pe at eM eN eF eE esub
  have cN' := cN
  unfold NoWrap at cN'
  have eN' := eN
  unfold NoWrap at eN'
  have hce : Apart (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 (Pe + BitVec.ofNat 64 (8 * L)) 8 :=
    apart_of_bytes (by decide) (by decide) fun q h1 h2 =>
      mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 2) (j := lenAt st.data.dmem (at' (Fr m) 272) + 3)
        (by omega) (mb_ch _ _) (mb_ed _ _) (csub q h1) (esub q h2)
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8),
      (Pe + BitVec.ofNat 64 (8 * L), 8)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨cM, cN⟩, ⟨eM, eN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact ⟨⟨cF, eF⟩, hce⟩
  let E := Env.ofMachine st.data [(F8 m, 1752), (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8),
      (Pe + BitVec.ofNat 64 (8 * L), 8)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hl368 : E.load 0 368 8 = Pe := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (368 : Nat) = 8 + 360 from rfl, f8_at hs 360, ← hPe, e80]
    unfold PushKit.ptrAt
    exact congrArg (word st.data.dmem) (at_add (Fr m) 352 8).symm
  have hrcx : st.data.regs.get64 .rcx = Pc := by rw [← hPc, e56]; exact hX.rcx
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j) := hX.rax
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 L := by rw [← hL]; exact hX.rdx
  have hm : Match E SH st.data := by
    match_with using [SH] [hrsp8] []
    · rw [Env.base_eq (r := 1) rfl]
      simp only [Sym.eval]
      have h1 : E.regs .rcx = Pc := hrcx
      have h2 : E.regs .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j) := hrax
      rw [h1, h2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8']
      simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
    · rw [Env.base_eq (r := 2) rfl]
      simp only [Sym.eval]
      have h2 : E.regs .rdx = BitVec.ofNat 64 L := hrdx
      rw [hl368, h2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8']
      simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  have hj1 := hX.tg.1
  have hfl := flag_eval (E := E) hj1 hX.rbx
  have hn1 := ok_ned hok
  have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
    rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := hX.r12
  have htr : UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := by
    rw [h12, trunc_ofNat (by omega)]
  have hrsp0 : ∀ {d : MachineData}, d.regs.get64 .rsp = (Sym.ptr 0 8).eval E → rspOf d = rspOf st.data :=
    fun h => (h.trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  have hr12 : E.load 0 24 8 = BitVec.ofNat 64 a2 := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (24 : Nat) = 8 + 16 from rfl, f8_at hs 16]
    exact kk.w16
  -- the blocks
  have hlc := hI.chains.le
  rw [hlen] at hlc
  have hle' := hI.edges.le
  rw [hled] at hle'
  obtain ⟨-, -, -, vNc, -, -⟩ := hI.chains.own (by omega)
  obtain ⟨-, -, -, vNe, -, -⟩ := hI.edges.own (by omega)
  rw [hPc] at vNc
  rw [hPe] at vNe
  unfold NoWrap at vNc vNe
  have c4 : (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4).toNat =
      (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)).toNat + 4 := toNat_add_ofNat _ _ (by omega)
  have e4' : (Pe + BitVec.ofNat 64 (8 * L) + BitVec.ofNat 64 4).toNat = (Pe + BitVec.ofNat 64 (8 * L)).toNat + 4 :=
    toNat_add_ofNat _ _ (by omega)
  have hCof : ∀ {st1 : MachineState},
      SameOutside st.data.dmem st1.data.dmem (fun q => ∃ p ∈ [((1 : Nat), (4 : Nat), (8 : Nat)), (2, 4, 8)],
        ∃ b sz, E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
      SameOutside st.data.dmem st1.data.dmem fun q =>
        InRange (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) +
          BitVec.ofNat 64 4) 4 q ∨
        InRange (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80) +
          BitVec.ofNat 64 (8 * ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2) + BitVec.ofNat 64 4) 4 q := by
    intro st1 hf1
    rw [hPc, hPe, hL]
    refine hf1.mono fun q hq => ?_
    obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
    change ([(F8 m, 1752), (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8), (Pe + BitVec.ofNat 64 (8 * L), 8)] :
      List (BitVec 64 × Nat))[p.1]? = some (b, sz) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inl ?_
      rw [X86.Sym.inRange_iff (by rw [c4]; omega), c4]
      dsimp only at h1 h2
      omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr ?_
      rw [X86.Sym.inRange_iff (by rw [e4']; omega), e4']
      dsimp only at h1 h2
      omega
  have hw : ∀ {S1 : SState} {d : MachineData}, Match E S1 d → S1.regions = [1752, 8, 8] →
      loadSym S1.mem 1 4 4 = .un .trunc .W32 (.reg .r12) → loadSym S1.mem 2 4 4 = .un .trunc .W32 (.reg .r12) →
      wordN d.dmem (Pc + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j) + BitVec.ofNat 64 4) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned ∧
      wordN d.dmem (Pe + BitVec.ofNat 64 (8 * L) + BitVec.ofNat 64 4) 4 =
        BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := fun hm1 hr h0 h4 =>
    ⟨by rw [match_wordN hm1 hwf (r := 1) (sz := 8) (o := 4) (n := 4) (by rw [hr]; rfl) rfl (by decide) (by decide),
        h0]; exact htr,
      by rw [match_wordN hm1 hwf (r := 2) (sz := 8) (o := 4) (n := 4) (by rw [hr]; rfl) rfl (by decide) (by decide),
        h4]; exact htr⟩
  walk_open hp wH hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · ok_split wH_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval E = true := hc1.1
    rw [hfl.1] at h
    obtain rfl : j = 0 := of_decide_eq_true h
    obtain ⟨w0, w4⟩ := hw hm1 g2 g4 g5
    have hkp : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g8 hq
    exact hT rfl st1 (l_next GR (lh_post GR hX (hCof (hm1.sameOutside_within hwf g3)) (by rw [hPc]; exact w0)
      (by rw [hPe, hL]; exact w4) (hm1.kept hwf) hm1.df
      (hrsp0 (reg_of hm1 g1)) (by rw [reg, reg, hkp .r14 (by simp)])) hpc1
      (by rw [reg, hkp .rbp (by simp)]; exact hX.rbp) (reg_of hm1 g6) ((reg_of hm1 g7).trans hfl.2) hX.tg)
  · ok_split wH_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.lit 1)) (.lit 0)).eval E = false := hc1.1
    rw [hfl.1] at h
    have hj : j = 1 := by have := of_decide_eq_false h; omega
    subst hj
    obtain ⟨w0, w4⟩ := hw hm1 g10 g12 g13
    have hkp : ∀ q ∈ [Reg64.rbp, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 g16 hq
    exact hO rfl st1 (l_out GR (lh_post GR hX (hCof (hm1.sameOutside_within hwf g11)) (by rw [hPc]; exact w0)
      (by rw [hPe, hL]; exact w4) (hm1.kept hwf) hm1.df
      (hrsp0 (reg_of hm1 g9)) (by rw [reg, reg, hkp .r14 (by simp)])) hpc1
      (by rw [reg, hkp .rbp (by simp)]; exact hX.rbp) ((reg_of hm1 g15).trans ((eval_ptr rfl 72).trans (f8_at hs 64)))
      ((reg_of hm1 g14).trans hr12))

end

end X86.Pilot.ExecScalarsLink
