module

public import X86.Pilot.GetOrInsertRH

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop, an old slot

`wL` from 68 reads old slot `i` (as at the entry: the rehash writes elsewhere, `oldEq`): empty, `RC (i + 1)` at the
head (`rEmpty`); a tag 2 is excluded by the precondition; full, the `slot` call (`rFull` in `GetOrInsertRS`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- The old table's numbers. -/
structure NO (m : MachineData) (Q : BitVec 64) : Prop where
  nq : NQ m Q
  n0 : nOf m ≠ 0
  pnw : (ptrW m).toNat + 24 * nOf m ≤ 2 ^ 64
  pW : (ptrW m).toNat + 24 * nOf m ≤ (WR 160 m).toNat ∨ (WR 160 m).toNat + (stack + 200) ≤ (ptrW m).toNat
  ph : (ptrW m).toNat + 24 * nOf m ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 32 ≤ (ptrW m).toNat
  pG : (ptrW m).toNat + 24 * nOf m ≤ base.toNat ∨ base.toNat + size ≤ (ptrW m).toNat
  pQ : (ptrW m).toNat + 24 * nOf m ≤ Q.toNat ∨ Q.toNat + 24 * szOf m ≤ (ptrW m).toNat
  nsz : 2 * nOf m ≤ szOf m

theorem no_of {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d Q (24 * szOf m))
    (hn : nOf m ≠ 0) : NO m Q := by
  have N := nq_of hpre hF
  have T := hpre.tbl hn
  have a := AllocZeroed.fresh_apart hF (by have := N.sz16; omega) T.map (by omega) T.nw
  have tnw := T.nw
  have tW := T.tW
  have th := T.th
  have tG := T.tG
  unfold Apart at a tW th tG
  unfold NoWrap at tnw
  exact ⟨N, hn, tnw, tW, th, tG, by omega, by unfold szOf newSize; omega⟩

/-- The old table as at the entry, outside the rehash's writes. -/
theorem oldEq {m : MachineData} {Q : BitVec 64} (O : NO m Q) {d : DataMem} (hf : SameOutside m.dmem d (FR m Q))
    {b : Nat} (hb : b < 24 * nOf m) : d.get? (ptrW m + BitVec.ofNat 64 b) = m.dmem.get? (ptrW m + BitVec.ofNat 64 b) :=
  hf _ fun hx => by
    have N := O.nq
    have g := N.geo
    have gw := g.w
    have pnw := O.pnw
    have pW := O.pW
    have ph := O.ph
    have pG := O.pG
    have pQ := O.pQ
    have qnw := N.qnw
    have hnw := N.hnw
    have bnw := N.bnw
    have ha : (ptrW m + BitVec.ofNat 64 b).toNat = (ptrW m).toNat + b := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx; omega
    · rw [inRange_iff (by omega), ha] at hx; omega
    · rw [inRange_iff (by omega), ha] at hx; omega
    · have gtop := g.top
      have glo := g.lo
      rw [inRange_iff (by omega), ha] at hx
      omega

/-- An old slot's word as at the entry. -/
theorem oldWord {m : MachineData} {Q : BitVec 64} (O : NO m Q) {d : DataMem} (hf : SameOutside m.dmem d (FR m Q))
    {i o : Nat} (hi : i < nOf m) (ho : o + 8 ≤ 24) :
    word d (ptrW m + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
      word m.dmem (ptrW m + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact oldEq O hf (by omega)

variable [XHostV]

/-- An old slot's environment: the frame, the slot. -/
abbrev EL (k : Nat) (m : MachineData) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176), (ptrW m + BitVec.ofNat 64 (24 * i), 24)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec

theorem EL_wf {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {d : MachineData}
    (hR : RC m Q i d) (hi : i < nOf m) : (EL k m i d).WF := by
  have O := no_of hpre hR.fresh (by omega)
  have g := O.nq.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have pnw := O.pnw
  have pW := O.pW
  have hk := hR.cf.kept
  have T := hpre.tbl O.n0
  have hpi : (ptrW m + BitVec.ofNat 64 (24 * i)).toNat = (ptrW m).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have m0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
  have m1 : Mapped d.dmem (ptrW m + BitVec.ofNat 64 (24 * i)) 24 := (T.map.shift (by omega)).of_kept hk
  env_auto

theorem EL_match {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {d : MachineData}
    (hR : RC m Q i d) : Match (EL k m i d) SL d := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gal := g.al
  match_auto using [SL] [hR.rsp, hR.rdi, hR.r14]

/-- An old slot's word through the environment: as at the entry. -/
theorem EL_load {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {d : MachineData}
    (hR : RC m Q i d) (hi : i < nOf m) {o : Nat} (ho : o + 8 ≤ 24) :
    (Sym.load 1 o 8).eval (EL k m i d) = word m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + o)) := by
  have O := no_of hpre hR.fresh (by omega)
  have T := hpre.tbl O.n0
  have pnw := O.pnw
  rw [show (Sym.load 1 o 8).eval (EL k m i d) = (EL k m i d).load 1 o 8 from rfl,
    load_eq (r := 1) rfl ((T.map.shift (by omega)).of_kept hR.cf.kept) ho, oldWord O hR.frame hi ho,
    BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **An empty old slot**: `RC (i + 1)` at the head. -/
theorem rEmpty {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState}
    (hR : RC m Q i st.data) (hi : i < nOf m) (ht : tagAt m.dmem (ptrW m) i = 0) {st' : MachineState}
    (hm' : Match (EL k m i st.data) wL.S0 st'.data) : RC m Q (i + 1) st'.data := by
  have hwf := EL_wf (k := k) hpre hR hi
  ok_split wL_ok with a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a4
  have hnone : tOf m i = none := by simp only [tOf, view, ht, ↓reduceIte]
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a4
  obtain ⟨gr, -, r14, rcx, rdi, rsi, rbx, rsp, cf, w20, w24, w32, w40, w48, w56, w64, h0, h8, h16, h24, p0, fresh,
    adds, tags, tbl, frame⟩ := hR
  have hr : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi], reg st'.data q = reg st.data q := fun q hq => reg_all hm' a3 hq
  rw [← hd] at w20 w24 w32 w40 w48 w56 w64 h0 h8 h16 h24 tags tbl
  refine ⟨gr, hi, ?_, (hr .rcx (by simp)).trans rcx, (hr .rdi (by simp)).trans rdi,
    (hr .rsi (by simp)).trans rsi, (hr .rbx (by simp)).trans rbx,
    (reg_of hm' a2).trans ((eval_ptr rfl 16).trans (rsp.symm.trans rsp)),
    ⟨fun p hp => hd ▸ cf.words p hp, hm'.df.trans cf.df, hd ▸ cf.kept⟩, w20, w24, w32, w40, w48, w56, w64, h0, h8,
    h16, h24, p0, hd ▸ fresh, hd ▸ adds, tags, fun j hj => (tbl j hj).trans ?_, hd ▸ frame⟩
  · rw [show reg st'.data .r14 = _ from reg_of hm' a1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r14) = _
    rw [r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  · simp only [rehashT, hnone]

end

end

end X86.Pilot.GetOrInsert
