module

public import X86.Pilot.ADRows3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the low `eq` table as scalars (349 to 356)

`from_iter` of the table's 1024 elements (`to_scalar` keeps the bytes) into frame offset 208: `B356`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`from_iter` of an extra block's first `L` bytes** (a vector's elements) into the frame at `o`. -/
theorem fi_pre (hpre : Pre K Kc m) {d : MachineData} (hwin : Mapped d.dmem (W K m) (stack + K + 8))
    (hdf : d.df = false) (hsp : rspOf d = R0 m) {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d.dmem hs ex) {x : BitVec 64 × Nat} (hx : x ∈ ex) (hxM : Mapped d.dmem x.1 x.2)
    (hxB : Apart x.1 x.2 base size) {L : Nat} (hL : L ≤ x.2) (hL0 : L ≠ 0)
    (hL63 : L < 2 ^ 63) (hL16 : L % 16 = 0) (hend : x.1.toNat + L < 2 ^ 64) {o : Nat} (ho : o + 24 ≤ 1000)
    (hdi : reg d .rdi = fa m o)
    (hsi : reg d .rsi = x.1) (hdx : reg d .rdx = x.1 + BitVec.ofNat 64 L) : FromIter4.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (FromIter4.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromIter4.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have g := hpre.stk.wG
  unfold Apart at g
  have aXW := ex_fix hH hx (r := (W K m, stack + K + 8)) (by simp [fixL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aXW
  unfold Apart at aXW hxB
  have hlen : FromIter4.lenOf d = L := by
    unfold FromIter4.lenOf; rw [hdx, hsi, BitVec.add_comm x.1, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsrc : FromIter4.srcOf d = x.1 := hsi
  have hO : FromIter4.outOf d = fa m o := hdi
  have e1 : (W K m).toNat ≤ (FromIter4.W d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (FromIter4.W d).toNat + (stack + 304) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre hwin e1 e2
  refine ⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], by rw [hsp]; exact hal, hWp.1, hWp.2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩ <;> simp -failIfUnchanged only [hlen, hsrc, hO]
  · unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g]
  · rw [hdx, toNat_add_ofNat _ _ hend]; omega
  · exact hL63
  · exact hL16
  · exact fun i hi => hxM i (by omega)
  · unfold Apart; omega_only [aXW, hW, hw4, hw, h1, h2, h3, h4, hr0, hL]
  · unfold Apart; omega_only [hxB, hL]
  · unfold Apart; omega_only [aXW, f0, f1, f2, hw, hL]
  · exact (win_part hpre hwin f1 f2).1
  · exact (win_part hpre hwin f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]

/-- **The low `eq` table as scalars** (356): the table still an extra block, its copy at 208. -/
structure B356 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 356)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128] ++ [fa m 208]) [blkR st.data.dmem (fa m 256) 16]
  tv : VecAt st.data.dmem (fa m 256) 16
  tl : lenAt st.data.dmem (fa m 256) = 1024
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256)

omit [XHostV] [AllocModel] in
/-- The headers before the low `eq` copy, apart from it. -/
theorem hs4_208 : ∀ v ∈ hs3 m ++ [fa m 128], v = sv m ∨ ∃ o', v = fa m o' ∧ o' + 24 ≤ 488 ∧
    (o' + 24 ≤ 208 ∨ 208 + 24 ≤ o') := fun v hv => by
  simp only [hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide⟩

/-- **The vectors through a walk writing the return slot.** -/
theorem walk_vecs (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256)
    (hf : SameOutside d d' (InLim m [(0, 0, 8)])) : ∀ v ∈ hs, vecV d' v = vecV d v := fun v hv => by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  refine vecV_keep hf (fun i hi hx => ?_) fun i hi hx => ?_
  · have := hlim _ hx
    rcases hhs v hv with rfl | ⟨o, rfl, ho⟩
    · have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      have hvn := hpre.sNw
      unfold Apart at aSW
      unfold NoWrap at hvn
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    · rw [faI_nat hpre (by omega)] at this; omega
  · obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
    have := hlim _ hx
    omega

/-- The table's block ends below the top of the address space: `from_iter`'s contract reads the slice's end pointer
as a number above its start (`FromIter4.Pre.le`), which fails only for a block of exactly 1024 elements ending at
`2^64`. -/
def EndBelow (k K Kc : Nat) : Prop :=
  ∀ m n st, Pre K Kc m → B349 k K m n st → (ptrAt st.data.dmem (fa m 256)).toNat + 16384 < 2 ^ 64

end

end

end X86.Pilot.ADRows
