module

public import X86.Pilot.ADRows1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the low challenges' `eq` table (344 to 349)

`eq_table_serial` of a vector's first `c` elements (`eq_pre3`); the walk `w344` and the call: `B349`, the table at
frame offset 256, an extra block.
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

/-- **`eq_table_serial` of a vector's first `c` elements**, into the frame at 256. -/
theorem eq_pre3 (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (himg : X86.Code.ImageLoaded d)
    (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 256) {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d.dmem hs ex) {v : BitVec 64} (hv : v ∈ hs) {c : Nat} (hc0 : c ≠ 0) (hc : c ≤ 58)
    (hcl : c ≤ lenAt d.dmem v) (hsi : reg d .rsi = ptrAt d.dmem v) (hdx : reg d .rdx = BitVec.ofNat 64 c) :
    EqT.Pre 48 d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hW : (MallocKit.W 48 d).toNat = (R0 m).toNat - (stack + 48) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : EqTS.outOf d = fa m 256 := hdi
  have hR : EqTS.rOf d = ptrAt d.dmem v := hsi
  have hK : EqTS.kOf d = c := by
    unfold EqTS.kOf; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have g := hpre.stk.wG
  unfold Apart at g
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have e1 : (W K m).toNat ≤ (MallocKit.W 48 d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W 48 d).toNat + (stack + 48 + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre h.win e1 e2
  -- The vector's block, apart from the window and the registry.
  have hV := hH.vec v hv
  have hle := hV.le
  have hcap0 : capAt d.dmem v ≠ 0 := by omega
  obtain ⟨-, -, hbM, hbN, hbB, -⟩ := hV.own hcap0
  have hblk : blkR d.dmem v 16 = (ptrAt d.dmem v, capAt d.dmem v * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcap0]
  have aPW := heap_fix hH hv (r := (W K m, stack + K + 8)) (by simp [fixL])
  rw [hblk] at aPW
  have aPW' := aPW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aPW'
  unfold Apart at aPW' hbB
  unfold NoWrap at hbN
  have hI : ImgApart [(MallocKit.W 48 d, stack + 48 + 8), (base, size), (EqTS.outOf d, 24)] :=
    fun q hb ⟨r, hr', hq⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> dsimp only at hq
      · rw [inRange_iff (by omega_only [hW, hr0, h4, h1, h2])] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
      · exact hpre.imgSep q hb ⟨(base, size), by simp [wrL], hq⟩
      · rw [hO, inRange_iff (by omega)] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
  obtain ⟨tn, ta, tg⟩ := hpre.tbls ".LCPI.Leaves_4f5325c5.5" (by simp)
  refine ⟨⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], h.df⟩, by rw [hsp]; exact hal,
    by rw [hK]; exact hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    ro_apart hpre mT (by simp) e1 e2⟩, himg, hI, tn, ta, tg, ?_⟩ <;>
    simp -failIfUnchanged only [hO, hR, hK]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]
  · exact fun i hi => hbM i (by omega)
  · unfold NoWrap; omega_only [hbN, hcl, hle]
  · unfold Apart; omega_only [aPW', hW, hw4, hw, h1, h2, h3, h4, hr0, hcl, hle]
  · unfold Apart; omega_only [aPW', f0, f1, f2, hw, hcl, hle]
  · unfold Apart; omega_only [hbB, hcl, hle]

/-- **The low challenges' `eq` table** (349): the table at 256, an extra block. -/
structure B349 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 349)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128]) [blkR st.data.dmem (fa m 256) 16]
  tv : VecAt st.data.dmem (fa m 256) 16
  tl : lenAt st.data.dmem (fa m 256) = 1024
  tq : vecV st.data.dmem (fa m 256) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256
  rbx : st.data.regs.get64 .rbx = fa m 488

omit [XHostV] [AllocModel] in
/-- The rows' headers lie below 256 in the frame. -/
theorem hs4_hdr : ∀ v ∈ hs3 m ++ [fa m 128], v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := fun v hv => by
  simp only [hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩
  · exact .inr ⟨128, rfl, by decide⟩

end

end

end X86.Pilot.ADRows
