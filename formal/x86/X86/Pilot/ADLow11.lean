module

public import X86.Pilot.ADLow10
import all X86.Pilot.ADLowWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: the loop's foot (306 to 274 or 314)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADLowW X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Past the last claim** (at directive `j`): `powers`' block (pointer at frame word 48, capacity at 176) one of the
extra blocks `ex`, the low weights all computed. -/
structure L314 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64 × Nat) (j : Nat) (ex : List (BitVec 64 × Nat))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((48, P.1) :: (176, BitVec.ofNat 64 P.2) :: (160, BitVec.ofNat 64 (vars m)) :: wsT m)
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  hp : Heap K m st.data.dmem (hs3 m) ex
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  p1 : 1 ≤ P.2
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 (nc m)
  sm : SumsAt m st.data.dmem

/-- `A306`'s memory through the foot's walk (frame word 8 written). -/
theorem a306_walk (hpre : Pre K Kc m) {k n i : Nat} {P : BitVec 64 × Nat} {st st1 : MachineState}
    (hA : A306 k K m n i P st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 16, 24)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = G m) :
    Body K m st1 ∧ Heap K m st1.data.dmem (hs3 m) [(P.1, 16 * P.2)] ∧ SumsAt m st1.data.dmem ∧
      FsAt m st1.data.dmem (gl (inOf m) n).1 ∧ (∀ v ∈ hs3 m, vecV st1.data.dmem v = vecV st.data.dmem v) ∧
      (∀ t < nc m, word128 st1.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t) ∧
      Mapped st1.data.dmem P.1 (16 * P.2) ∧
      (∀ o, o + 8 ≤ 8 ∨ 16 ≤ o → o + 8 ≤ 1000 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o)) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hl : ∀ q, InLim m [(0, 16, 24)] q → (R0 m).toNat + 16 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 24 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hLo : ∀ q, InLim m [(0, 16, 24)] q → Lo K m q := fun q h => lo_nat hpre (by have := hl q h; omega)
    (by have := hl q h; omega)
  have hW3 : ∀ q, InLim m [(0, 16, 24)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h =>
    ⟨(hLo q h).1, by have := (hLo q h).2; omega⟩
  have hhd : ∀ v ∈ hs3 m, ∀ j < 24, ¬InLim m [(0, 16, 24)] (v + BitVec.ofNat 64 j) := fun v hv j hj hx => by
    rcases hs3_hdr40 v hv with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hW3 _ hx) j hj rfl
    · have := hl _ hx; rw [faI_nat hpre (by omega)] at this; omega
  refine ⟨body_lo hpre hA.bd hf1 hLo hk1 hdf1 hsp1, heap_lo hpre hA.hp hf1 hW3 hhd hk1, sums_lo hpre hA.sm hf1 hLo,
    fsAt_keep hA.fs hf1 fun j hj hx => by have := hl _ hx; rw [fs_nat hpre hj] at this; omega,
    fun v hv => vecV_keep hf1 (hhd v hv) fun j hj hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hj
      have := hl _ hx; omega,
    fun t ht => (word128_congr fun jj hjj => hf1 _ fun hx => ?_).trans (hA.pw.2 t ht), hA.pmap.of_kept hk1,
    fun o ho ho' => word_congr fun j hj => hf1 _ fun hx => ?_⟩
  · have := hl _ hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have hle := hA.pw.1
    obtain ⟨-, hout⟩ := ex_ok hpre hA.hp (x := (P.1, 16 * P.2)) (by simp) hA.pnw (i := 16 * t + jj) (by omega)
    dsimp only at hout
    omega
  · have := hl _ hx
    rw [faI_nat hpre (by omega)] at this
    omega

end

end

end X86.Pilot.ADLow
