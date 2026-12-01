module

public import X86.Auto.PfFM
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the block's carve and the outer ranges at the push's call
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH cM cB cP cD named vH vB bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The block carved**: its element region `27` is the block. -/
def IB (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IM hs m g d ∧ g 27 = g 26

/-- The block's carve. -/
theorem carveB {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cM (IM hs m) g st) :
    ∃ g', At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g' st ∧ g' 18 = g 18 := by
  have hy : (cM.H k g st.data)[4]? = some (g 26, 32) := rfl
  refine ⟨_, At2H.carveH hA 27 32 4 (.var 26) PfFC.okCB hy ?_ ?_, ?_⟩
  · unfold Within
    auto_ghosts
    omega
  · have hp := hA.p
    unfold IB IM at *
    auto_ghosts
    exact ⟨hp, trivial⟩
  · auto_ghosts

theorem wnd_nw (hp : PreV hs m) : NoWrap (W FR m) (stack + 1096) := by
  have hn' : (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64 := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
  show (W FR m).toNat + (stack + 1096) ≤ 2 ^ 64
  omega_only [hn']

theorem frm_nw (hp : PreV hs m) : NoWrap (rspOf m - BitVec.ofNat 64 216) 224 := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hn' : (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64 := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
  have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e2 := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
  show (rspOf m - BitVec.ofNat 64 216).toNat + 224 ≤ 2 ^ 64
  omega_only [hn', hW, e2, h']

/-- A byte of the frame (below and with the return address) is in one of the two stack cells. -/
theorem fr_in (hp : PreV hs m) {a : BitVec 64} (h1 : (rspOf m - BitVec.ofNat 64 232).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m - BitVec.ofNat 64 232).toNat + 240) : In (wnd m) a ∨ In (frm m) a := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e1 := toNat_below (x := rspOf m) (c := 232) (by omega_only [h'])
  have e2 := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
  by_cases hlt : a.toNat < (rspOf m).toNat - 216
  · left
    show InRange (W FR m) (stack + 1096) a
    rw [inRange_iff (wnd_nw hp)]
    omega_only [h1, hlt, hW, e1, h']
  · right
    show InRange (rspOf m - BitVec.ofNat 64 216) 224 a
    rw [inRange_iff (frm_nw hp)]
    omega_only [h2, hlt, e1, e2, h']

omit [AllocModel] in
theorem heapB {g : Nat → BitVec 64} {d : MachineData} :
    cB.H k g d = [(g 2, 160), (g 21, 16), (g 22, 8), (g 23, 8), (g 26, 32)] := by
  show [((Sym.var 2).eval _, ((Sym.lit 160).eval _).toNat), ((Sym.var 21).eval _, ((Sym.lit 16).eval _).toNat),
    ((Sym.var 22).eval _, ((Sym.lit 8).eval _).toNat), ((Sym.var 23).eval _, ((Sym.lit 8).eval _).toNat),
    ((Sym.var 26).eval _, ((Sym.lit 32).eval _).toNat)] = _
  simp only [ev_var, ev_lit, vars_envAt]
  rfl

/-- **The header's and the hints' bytes are in none of the ranges the push's call leaf may have written** besides the
outer ones: the dirty and written ranges, the heap ranges. -/
theorem notR {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hV1 : HintsV st1.data.dmem (ownS m ++ [(g 26, 32)]) (ro m) (hOf m) (hsZ hs m (g 18).toNat)) {a : BitVec 64}
    (ha : In (hOf m, 24) a ∨ InHints st1.data.dmem (hOf m) (hsZ hs m (g 18).toNat) a) :
    ¬ (InLim (cB.envAt k g st.data) (cB.dirty ++ limOf vB.S1) a ∨ InOuter (cB.H k g st.data) a) := by
  obtain ⟨⟨hz, h19, h21, h22, h23, -⟩, h27⟩ := id hA.p
  have hH : (ownS m ++ [(g 26, 32)])[4]? = some (hOf m, 24) := rfl
  have no : ∀ c, (∃ i, (ownS m ++ [(g 26, 32)])[i]? = some c ∧ i ≠ 4) → In c a → False :=
    fun c hc hin => hV1.outX hH (.inl hc) hin ha
  have hnw : ∀ c ∈ ownS m ++ [(g 26, 32)], NoWrap c.1 c.2 := fun c hc =>
    hV1.sep.nw c (List.mem_append_left _ (List.mem_append_left _ hc))
  intro hR
  rcases hR with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨o, ho, hin⟩
  · have hall : (cB.dirty ++ limOf vB.S1).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 240)) ||
        (q.1 == 1 && decide (q.2.2 ≤ 16)) || (q.1 == 4 && decide (q.2.2 ≤ 32))) = true := by decide +kernel
    have hq' := List.all_eq_true.mp hall q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    have hrg : (cB.envAt k g st.data).regions[q.1]? = (cB.rs[q.1]?).map fun p => (g p.1, p.2) := by
      show (cB.regions g)[q.1]? = _
      rw [Cut.regions_get]
    rcases hq' with (⟨h0, hle⟩ | ⟨h0, hle⟩) | ⟨h0, hle⟩
    · rw [h0, show cB.rs[0]? = some (17, 240) from rfl] at hrg
      rw [h0, hrg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
      have h17 : g 17 = rspOf m - BitVec.ofNat 64 232 := Fixed.frame (m0 := E0 hs m) hA.fixed
      rw [h17] at h1 h2
      rcases fr_in hpre (a := a) (by omega) (by omega) with h | h
      · exact no (wnd m) ⟨0, rfl, by decide⟩ h
      · exact no (frm m) ⟨1, rfl, by decide⟩ h
    · rw [h0, show cB.rs[1]? = some (4, 16) from rfl] at hrg
      rw [h0, hrg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
      have h4 : g 4 = curOf m := Fixed.rsi (m0 := E0 hs m) hA.fixed
      rw [h4] at h1 h2
      refine no (curOf m, 16) ⟨2, rfl, by decide⟩ ?_
      show InRange (curOf m) 16 a
      rw [inRange_iff (hnw (curOf m, 16) (by simp [ownS, own]))]
      dsimp only
      omega
    · rw [h0, show cB.rs[4]? = some (27, 32) from rfl] at hrg
      rw [h0, hrg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
      rw [h27] at h1 h2
      refine no (g 26, 32) ⟨10, rfl, by decide⟩ ?_
      show InRange (g 26) 32 a
      rw [inRange_iff (hnw (g 26, 32) (by simp))]
      dsimp only
      omega
  · rw [heapB] at ho
    have h2 : g 2 = pathOf m := Fixed.rcx (m0 := E0 hs m) hA.fixed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rw [h21, h22, h23, h2] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact no (pathOf m, 160) ⟨6, rfl, by decide⟩ hin
    · exact no (pkP m, 16) ⟨7, rfl, by decide⟩ hin
    · exact no (idxP m, 8) ⟨8, rfl, by decide⟩ hin
    · exact no (cP m, 8) ⟨9, rfl, by decide⟩ hin
    · exact no (g 26, 32) ⟨10, rfl, by decide⟩ hin

/-- **The header's and the hints' bytes are in the outer ranges `J`** at the push's call leaf. -/
theorem hdrJ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data)
    (hV1 : HintsV st1.data.dmem (ownS m ++ [(g 26, 32)]) (ro m) (hOf m) (hsZ hs m (g 18).toNat))
    (hM1 : HintsMov m.dmem st1.data.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m (g 18).toNat)) {a : BitVec 64}
    (ha : In (hOf m, 24) a ∨ InHints st1.data.dmem (hOf m) (hsZ hs m (g 18).toNat) a) : InOuter J a := by
  have hH : (ownS m ++ [(g 26, 32)])[4]? = some (hOf m, 24) := rfl
  have hf : SameOutside (E0 hs m).dmem st1.data.dmem (fun a =>
      (InLim (cB.envAt k g st.data) (cB.dirty ++ limOf vB.S1) a ∨ InOuter (cB.H k g st.data) a) ∨
        InOuter (allocO m 232 cW ++ J) a) := (At2H.leafFoot hA hm).mono fun a h => by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  have hd : (st1.data.dmem.get? a).isSome := by
    rcases ha with h | h
    · obtain ⟨j, hj, e⟩ := in_off_eq h
      rw [e]
      exact hV1.sep.map (hOf m, 24) (by simp [ownS, own]) j hj
    · obtain ⟨c, hc, hin⟩ := inHints_cells h
      obtain ⟨j, hj, e⟩ := in_off_eq hin
      rw [e]
      exact hV1.sep.map c (by simp [hc]) j hj
  have he : XH hs m a ∨ m.dmem.get? a = none := by
    rcases ha with h | h
    · exact .inl (.inl h)
    · exact HintsMov.erased hM1 (fun a h => .inr h) h
  refine inJ_of_frame (m0 := m) (X := XH hs m) hf he hd (notR hpre hA hV1 ha) fun ⟨o, ho, hin⟩ => ?_
  simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · refine hV1.outX hH (.inl ⟨0, rfl, by decide⟩) (a := a) (in_wi (c' := (winBase m 232 cW, stack + cW))
      ?_ (wnd_nw hpre) hin) ha
    rw [PfF.winBase_eq]
    exact ⟨Nat.le_refl _, by show (W FR m).toNat + (stack + 1080) ≤ (W FR m).toNat + (stack + 1096); omega⟩
  · rcases ha with h | h
    · exact not_in_apart (hV1.sep.nw (hOf m, 24) (by simp [ownS, own])) base_nw
        (hV1.sep.reg (hOf m, 24) (by simp [ownS, own])) h hin
    · obtain ⟨c, hc, hin'⟩ := inHints_cells h
      exact not_in_apart (hV1.sep.nw c (by simp [hc])) base_nw (hV1.sep.reg c (by simp [hc])) hin' hin

end

end

end X86.Auto.PfF
