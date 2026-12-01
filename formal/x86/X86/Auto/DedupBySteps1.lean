module

public import X86.Auto.DedupByRet
public import X86.Auto.DedupByWalks
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the entry and the first phase's head
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = clOf m ∧ g 19 = reg m .rdx ∧ g 20 = BitVec.ofNat 64 (vlen m) ∧ g 21 = vp m

abbrev iN (g : Nat → BitVec 64) : Nat := (g 22).toNat

/-- The first phase's head: `w` read and kept. -/
def Inv1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Core m d (iN g) (iN g) ∧ (∀ j < vlen m, cur m d j = cur m m j) ∧ iN g < vlen m

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

theorem entry (hp : Placed code k) (hpre : PreV m) :
    Eventually (stepX) (fun st => Ret m st ∨ ∃ g, At2H k m 24 [] c1 (Inv1 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    (auto_ret hE
     have hs : SameOutside m.dmem st'.data.dmem (InRange (W m) 24) := At2H.leafFrame hE rfl hm (by decide +kernel)
     have h1' : _ = _ := hc.1
     simp only [sev_cmp, ev_lit, cmp_ult, decide_eq_true_eq] at h1'
     have hv : vlen m < 2 := by
       have := vlen_lt hpre
       rw [ev_len hpre, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1'
       simpa using h1'
     refine .inl ⟨h1, h2, retPost hpre ⟨hs.mono fun _ h => .inl h, ?_, ?_, Nat.le_refl _⟩ h3⟩
     · rw [show hdrOf m + 16#64 = hdrOf m + BitVec.ofNat 64 16 from rfl,
         hs.word fun i hi => by
           rw [BitVec.add_assoc, ← BitVec.ofNat_add]
           exact hdr_notW hpre (by omega)]
       have := vlen_lt hpre
       exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)
     · rw [out_small hv, Kp_frame hpre hs (Nat.le_refl _)])
    (auto_toH hE c1 (Inv1 m) [Inv1, Keep, iN] with named
     pre (have hs : SameOutside m.dmem st'.data.dmem (InRange (W m) 24) :=
            At2H.leafFrame hE rfl hm (by decide +kernel)
          have hv2 : 2 ≤ vlen m := by
            have := vlen_lt hpre
            have h1' : _ = _ := hc.1
            simp only [sev_cmp, ev_lit, cmp_ult, decide_eq_false_iff_not] at h1'
            rw [ev_len hpre, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1'
            simpa using h1')
     · exact ev_len hpre
     · exact ev_ptr hpre
     · show Core m st'.data 1 1
       have h0 : 0 < vlen m := by omega
       refine ⟨hs.mono fun _ h => .inl h, Nat.le_refl _, Nat.le_refl _, by omega, ?_, fun j h1 h2 =>
         cur_frame hpre hs h2, ⟨0, by omega, cur_frame hpre hs h0⟩⟩
       show [(cur m st'.data 0).toNat] ++ _ = _
       rw [cur_frame hpre hs h0, out_cons m h0, idx_eq]
       rfl
     · exact fun j hj => cur_frame hpre hs hj
     · intro q hq
       cases hq)
    (fail "no call")

end

end

end X86.Auto.DedupBy
