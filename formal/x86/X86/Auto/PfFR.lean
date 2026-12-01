module

public import X86.Auto.PfFQ
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: from the push's return to the two loaded words
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm vecV hPush)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH cM cB cD cR cC cR2 cI named vH vB vP vC bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [XHost] [AllocModel] in
theorem e0_none {a : BitVec 64} (h : InHints m.dmem (hOf m) hs a ∨ m.dmem.get? a = none) :
    (E0 hs m).dmem.get? a = none := by
  rcases h with h | h
  · exact eraseM_none (.inr h)
  · rw [eraseM_get]
    split
    · rfl
    · exact h

omit [AllocModel] in
/-- A leaf that writes nothing keeps memory. -/
theorem dmem_eq {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    (h0 : limOf S = []) : d.dmem = env.mem0 :=
  Std.ExtHashMap.ext_getElem? fun a => by
    have := (hm.sameOutside_within hwf (writesWithin_limOf S)) a fun ⟨p, hp, _⟩ => by rw [h0] at hp; cases hp
    simpa [Std.ExtHashMap.get?_eq_getElem?] using this

/-- **The block's heap range given back**, then the walk to the first reload. -/
theorem toR (hp : Placed code k) (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) PfFC.cP (IP hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 232 (allocO m 232 cW ++ J') cR (IP hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hblk := hA.p.2.2.2.2.2.2.2.2.2.2.2.1
  have hD := At2H.heapToOut hA rfl (T := PfFC.heapN) (e := (.var 26, .lit 32)) rfl (x := g 26) (l := 32)
    (by simp only [ev_var, ev_lit, vars_envAt]; rfl) (by decide)
  rw [List.append_assoc] at hD
  have hJ' : J1 (E0 hs m) (J ++ bytesJ (g 26) 32) := hJ.append (J1.bytes fun i hi => by
    exact e0_none (hblk _ (in_off _ hi)))
  have hD' : At2H k (E0 hs m) 232 (allocO m 232 cW ++ (J ++ bytesJ (g 26) 32)) cD (IP hs m) g st := hD
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  refine At2H.walkA hp hD' rfl hal vP (by walk_ret) ?_
  auto_leaves (fail "no ret")
    (refine leafToHD hD' (σ0 := PfFC.σR) (B := cR) (P' := IP hs m)
       (by decide +kernel) fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ?_⟩
     · rw [show cR.hregs = [] from rfl] at hq
       cases hq
     · have hd : st'.data.dmem = st.data.dmem := dmem_eq hm hD'.wf (by decide +kernel)
       have hp0 := hD'.p
       unfold IP at hp0 ⊢
       rw [hd]
       auto_ghosts
       exact hp0
     · exact ⟨_, hJ', _, hB, by auto_ghosts⟩)
    (fail "no call")

/-- **The `c` word carved**: its element region `24` is the closure's word. -/
def IC (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IP hs m g d ∧ g 24 = cP m

/-- **Before the address words**: RCX holds `c << (9 - z)` (ghost `35`). -/
def IR2 (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IP hs m g d ∧ g 35 = word m.dmem (cP m) * BitVec.ofNat 64 (2 ^ ((9 - (g 18).toNat) % 64))

/-- **The `idx` word carved**: its element region `25` is the closure's word. -/
def II (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IR2 hs m g d ∧ g 25 = idxP m

/-- **The `c` word carved, the walk to the reload of `idx`'s pointer.** -/
theorem toR2 (hp : Placed code k) (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cR (IP hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cR2 (IR2 hs m) g' st2 ∧
      g' 18 = g 18) st := by
  have hy : (cR.H k g st.data)[3]? = some (g 23, 8) := rfl
  have hC : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cC (IC hs m) (carveG cR cC 24 (.var 23)
      (cR.envAt k g st.data)) st := by
    refine At2H.carveH hA 24 8 3 (.var 23) PfFC.okCC hy ?_ ?_
    · unfold Within
      auto_ghosts
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hp0 := hA.p
      unfold IC IP at *
      auto_ghosts
      exact ⟨hp0, hp0.2.2.2.2.1⟩
  have hal : (rspOf (E0 hs m) - BitVec.ofNat 64 232).toNat % 2 ^ 4 = 0 := halF (m := m) hpre
  refine At2H.walkA hp hC rfl hal vC (by walk_ret) ?_
  auto_leaves (fail "no ret")
    (refine leafToHD hC (σ0 := PfFC.σR) (B := cR2) (P' := IR2 hs m)
       (by decide +kernel) fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hB, by auto_ghosts⟩⟩
     · rw [show cR2.hregs = [] from rfl] at hq
       cases hq
     · have hd : st'.data.dmem = st.data.dmem := dmem_eq hm hC.wf (by decide +kernel)
       have hp0 := hC.p.1
       have hp1 := hC.p.1
       have hS := hp1.2.2.2.2.2.1.sep
       have hl := At2H.ldOwnW (k := k) (c := cC) (g := carveG cR cC 24 (.var 23) (cR.envAt k g st.data)) hS
         (x := cP m) (l := 8) (by simp [ownS, own]) (r := 4) rfl
         (off := 0) (by rw [hC.p.2, BitVec.add_zero]) (by omega) (o := 0) (by omega)
       have hw := (hp1.2.2.2.2.2.2.2.2.1.2.1 8 (cP m, 8) rfl (by omega)).w8
       simp only [BitVec.add_zero, Nat.add_zero] at hl
       unfold IR2 IP at hp0 ⊢
       rw [hd]
       auto_ghosts
       refine ⟨hp0, ?_⟩
       have hl' : Sym.eval (cC.envAt k (carveG cR cC 24 (.var 23) (cR.envAt k g st.data)) st.data) (.load 4 0 8) =
           word m.dmem (cP m) := hl.trans hw
       have h32 := hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
       rw [hl', h32, ap_shl])
    (fail "no call")

/-- **The `idx` word carved.** -/
theorem toI {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cR2 (IR2 hs m) g st) :
    ∃ g', At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cI (II hs m) g' st ∧ g' 18 = g 18 := by
  have hy : (cR2.H k g st.data)[2]? = some (g 22, 8) := rfl
  refine ⟨_, At2H.carveH hA 25 8 2 (.var 22) PfFC.okCI hy ?_ ?_, ?_⟩
  · unfold Within
    auto_ghosts
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · have hp0 := hA.p
    unfold II IR2 IP at *
    auto_ghosts
    exact ⟨hp0, hp0.1.2.2.2.1⟩
  · auto_ghosts

end

end

end X86.Auto.PfF
