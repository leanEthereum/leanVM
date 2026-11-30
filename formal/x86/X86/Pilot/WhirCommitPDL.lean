module

public import X86.Pilot.WhirCommitMain
public import X86.Pilot.WhirCommitPDSDefs
public import X86.Pilot.WhirCommitPDMDefs

/-!
# `commit_words`' contract with the registry kept

The steps' compositions with `RetL` (`PostL`: `Post` and every registry entry at the entry's data bytes kept) in place
of `Ret`: only the return (`MExitOkL`) produces it, the cuts before already carry the registry (`Fx.lv`, `Fx2.lv`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHost] [AllocModel]

def RestAOkL (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, A272 SX k m st → Eventually stepX (RetL SX m) st

def PDOkL (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, D206 SX k m st → Eventually stepX (RetL SX m) st

def RestOkL (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, H50 SX k m st → Eventually stepX (RetL SX m) st

theorem restAL_of {SX k : Nat} (h1 : S1Ok SX k) (h2 : S2Ok SX k) (h3 : S3Ok SX k) (ht : TopOk SX k)
    (hr : RestLOkL SX k) : RestAOkL SX k :=
  fun m hpre st hA => (h1 m hpre st hA).bind fun s1 hH => (h2 m hpre s1 hH).bind fun s2 h2' => by
    have hL : Eventually stepX (L421 SX k m) s2 := by
      rcases h2' with h | h
      · exact .done _ h
      · refine (loopS h3 hpre _ _ s2 rfl h).bind fun s3 h3' => ?_
        rcases h3' with h | h
        · exact .done _ h
        · exact ht m hpre s3 h
    exact hL.bind fun s3 h => hr m hpre s3 h

theorem pdOkL_of {SX k : Nat} (hw : WOk SX k) (hr : RestAOkL SX k) : PDOkL SX k :=
  fun m hpre st hD => (hw m hpre st hD).bind fun s1 h1 => hr m hpre s1 h1

theorem restOkL_of {SX k : Nat} (hb : PBOk SX k) (hc : PCOk SX k) (hd : PDOkL SX k) : RestOkL SX k :=
  fun m hpre st hH => (hb m hpre st hH).bind fun s1 h1 => by
    have hD : Eventually stepX (D206 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopT hc hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hD.bind fun s2 h2 => hd m hpre s2 h2

/-- **The contract with the registry kept**, from the steps. -/
theorem specL_of {SX k : Nat} (he : EntryOk SX k) (ht : KTurnOk SX k) (hb : KBackOk SX k) (hr : RestOkL SX k) :
    Spec (Host.addrOf k) (Pre SX) (PostL SX) := fun m hpre =>
  (he m hpre).bind fun s1 h1 => by
    have hH : Eventually stepX (H50 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopK ht hb hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hH.bind fun s2 h2 => hr m hpre s2 h2

/-! ## With `RegInv` kept -/

def MExitOkRg (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, M538 SX k m ((argsOf m).ld + 1) st → Eventually stepX (RetRg SX m) st

def RestLOkRg (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, L421 SX k m st → Eventually stepX (RetRg SX m) st

def RestAOkRg (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, A272 SX k m st → Eventually stepX (RetRg SX m) st

def PDOkRg (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, D206 SX k m st → Eventually stepX (RetRg SX m) st

def RestOkRg (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, H50 SX k m st → Eventually stepX (RetRg SX m) st

/-- The tree's loop to the return with `PostRg`. -/
theorem loopMRg {SX k : Nat} (ht : MTurnOk SX k) (he : MExitOkRg SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ c n st, (argsOf m).ld + 1 - n = c → M538 SX k m n st → Eventually stepX (RetRg SX m) st := by
  intro c
  induction c with
  | zero =>
    intro n st hc hM
    have : n = (argsOf m).ld + 1 := by have := hM.nle; omega
    subst this
    exact he m hpre st hM
  | succ c ih =>
    intro n st hc hM
    exact (ht m hpre n st hM (by omega)).bind fun s1 h1 => ih (n + 1) s1 (by omega) h1

theorem restLRg_of {SX k : Nat} (hb : BlkOk SX k) (ht : MTurnOk SX k) (he : MExitOkRg SX k) : RestLOkRg SX k :=
  fun m hpre st hL => (hb m hpre st hL).bind fun s1 h1 => loopMRg ht he hpre _ 1 s1 rfl h1

theorem restARg_of {SX k : Nat} (h1 : S1Ok SX k) (h2 : S2Ok SX k) (h3 : S3Ok SX k) (ht : TopOk SX k)
    (hr : RestLOkRg SX k) : RestAOkRg SX k :=
  fun m hpre st hA => (h1 m hpre st hA).bind fun s1 hH => (h2 m hpre s1 hH).bind fun s2 h2' => by
    have hL : Eventually stepX (L421 SX k m) s2 := by
      rcases h2' with h | h
      · exact .done _ h
      · refine (loopS h3 hpre _ _ s2 rfl h).bind fun s3 h3' => ?_
        rcases h3' with h | h
        · exact .done _ h
        · exact ht m hpre s3 h
    exact hL.bind fun s3 h => hr m hpre s3 h

theorem pdOkRg_of {SX k : Nat} (hw : WOk SX k) (hr : RestAOkRg SX k) : PDOkRg SX k :=
  fun m hpre st hD => (hw m hpre st hD).bind fun s1 h1 => hr m hpre s1 h1

theorem restOkRg_of {SX k : Nat} (hb : PBOk SX k) (hc : PCOk SX k) (hd : PDOkRg SX k) : RestOkRg SX k :=
  fun m hpre st hH => (hb m hpre st hH).bind fun s1 h1 => by
    have hD : Eventually stepX (D206 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopT hc hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hD.bind fun s2 h2 => hd m hpre s2 h2

/-- **The contract with the registry and `RegInv` kept**, from the steps. -/
theorem specRg_of {SX k : Nat} (he : EntryOk SX k) (ht : KTurnOk SX k) (hb : KBackOk SX k) (hr : RestOkRg SX k) :
    Spec (Host.addrOf k) (Pre SX) (PostRg SX) := fun m hpre =>
  (he m hpre).bind fun s1 h1 => by
    have hH : Eventually stepX (H50 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopK ht hb hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hH.bind fun s2 h2 => hr m hpre s2 h2

end

end

end X86.Pilot.WhirCommit
