module

public import X86.Auto.FindFirstDefs
public import X86.Auto.FindFirstWalks
public import X86.Auto.ViewLoop
public meta import X86.Auto.FindFirstWalks
public meta import X86.Sym

/-!
# `find_first`: the invariants, the entry, `first_nonce`'s contract at the call

The invariant states the function's writes as `PostV`'s cell from the start (`Wr`: only the frame below the return
slot), so every other cell of the entry's views is kept (`keep`) and every return is `Wr` after the leaf's frame
writes. `Inv1` (the head, index `i` = ghost 24): `res m = firstIn pred i n`; `Inv2` (back from `first_nonce`): also
`i < n` and the tag (25) whether batch `w + i` finds a nonce. `fnPre`/`fnTag`: `first_nonce`'s precondition from the
views (`FirstNonce.preV`) and its postcondition as the tag.
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (predV firstIn Enc stV enV bbV)
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = reg m .rdi ∧ g 19 = fromP m ∧ g 20 = laneP m ∧ g 21 = bitsP m ∧ g 22 = tplP m ∧ g 23 = wOf m
abbrev iN (g : Nat → BitVec 64) : Nat := (g 24).toNat
/-- Only the frame below the return slot written: `PostV`'s cell. -/
def Wr (m : MachineData) (d : DataMem) : Prop := SameOutside m.dmem d fun a => ∃ c ∈ [(W m, 2928)], In c a

/-- The head: index `i` next. -/
def Inv1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ iN g ≤ nOf m ∧ res m = firstIn (predB m) (iN g) (nOf m)
/-- Back from `first_nonce`: the tag whether batch `w + i` finds a nonce. -/
def Inv2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv1 m g d ∧ iN g < nOf m ∧ g 25 = if predB m (iN g) then 1 else 0

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-! ## The views kit -/

omit [XHostV] [AllocModel] in
theorem Wr.step {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 2928, 2928)], In c a) :
    Wr m d' := fun a ha => (h a ha).trans (hw a ha)

/-- A cell of the views but the frame, kept. -/
theorem keep (hpre : PreV m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng} (hc : (own m ++ ro m)[j]? = some c)
    (hj : j ≠ 0) : SameOn m.dmem d c :=
  hpre.sep.keepOut (I := [0]) (F := [(W m, 2928)]) (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil) hw j
    c hc
    (by simpa using hj)

theorem nwW (hpre : PreV m) : NoWrap (W m) 2936 := hpre.sep.nw (W m, 2936) (by simp [own])

/-- The words the loop reads, kept. -/
theorem words (hpre : PreV m) {d : DataMem} (hw : Wr m d) :
    word d (fromP m) = frm m ∧ word d (laneP m) = word m.dmem (laneP m) ∧
      wordN d (bitsP m) 1 = wordN m.dmem (bitsP m) 1 ∧ lanesAt d (tplP m) = lanesAt m.dmem (tplP m) :=
  ⟨(keep hpre hw (j := 2) rfl (by decide)).w8, (keep hpre hw (j := 3) rfl (by decide)).w8,
    wordN_congr fun i hi => keep hpre hw (j := 4) rfl (by decide) _ (in_off _ hi),
    FirstNonce.lanes_keep (keep hpre hw (j := 5) rfl (by decide))⟩

/-! ## The entry -/

theorem ev_cap (hpre : PreV m) {o : Nat} (ho : o + 8 ≤ 32) :
    (Sym.load 1 o 8).eval ((cE : Cut2H).envAt k (entryG m 2928 []) m) = word m.dmem (bc m + BitVec.ofNat 64 o) :=
  ev_load (b := m.regs.get64 .rsi) rfl (hpre.sep.map (bc m, 32) (by simp [own])) ho

theorem entryA (hpre : PreV m) : At2H k m 2928 [] cE (fun _ _ => True) (entryG m 2928 []) ⟨m, Host.addrOf k⟩ := by
  have hH : heapOf heapE ((cE : Cut2H).envAt k (entryG m 2928 []) m) = [(fromP m, 8), (laneP m, 8), (bitsP m, 1)] := by
    show [((Sym.load 1 16 8).eval _, ((Sym.lit 8).eval _).toNat), ((Sym.load 1 8 8).eval _, ((Sym.lit 8).eval _).toNat),
      ((Sym.load 1 24 8).eval _, ((Sym.lit 1).eval _).toNat)] = _
    rw [ev_cap hpre (by decide), ev_cap hpre (by decide), ev_cap hpre (by decide)]
    rfl
  exact At2H.entryH (rest := [(4, 32)]) hpre.sep (by simp) hH (by simp) (by simp)

theorem entry (hp : Placed code k) (hpre : PreV m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 2928 [] c1 (Inv1 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine hE.walk hp wE (by walk_ret) ?_
  have e0 := ev_cap (k := k) hpre (o := 0) (by decide)
  have e8 := ev_cap (k := k) hpre (o := 8) (by decide)
  have e16 := ev_cap (k := k) hpre (o := 16) (by decide)
  have e24 := ev_cap (k := k) hpre (o := 24) (by decide)
  rw [BitVec.add_zero] at e0
  auto_leaves cut (auto_toHW hE c1 (Inv1 m) [Inv1, Keep, iN, e0, e8, e16, e24]
    with named pre (have hs := At2H.leafFr hE rfl hm (by decide +kernel)))

end

end

end X86.Auto.FindFirst
