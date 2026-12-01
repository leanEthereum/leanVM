module

public import X86.Auto.ViewInv
public import X86.Auto.Frame
public import X86.Auto.BytesOpKit

/-!
# Views at the entry; leaf readers

`At2H.entryV`: the entry cut from a precondition stated as separated cells (the frame with the return address, then
the caller's regions in `entryCut`'s order; any read-only cells besides), in one call: no `Env.wf_of`, no pairwise
`Apart` by hand. `ev_loadN` (a template's narrow load), `copy_wordN` (a decided byte copy read back as a word),
`wordN_leaf` (a leaf's narrow word as its symbolic load): the generic leaf readers.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData}

/-- The entry's regions: the frame (`fsz + 8` bytes with the return address), then `rest`'s. -/
def entryCells (m0 : MachineData) (fsz : Nat) (rest : List (Nat × Nat)) : List Rng :=
  ((17, fsz + 8) :: rest).map fun p => (entryG m0 fsz [] p.1, p.2)

theorem entry_regions {rest : List (Nat × Nat)} {ret : Nat} :
    ((Cut2.entry fsz rest [] [] ret).envAt k (entryG m0 fsz []) m0).regions = entryCells m0 fsz rest := by
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, Cut2.entry, Cut.entry, List.mapIdx_nil,
    List.append_nil, entryCells]

variable [AllocModel] in
/-- **The entry from views**: the frame and the caller's regions separated cells at the entry, each nonempty, apart
from the outer ranges `O`. -/
theorem At2H.entryV {O : List (BitVec 64 × Nat)} {rest : List (Nat × Nat)} {ret : Nat} {ro : List Rng}
    (hS : Sep m0.dmem (entryCells m0 fsz rest) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hO : ∀ c ∈ entryCells m0 fsz rest, ∀ o ∈ O, Apart c.1 c.2 o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entry fsz rest [] [] ret } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCells m0 fsz rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  refine entryO (Env.wf_of ?_ ?_) (fun r b n hb o ho => ?_) honw
  · rw [entry_regions]
    exact allOf_of_forall fun c hc => ⟨hS.map c (List.mem_append_left _ hc), hS.nw c (List.mem_append_left _ hc)⟩
  · rw [entry_regions]
    exact hS.pw.imp_of_mem fun ha hb h => h.apart (hp _ ha) (hp _ hb)
  · have hb' : (entryCells m0 fsz rest)[r]? = some (b, n) := by rw [← entry_regions (k := k) (ret := ret)]; exact hb
    exact hO _ (List.mem_of_getElem? hb') o ho

/-- A template's narrow load, read from memory. -/
theorem ev_loadN {c : Cut} {g : Nat → BitVec 64} {d : MachineData} {r o w : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) (hmap : Mapped d.dmem b n) (ho : o + w ≤ n) :
    (Sym.load r o w).eval (c.envAt k g d) = wordN d.dmem (b + BitVec.ofNat 64 o) w :=
  load_eqN hb hmap ho

end

section
variable [Labels]

/-- **A copy read back as a word**: bytes `[dOff + o, dOff + o + w)` of region `d` after the leaf are bytes from
`sOff + o` of region `s` before it (`copyOk` decided). -/
theorem copy_wordN {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {d dOff s sOff n : Nat} (h : copyOk S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : env.regions[d]? = some (bd, szd)) (hdn : dOff + n ≤ szd) (hs : env.regions[s]? = some (bs, szs))
    (hsm : Mapped env.mem0 bs szs) {o w : Nat} (ho : o + w ≤ n) (hss : sOff + n ≤ szs) :
    wordN m.dmem (bd + BitVec.ofNat 64 (dOff + o)) w = wordN env.mem0 (bs + BitVec.ofNat 64 (sOff + o)) w := by
  refine wordN_of_bytes (fun j hj => ?_) (hsm.shift (by omega))
  have := hm.copy h hd hdn hs (i := o + j) (by omega)
  rw [show dOff + (o + j) = (dOff + o) + j by omega, show sOff + (o + j) = (sOff + o) + j by omega,
    X86.Sym.add_ofNat_add, X86.Sym.add_ofNat_add bs] at this
  exact this

/-- A leaf's narrow word: its symbolic load. -/
theorem wordN_leaf {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.loadSym hwf hb hle hn
  unfold wordN
  rw [h.1]
  simp

end

end

end X86.Auto.V
