module

public import Elf.X64.Sym.Cfg.Cut2

/-!
# A function's cuts, phase 2: `At2`

`At2 k m0 fsz Out c P g st`: the machine `st` is at cut `c` of a function entered from `m0` (its
code at `k`): as `At` (`Elf.X64.Sym.Cfg.At`) with the frame decided. Memory differs from the
entry's only in the cut's dirty ranges (`Cut2.dirty`), in the outer memory `Out` or where the entry
had no data memory (`Unm`). Every region that is not born is apart from `Out`; a born region
(`Cut2.born`) is outer memory or was not data memory at the entry (an allocator's block); a label region's base is its label.

The rules: `At2.entry2` from the call (label regions placed at their labels, `Cut2.entry`),
`At2.walk`, `At2.next` a leaf at a cut (`edgeOk2`), `At2.next_out` one that drops regions,
`At2.exit` a `ret` leaf, `At2.call` (`Elf.X64.Sym.Cfg.Call2`) a callee's contract at a call leaf.
`At2.arg` gives a pointer argument's facts for a callee's precondition, `Cfg.spec2` a function as a
table of cuts.

Ported from `X86.Cfg.Sim2` and `X86.Cfg.Sim2Kit` of Tom Wambsgans's pull request 909.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host]

/-- **At cut `c`** of a function entered from `m0`, outer memory `Out`, with ghosts `g`. The entry's data
memory is kept, but the bytes `R` with `rel = some R`, which a call into the C library may have unmapped
(`KeptRel`): a function that makes such calls states its cuts with `rel`, from its entry on (`At2.toRel`). -/
structure At2 (k : Nat) (m0 : MachineData) (fsz : Nat) (Out : BitVec 64 → Prop)
    (H : (Nat → BitVec 64) → BitVec 64 → Prop) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st : MachineState) (rel : Option (BitVec 64 → Prop) := none) : Prop where
  pc : st.pc = Host.addrOf (k + c.i)
  fixed : Fixed m0 fsz g
  wf : (c.envAt k g st.data).WFRo
  m : Match (c.envAt k g st.data) c.S st.data
  kept : KeptRel rel m0.dmem st.data.dmem
  frame : SameOutside m0.dmem st.data.dmem
    (fun a => InLim (c.envAt k g st.data) c.dirty a ∨ H g a ∨ Out a ∨ Unm m0 a)
  outer : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
    r ∉ c.born → ∀ i < n, ¬Out (b + BitVec.ofNat 64 i)
  born : ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n,
    Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none
  p : P g st.data

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {S : SState} {rel : Option (BitVec 64 → Prop)}

/-- **A cut of a function that may release memory**, from one that has kept it all. -/
theorem At2.toRel (hA : At2 k m0 fsz Out H A P g st) : At2 k m0 fsz Out H A P g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, Kept.toRel hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **A walk from a cut**. -/
theorem At2.walk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then hp hw hA.wf hret hA.pc hA.m cont

/-- **A leaf at a cut, dropping regions**: at `B` under `σ`, given `B`'s new regions and facts; a
byte `A` may have changed lies in `B`'s dirty ranges, its heap part or the outer memory (a region
`B` drops, such as a callee's return address's slot). -/
theorem At2.next_out (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hvr⟩, hw⟩, hinh⟩, hro⟩, hlim⟩, hbo⟩, hlo⟩ := hok
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have hk := hm.kept_ro hA.wf
  have hwf := hA.wf
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh hro
      (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal
      (fun p hp => vregOk_eval hv hm (List.all_eq_true.mp hvr p hp)) hbd,
    hA.kept.trans hk, ?_, outer_inherit hv hA.outer hinh hbo hfr,
    born_inherit hv hA.born hinh hbo hfr, hP⟩
  have cov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a ∨ Unm m0 a := fun a h =>
    (hcov a h).elim .inl fun h => .inr (h.imp id .inl)
  refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun a h => ?_
  rcases h with (h | h | h | h) | h
  · exact cov a (.inl (inLim_append.mpr (.inl h)))
  · exact cov a (.inr h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact cov a (.inl (inLim_append.mpr (.inr h)))

/-- **A leaf at a cut**: at `B` under `σ`, given `B`'s new regions and facts. -/
theorem At2.next (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel :=
  hA.next_out hm hpc hok hfr hal hbd (fun a h => (hcov a h).imp_right .inl) hP

/-- **A `ret` leaf**: the contract's return, RSP, what the function keeps (`Saved`, for `rel = none`), and
the frame. -/
theorem At2.exit (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk fsz A.toCut S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ SavedRel rel m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc hok
  refine ⟨h1, h2, .of h3 (hA.kept.trans (hm.kept_ro hA.wf)), (hA.frame.trans (hm.sameOutside_within hA.wf (by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2))).mono fun q h => ?_⟩
  rcases h with (h | h | h | h) | h
  · exact .inl (inLim_append.mpr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl (inLim_append.mpr (.inr h))

end

/-! ## The entry -/

/-- The entry's cut: `Cut.entry`'s regions `rest`, then label regions `(l, size)` (the `j`th's base
ghost `18 + j`), their words `lw`, the facts `bd` (a label's alignment). -/
def Cut2.entry (fsz : Nat) (rest : List (Nat × Nat)) (labs : List (Label × Nat))
    (lw : List Write) (ret : Nat := 0) (ro : List Nat := []) (bd : List (Sym × Nat) := []) : Cut2 :=
  { Cut.entry fsz (rest ++ labs.mapIdx fun j q => (18 + j, q.2)) ret with
    words := ⟨0, fsz, 8, .var 16⟩ :: lw
    labels := labs.mapIdx fun j q => (q.1, 1 + rest.length + j)
    ro := ro
    bounds := bd }

/-- The entry's ghosts: the fixed ones, label `j`'s base (ghost `18 + j`) its label. -/
def entryG [Kraken.Labels] (m0 : MachineData) (fsz : Nat) (labs : List (Label × Nat))
    (j : Nat) : BitVec 64 :=
  if h : 18 ≤ j ∧ j - 18 < labs.length then (Kraken.Labels.label! labs[j - 18].1).toBitVec
  else fixedG m0 fsz j

section
variable [Host]

theorem entryG_low {m0 : MachineData} {fsz : Nat} {labs : List (Label × Nat)} {j : Nat}
    (hj : j < 18) : entryG m0 fsz labs j = fixedG m0 fsz j := by
  unfold entryG
  rw [dite_eq_right (by omega)]

/-- **The entry**: the caller's state at the function's address is at the entry cut, given the
environment's well-formedness, the label words' bytes, the regions apart from the outer memory and
the facts `bd` and the function's facts. -/
theorem At2.entry2b {k : Nat} {m0 : MachineData} {fsz : Nat} {rest : List (Nat × Nat)}
    {labs : List (Label × Nat)} {lw : List Write} {ret : Nat} {ro : List Nat} {bd : List (Sym × Nat)}
    {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hwf : ((Cut2.entry fsz rest labs lw ret ro bd).envAt k (entryG m0 fsz labs) m0).WFRo)
    (hk : ∀ w ∈ lw, ∀ i < w.n,
      m0.dmem.get? (((Cut2.entry fsz rest labs lw ret ro bd).envAt k (entryG m0 fsz labs) m0).base
        w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entry fsz rest labs lw ret ro bd).envAt k (entryG m0 fsz labs) m0))
        i))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      ((Cut2.entry fsz rest labs lw ret ro bd).regions (entryG m0 fsz labs))[r]? = some (b, n) →
      ∀ i < n, ¬Out (b + BitVec.ofNat 64 i))
    (hbd : ∀ q ∈ bd,
      (q.1.eval ((Cut2.entry fsz rest labs lw ret ro bd).envAt k (entryG m0 fsz labs) m0)).toNat < q.2)
    (hP : P (entryG m0 fsz labs) m0) :
    At2 k m0 fsz Out H (Cut2.entry fsz rest labs lw ret ro bd) P (entryG m0 fsz labs)
      ⟨m0, Host.addrOf k⟩ := by
  let c := Cut2.entry fsz rest labs lw ret ro bd
  let g := entryG m0 fsz labs
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryG_low hj
  have hb : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [hlow 17 (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hwf.mapped 0 _ _ rfl (fsz + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hb] at this
  have hfix : Fixed m0 fsz g :=
    ⟨fun r => (hlow r.idx (by cases r <;> decide)).trans (fixedG_reg m0 fsz r),
      hlow 16 (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_)
    (fun p hp => ?_) (fun p hp => (by cases hp)) (fun p hp => (by cases hp))
    hbd, Kept.refl _, SameOutside.refl _ _,
    fun r b n hr _ => hout r b n hr, fun r hr => (by cases hr), hP⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 8) rfl fsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr,
        Bool.false_eq_true, ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((c.regions g)[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [c, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some,
          Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
      · show m0.regs.get64 r = g r.idx
        rw [hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut2.entry, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only at hi ⊢
      show m0.dmem.get? (g 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (g 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmap hi
    · exact hk w hw i hi
  · simp only [Cut2.entry, List.mem_mapIdx] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    show ((c.regions g)[1 + rest.length + j]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    simp only [c, Cut2.entry, Cut.entry]
    rw [show 1 + rest.length + j = rest.length + j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show rest.length + j - rest.length = j by omega,
      List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
    simp only [Option.map_some, Option.getD_some]
    show entryG m0 fsz labs (18 + j) = _
    unfold entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show 18 + j - 18 = j by omega]

/-- **The entry** without facts. -/
theorem At2.entry2 {k : Nat} {m0 : MachineData} {fsz : Nat} {rest : List (Nat × Nat)}
    {labs : List (Label × Nat)} {lw : List Write} {ret : Nat} {ro : List Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hwf : ((Cut2.entry fsz rest labs lw ret ro).envAt k (entryG m0 fsz labs) m0).WFRo)
    (hk : ∀ w ∈ lw, ∀ i < w.n,
      m0.dmem.get? (((Cut2.entry fsz rest labs lw ret ro).envAt k (entryG m0 fsz labs) m0).base
        w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entry fsz rest labs lw ret ro).envAt k (entryG m0 fsz labs) m0))
        i))
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      ((Cut2.entry fsz rest labs lw ret ro).regions (entryG m0 fsz labs))[r]? = some (b, n) →
      ∀ i < n, ¬Out (b + BitVec.ofNat 64 i))
    (hP : P (entryG m0 fsz labs) m0) :
    At2 k m0 fsz Out H (Cut2.entry fsz rest labs lw ret ro) P (entryG m0 fsz labs)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2b (bd := []) hwf hk hout (fun _ hq => by cases hq) hP

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {S : SState} {rel : Option (BitVec 64 → Prop)}

/-! ## A callee's precondition -/

/-- Register `r` of the leaf points at bytes `[o, o + len)` of region `j`. -/
def ptrIn (A : Cut) (S : SState) (r : Reg64) (j o len : Nat) : Bool :=
  S.reg r == some (.ptr j o) && decide (o + len ≤ sizeAt A j) && decide (0 < len)

omit [Host] in
theorem regions_of_sizeAt {A : Cut} {g : Nat → BitVec 64} {j n : Nat} (h : n ≤ sizeAt A j)
    (hn : 0 < n) : ∃ b sz, (A.regions g)[j]? = some (b, sz) ∧ sizeAt A j = sz := by
  cases hq : (A.regions g)[j]? with
  | none =>
    rw [Cut.regions_get] at hq
    have : sizeAt A j = 0 := by
      unfold sizeAt
      cases h' : A.rs[j]? with
      | none => rfl
      | some _ => rw [h'] at hq; cases hq
    omega
  | some q => exact ⟨q.1, q.2, rfl, sizeAt_of hq⟩

/-- **A pointer argument**: its value, data memory, not wrapping, apart from the outer memory (when
its region is not born). -/
theorem At2.arg (hA : At2 k m0 fsz Out H A P g st rel) {d1 : MachineData}
    (hm : Match (A.envAt k g st.data) S d1) {r : Reg64} {j o len : Nat}
    (h : ptrIn A.toCut S r j o len = true) (hj : j ∉ A.born) :
    d1.regs.get64 r = (A.envAt k g st.data).base j + BitVec.ofNat 64 o ∧
      Mapped d1.dmem (d1.regs.get64 r) len ∧ NoWrap (d1.regs.get64 r) len ∧
      ∀ i < len, ¬Out (d1.regs.get64 r + BitVec.ofNat 64 i) := by
  simp only [ptrIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hsz⟩, hl⟩ := h
  obtain ⟨b, n, hb, hn⟩ := regions_of_sizeAt (A := A.toCut) (g := g) (j := j) (n := o + len) hsz (by omega)
  have hnw := hA.wf.noWrap j b n hb
  have hval : d1.regs.get64 r = b + BitVec.ofNat 64 o := by
    rw [hm.regs r _ hs]
    show (A.envAt k g st.data).base j + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb, BitVec.ofInt_natCast]
  have hk := hm.kept_ro hA.wf
  rw [hval, Env.base_eq (env := A.envAt k g st.data) hb]
  have hmapA : Mapped st.data.dmem b n := fun i hi => hA.wf.mapped j b n hb i hi
  refine ⟨rfl, (hmapA.of_kept hk).shift (by omega), NoWrap.shift hnw (by omega) hl,
    fun i hi => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hA.outer j b n hb hj (o + i) (by omega)

/-! ## A function as a table of cuts -/

/-- **A function by its cuts**: from each cut `node j`, with its facts `fact j`, the machine reaches
`Q` or another cut of smaller measure `μ`. -/
theorem Cfg.spec2 (node : Nat → Cut2) (heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel →
      Eventually (step1 Host.exe) (fun st' => Q st' ∨ ∃ j' g',
        At2 k m0 fsz Out (heap j') (node j') (fact j') g' st' rel ∧ μ j' g' st'.data < μ j g st.data)
        st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel) : Eventually (step1 Host.exe) Q st :=
  loop (fun n st => ∃ j g, n = μ j g st.data ∧
      At2 k m0 fsz Out (heap j) (node j) (fact j) g st rel)
    (fun _ st ⟨j, g, hn, h⟩ => Eventually.mono (step j g st h) fun _ h' =>
      h'.imp id fun ⟨j', g', h2, hlt⟩ => ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

end

end

end NativeRustcX64.Sym.Cfg
