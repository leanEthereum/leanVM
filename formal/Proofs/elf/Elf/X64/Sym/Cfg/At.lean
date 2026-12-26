module

public import Elf.X64.Sym.Cfg.Cut

/-!
# A function's cuts: `At`, entry, edges, calls and the exit

`At k m0 fsz c X P g st`: the machine `st` is at cut `c` of a function entered from `m0` (its code at `k`): the template
holds with ghosts `g` (`Cut.S`), the fixed ghosts are the caller's (`Fixed`: ghost `r.idx` is register `r`, 16 the
return address, 17 the frame's base, `fsz` below RSP), the caller's bytes stay mapped (but the bytes `R` of
`rel = some R`, which a call into the C library may have unmapped: `KeptRel`; the cuts of a function that
makes such calls state `rel` from the call on, `At.ret_rel`), memory
outside `X g` is the caller's, and the function's own facts `P g` hold. Region 0 of every cut is the frame,
`[base, base + fsz + 8)` with ghost 17 as base and the return address its last word (`Cut.entry`).

The rules: `At.entry` from the call, `At.walk` a walk from a cut, `At.next` a leaf at a cut (`edgeOk`), `At.call` a
callee's contract at a call leaf (`callOk`), `At.exit` a `ret` leaf (`exitOk`). Each check is one `decide +kernel`;
what is left is the frame's growth (`X`), the facts `P` and any fresh region's or alias's place.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The bytes of the ranges `(r, lo, hi)` of `lim`, in `env`'s regions. -/
def InLim (env : Env) (lim : List (Nat × Nat × Nat)) (a : BitVec 64) : Prop :=
  ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2

/-- The bytes `[lo, hi)` of `A`'s region `r` miss the ranges of `lim`, each inside its region, which is
not read-only. -/
def avoid (A : Cut) (r lo hi : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => !A.ro.contains q.1 &&
    ((q.1 != r || decide (hi ≤ q.2.1) || decide (q.2.2 ≤ lo)) && decide (q.2.2 ≤ sizeAt A q.1))

/-- The entry's cut: the frame (region 0, RSP at `fsz`, the return address above it), the regions `rest` (bases among
the fixed ghosts), every register its caller's value, a region's base as a pointer. -/
def Cut.entry (fsz : Nat) (rest : List (Nat × Nat)) (ret : Nat := 0) : Cut where
  i := 0
  rs := (17, fsz + 8) :: rest
  regs := allRegs.map fun r => (r, if r == .rsp then .ptr 0 fsz else match findVar r.idx rest with
    | some j => .ptr (j + 1) 0
    | none => .var r.idx)
  words := [⟨0, fsz, 8, .var 16⟩]
  ret := ret

/-- The fixed ghosts at the entry. -/
def fixedG (m0 : MachineData) (fsz : Nat) (j : Nat) : BitVec 64 :=
  if j = 16 then word m0.dmem (rspOf m0) else if j = 17 then rspOf m0 - BitVec.ofNat 64 fsz
  else match allRegs.find? (fun r => r.idx == j) with
    | some r => m0.regs.get64 r
    | none => 0

/-- A leaf's edge to `B`: `σ` keeps the fixed ghosts, the registers and words check, the first `p` regions are `A`'s,
the writes lie in `lim`. -/
def edgeOk (σ : List (Nat × Sym)) (A B : Cut) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  σ.all (fun q => decide (18 ≤ q.1)) && B.regs.all (regOk σ [] A B S) && B.vregs.all (vregOk σ [] A B S) &&
    B.words.all (wordOk σ [] A B S) && inherits σ [] A B p && roOk σ [] A B p &&
    writesWithin S lim

/-- A `ret` leaf: to the return address, RSP past it, the callee-saved registers the caller's, the writes in `lim`. -/
def exitOk (fsz : Nat) (A : Cut) (S : SState) (a : Sym) (lim : List (Nat × Nat × Nat)) : Bool :=
  a == .var 16 && (match S.reg .rsp with
    | some (.ptr r o) => (A.rs[r]?.map (·.1)) == some 17 && o == ((fsz + 8 : Nat) : Int)
    | _ => false) &&
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)) && writesWithin S lim

/-- The ghosts after a call: a register of `res` gives its ghost, `σ` the others. -/
def gCall [Kraken.Labels] (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (env : Env) (d2 : MachineData) (j : Nat) :
    BitVec 64 :=
  match res.find? (fun q => q.2 == j) with
  | some q => d2.regs.get64 q.1
  | none => (sv σ j).eval env

/-- A register after a call: a result's ghost, a callee-saved register as the leaf has it, or RSP 8 above. -/
def cregOk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut) (S : SState) (p : Reg64 × Sym) : Bool :=
  (match p.2 with
    | .var j => decide (res.find? (fun q => q.2 == j) = some (p.1, j))
    | _ => false) ||
  (calleeSaved p.1 && regOk σ (res.map (·.2)) A B S p) ||
  (p.1 == .rsp && match S.reg .rsp, tsub σ (res.map (·.2)) A B p.2 with
    | some (.ptr r o), some (.ptr r' o') => r == r' && o' == o + 8
    | _, _ => false)

/-- A word after a call: as the leaf has it, outside the callee's ranges `clim`. -/
def cwordOk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut) (S : SState)
    (clim : List (Nat × Nat × Nat)) (w : Write) : Bool :=
  wordOk σ (res.map (·.2)) A B S w && match rmap σ (res.map (·.2)) A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false

/-- A call leaf's edge to `B` through a callee writing the ranges `clim`. -/
def callOk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut) (p : Nat) (S : SState)
    (lim clim : List (Nat × Nat × Nat)) : Bool :=
  σ.all (fun q => decide (18 ≤ q.1)) && res.all (fun q => decide (18 ≤ q.2)) && B.regs.all (cregOk σ res A B S) && B.vregs.isEmpty &&
    B.words.all (cwordOk σ res A B S clim) && inherits σ (res.map (·.2)) A B p &&
    roOk σ (res.map (·.2)) A B p && writesWithin S lim

/-- A call leaf's edge to `B` after a callee's return (`callOk` for `At.ret`): `σ` gives `B`'s
ghosts but those of `ex`, which the return gives; `B`'s registers are the callee-saved ones as the
leaf has them and RSP 8 above, its words the leaf's, its first `p` regions `A`'s, the leaf's writes
in `lim`. -/
def retOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (fun q => (calleeSaved q.1 && regOk σ ex A B S q) ||
      (q.1 == .rsp && match S.reg .rsp, tsub σ ex A B q.2 with
        | some (.ptr r o), some (.ptr r' o') => r == r' && o' == o + 8
        | _, _ => false)) &&
    B.vregs.isEmpty && B.words.all (wordOk σ ex A B S) && inherits σ ex A B p && roOk σ ex A B p &&
    writesWithin S lim

section
variable [Host]

/-- The fixed ghosts. -/
structure Fixed (m0 : MachineData) (fsz : Nat) (g : Nat → BitVec 64) : Prop where
  regs : ∀ r : Reg64, g r.idx = m0.regs.get64 r
  ret : g 16 = word m0.dmem (rspOf m0)
  base : g 17 + BitVec.ofNat 64 fsz = rspOf m0

/-- The cut's environment, its walks' calls returning to `c.ret`. -/
def Cut.envAt (c : Cut) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Env :=
  c.env g d (Host.addrOf (k + c.ret)).toBitVec

/-- **At cut `c`** of a function entered from `m0`, with ghosts `g`. -/
structure At (k : Nat) (m0 : MachineData) (fsz : Nat) (c : Cut) (X : (Nat → BitVec 64) → BitVec 64 → Prop)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState)
    (rel : Option (BitVec 64 → Prop) := none) : Prop where
  pc : st.pc = Host.addrOf (k + c.i)
  fixed : Fixed m0 fsz g
  wf : (c.envAt k g st.data).WFRo
  m : Match (c.envAt k g st.data) c.S st.data
  kept : KeptRel rel m0.dmem st.data.dmem
  frame : SameOutside m0.dmem st.data.dmem (X g)
  p : P g st.data

omit [Host] in
theorem fixedG_reg (m0 : MachineData) (fsz : Nat) (r : Reg64) : fixedG m0 fsz r.idx = m0.regs.get64 r := by
  cases r <;> rfl

/-- **The entry**: the caller's state at the function's address is at its entry cut. -/
theorem At.entry {k : Nat} {m0 : MachineData} {fsz : Nat} {rest : List (Nat × Nat)} {ret : Nat}
    {X : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hwf : ((Cut.entry fsz rest ret).envAt k (fixedG m0 fsz) m0).WFRo) (hP : P (fixedG m0 fsz) m0) :
    At k m0 fsz (Cut.entry fsz rest ret) X P (fixedG m0 fsz) ⟨m0, Host.addrOf k⟩ := by
  have hb : fixedG m0 fsz 17 + BitVec.ofNat 64 fsz = rspOf m0 := BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hwf.mapped 0 _ _ rfl (fsz + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hb] at this
  refine ⟨rfl, ⟨fixedG_reg m0 fsz, rfl, hb⟩, hwf, Cut.match_of (fun p hp => ?_) (fun w hw i hi => ?_)
    (fun p hp => by cases hp) (fun p hp => by cases hp)
    (fun p hp => by cases hp), Kept.refl _, SameOutside.refl _ _, hP⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 8) rfl fsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true,
        ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = (((Cut.entry fsz rest ret).regions (fixedG m0 fsz))[j + 1]?.map (·.1)).getD 0 +
          BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact (fixedG_reg m0 fsz r).symm
      · exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut.entry, List.mem_singleton] at hw
    subst hw
    simp only at hi ⊢
    show m0.dmem.get? (fixedG m0 fsz 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (word m0.dmem (rspOf m0)) i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb]
    exact get?_of_word hmap hi

/-- **A walk from a cut**: its leaves from the template. -/
theorem At.walk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {m0 : MachineData}
    {fsz : Nat} {A : Cut} {X : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hp : Placed code k)
    (hA : At k m0 fsz A X P g st rel) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then hp hw hA.wf hret hA.pc hA.m cont

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {A B : Cut} {X X' : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A cut of a function that may release memory**, from one that has kept it all. -/
theorem At.toRel {rel : Option (BitVec 64 → Prop)} (hA : At k m0 fsz A X P g st) : At k m0 fsz A X P g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, Kept.toRel hA.kept, hA.frame, hA.p⟩

omit [Host] in
/-- What a function that may release memory keeps, after the bytes it keeps. -/
theorem Kept.trans_rel {rel : Option (BitVec 64 → Prop)} {d₁ d₂ d₃ : DataMem} (h₁ : Kept d₁ d₂)
    (h₂ : KeptRel rel d₂ d₃) : KeptRel rel d₁ d₃ := by
  cases rel with
  | none => exact Kept.trans h₁ h₂
  | some R => exact fun p hR hp => h₂ p hR (h₁ p hp)

omit [Host] in
theorem fixed_sv {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (18 ≤ q.1)) = true) {j : Nat} (hj : j < 18) :
    sv σ j = .var j := by
  unfold sv
  cases hl : σ.lookup j with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp h _ (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega

omit [Host] in
theorem Fixed.of_low {g g' : Nat → BitVec 64} (hf : Fixed m0 fsz g) (h : ∀ j < 18, g' j = g j) : Fixed m0 fsz g' :=
  ⟨fun r => (h r.idx (by cases r <;> decide)).trans (hf.regs r), (h 16 (by decide)).trans hf.ret,
    by rw [h 17 (by decide)]; exact hf.base⟩

/-- **A leaf at a cut**: at `B` under `σ`, given the frame's growth and `B`'s facts. -/
theorem At.next (hA : At k m0 fsz A X P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk σ A B p S lim = true) (hfr : Fresh m0 B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hX : ∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a → X' (gOf σ (A.envAt k g st.data)) a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : At k m0 fsz B X' P' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfx, hr⟩, hvr⟩, hw⟩, hinh⟩, hro⟩, hlim⟩ := hok
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have hk := hm.kept_ro hA.wf
  exact ⟨hpc, hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv hfx hj]; rfl,
    wf_inherit hv hA.wf hk (hA.kept.trans hk) hinh hro hfr, match_edge hv hm hr hvr hw hal hbd, hA.kept.trans hk,
    (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono hX, hP⟩

/-- **The regions of `B` are well formed** after a run that may have released memory: `A`'s regions are
still mapped (`hmap`), the fresh ones are mapped at `d'` (`Fresh d'`). `wf_inherit` for `Kept`. -/
theorem wf_inherit_rel {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {ret ret' : BitVec 64}
    (hv : GOk σ ex (A.env g d ret) g') (hwf : (A.env g d ret).WFRo)
    (hmap : ∀ (r' : Nat) (b : BitVec 64) (nA : Nat), (A.regions g)[r']? = some (b, nA) → Mapped d'.dmem b nA) {p : Nat}
    (hinh : inherits σ ex A B p = true) (hro : roOk σ ex A B p = true) (hf : Fresh d' B g' p) :
    (B.env g' d' ret').WFRo := by
  obtain ⟨h1, h2⟩ := inherits_spec hinh
  have inh : ∀ r b n, r < p → (B.regions g')[r]? = some (b, n) →
      ∃ r' nA, rmap σ ex A B r = some r' ∧ (A.regions g)[r']? = some (b, nA) ∧ n ≤ nA := by
    intro r b n hr hb
    obtain ⟨r', hr', hs⟩ := h1 r hr
    obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr'
    rw [hB, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [sizeAt_of hB, sizeAt_of hA] at hs
    exact ⟨r', nA, hr', hA, hs⟩
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_,
    fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inh r b n hr hb
      have := hwf.noWrap r' b nA hA
      omega
    · exact (hf r (by omega) b n hb).2.1
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inh r b n hr hb
      exact hmap r' b nA hA i (by omega)
    · exact (hf r (by omega) b n hb).1 i hi
  · have hr : r ∉ B.ro := hr
    by_cases hr1 : r < p
    · by_cases hr2 : r' < p
      · obtain ⟨r1', nA1, hm1, hA1, hs1⟩ := inh r b n hr1 hb
        obtain ⟨r2', nA2, hm2, hA2, hs2⟩ := inh r' b' n' hr2 hb'
        have hne' : r1' ≠ r2' := fun he => h2 r hr1 r' hr2 hne (by rw [hm1, hm2, he])
        have := hwf.disjointOf r1' r2' b b' nA1 nA2 (roOk_spec hro hr1 hm1 hr) hne' hA1 hA2
        omega
      · have := (hf r' (by omega) b' n' hb').2.2 r b n hne hb (.inr hr)
        unfold Apart at this
        omega
    · have := (hf r (by omega) b n hb).2.2 r' b' n' (Ne.symm hne) hb' (.inl hr)
      exact this

/-- **A `ret` leaf's registers**: the contract's return, RSP and the callee-saved registers, from the
fixed ghosts. -/
theorem Fixed.exit (hf : Fixed m0 fsz g) (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ∀ q, calleeSaved q = true → st'.data.regs.get64 q = m0.regs.get64 q := by
  simp only [exitOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨rfl, hsp⟩, hcs⟩, -⟩ := hok
  refine ⟨hpc.trans (by rw [show (Sym.var 16).eval _ = g 16 from rfl, hf.ret]; rfl), ?_,
    fun q hq => ?_⟩
  · split at hsp
    · rename_i r o h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      obtain ⟨hr, rfl⟩ := hsp
      cases hq : A.rs[r]? with
      | none => rw [hq] at hr; cases hr
      | some q =>
        rw [hq] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        have hb : (A.envAt k g st.data).base r = g 17 := by
          show ((A.regions g)[r]?.map (·.1)).getD 0 = _
          rw [Cut.regions_get, hq, ← hr]
          rfl
        rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
        show (A.envAt k g st.data).base r + BitVec.ofInt 64 ((fsz + 8 : Nat) : Int) = _
        rw [hb, BitVec.ofInt_natCast, BitVec.ofNat_add, ← BitVec.add_assoc, hf.base]
    · cases hsp
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hf.regs q

/-- **A `ret` leaf of a cut that may have released memory**: the contract's return, RSP and `SavedRel`,
and the frame. -/
theorem At.exit_rel {rel : Option (BitVec 64 → Prop)} (hA : At k m0 fsz A X P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ SavedRel rel m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun q => X g q ∨ InLim (A.envAt k g st.data) lim q) := by
  obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc hok
  simp only [exitOk, Bool.and_eq_true] at hok
  exact ⟨h1, h2, .of h3 (hA.kept.trans (hm.kept_ro hA.wf)),
    hA.frame.trans (hm.sameOutside_within hA.wf hok.2)⟩

/-- **A leaf at a cut of a function that may have released memory**: `At.next`, with `B`'s fresh
regions mapped at the leaf's state. -/
theorem At.next_rel {rel : Option (BitVec 64 → Prop)} (hA : At k m0 fsz A X P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk σ A B p S lim = true) (hfr : Fresh st'.data B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hX : ∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a → X' (gOf σ (A.envAt k g st.data)) a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At k m0 fsz B X' P' (gOf σ (A.envAt k g st.data)) st' rel := by
  simp only [edgeOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfx, hr⟩, hvr⟩, hw⟩, hinh⟩, hro⟩, hlim⟩ := hok
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have hk := hm.kept_ro hA.wf
  exact ⟨hpc, hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv hfx hj]; rfl,
    wf_inherit_rel hv hA.wf (fun r' b nA hA' i hi => hk _ (hA.wf.mapped r' b nA hA' i hi)) hinh hro hfr,
    match_edge hv hm hr hvr hw hal hbd, hA.kept.trans hk,
    (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono hX, hP⟩

/-- **A `ret` leaf**: the contract's return, RSP and `Saved`, and the frame. -/
theorem At.exit (hA : At k m0 fsz A X P g st) (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun q => X g q ∨ InLim (A.envAt k g st.data) lim q) := by
  obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc hok
  simp only [exitOk, Bool.and_eq_true] at hok
  exact ⟨h1, h2, ⟨h3, hA.kept.trans (hm.kept_ro hA.wf)⟩,
    hA.frame.trans (hm.sameOutside_within hA.wf hok.2)⟩

omit [Host] in
/-- The frame's base, from the fixed ghosts. -/
theorem Fixed.base_eq {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hf.base, BitVec.add_sub_cancel]

/-- What a leaf keeps: the caller's bytes mapped, memory outside its writes. -/
theorem At.leaf (hA : At k m0 fsz A X P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) :
    Kept m0.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) :=
  ⟨hA.kept.trans (hm.kept_ro hA.wf), hm.sameOutside_within hA.wf hlim⟩

omit [Host] in
theorem not_inLim_nil {env : Env} {a : BitVec 64} : ¬InLim env [] a := by
  unfold InLim
  simp

omit [Host] in
/-- A byte of one range of a region lies in the region's first `hi` bytes. -/
theorem inLim_single {env : Env} {r lo hi : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hnw : NoWrap b hi) {a : BitVec 64} (h : InLim env [(r, lo, hi)] a) : InRange b hi a := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  simp only at h1 h2
  omega

omit [Host] in
/-- A byte of a region's first `hi` bytes, as a range. -/
theorem inLim_of_inRange {env : Env} {r hi : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hnw : NoWrap b hi) {a : BitVec 64} (h : InRange b hi a) : InLim env [(r, 0, hi)] a := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, List.mem_singleton_self _, b, sz, hb, show b.toNat + 0 ≤ a.toNat by omega, h.2⟩

omit [Host] in
/-- An address in `A`'s region `r'` at `[lo, hi)` is outside the ranges `avoid` checks. -/
theorem not_inLim {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (hwf : (A.env g d ret).WFRo) {r' : Nat}
    {b : BitVec 64} {nA lo hi : Nat} (hA : (A.regions g)[r']? = some (b, nA)) (hhi : hi ≤ nA)
    {lim : List (Nat × Nat × Nat)} (hav : avoid A r' lo hi lim = true) {j : Nat} (hj1 : lo ≤ j) (hj2 : j < hi) :
    ¬InLim (A.env g d ret) lim (b + BitVec.ofNat 64 j) := by
  rintro ⟨q, hq, bq, sq, hbq, h1, h2⟩
  have hnw := hwf.noWrap r' b nA hA
  have hq' := List.all_eq_true.mp hav q hq
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨hro, hq'⟩ := hq'
  have hro' : q.1 ∉ A.ro := by simpa using hro
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq'
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  have hsq := sizeAt_of (c := A) hbq
  by_cases hqr : q.1 = r'
  · rw [hqr, show (A.env g d ret).regions = A.regions g from rfl, hA, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, -⟩ := hbq
    have := hq'.1
    simp only [hqr, not_true_eq_false, false_or] at this
    omega
  · have := hwf.disjointOf q.1 r' bq b sq nA hro' hqr hbq hA
    omega

/-- **A call leaf**: the callee's contract, then `B` under `σ`, the results `res` as ghosts. -/
theorem At.call (hA : At k m0 fsz A X P g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    {clim : List (Nat × Nat × Nat)}
    (hQ : ∀ d2, Qc st1.data d2 → SameOutside st1.data.dmem d2.dmem (InLim (A.envAt k g st.data) clim) ∧
      Saved st1.data d2)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk σ res A B p S lim clim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      Fresh m0 B (gCall σ res (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCall σ res (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCall σ res (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gCall σ res (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      (∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a ∨ InLim (A.envAt k g st.data) clim a →
        X' (gCall σ res (A.envAt k g st.data) st2.data) a) ∧
      P' (gCall σ res (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At k m0 fsz B X' P' (gCall σ res (A.envAt k g st.data) st2.data) st2)
      st1 := by
  simp only [callOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hve⟩, hw⟩, hinh⟩, hro⟩, hlim⟩ := hok
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hfr, hal, hbd, hX, hP⟩ := hB st2 hq
  obtain ⟨hso, hsv⟩ := hQ _ hq
  let E := A.envAt k g st.data
  let g' := gCall σ res E st2.data
  have hnone : ∀ j, (res.map (·.2)).contains j = false → res.find? (fun q => q.2 == j) = none := by
    intro j hj
    apply List.find?_eq_none.mpr
    intro q hq he
    simp only [beq_iff_eq] at he
    simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at hj
    exact hj q hq he
  have hv : GOk σ (res.map (·.2)) E g' := fun j hj => by
    show gCall σ res E st2.data j = _
    unfold gCall
    rw [hnone j hj]
  have hk1 := hm.kept_ro hA.wf
  have hk := hk1.trans hsv.2
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, wf_inherit hv hA.wf hk (hA.kept.trans hk) hinh hro hfr,
    Cut.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) hal
      (fun p hp => by simp [List.isEmpty_iff.mp hve] at hp) hbd, hA.kept.trans hk,
    ((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans hso).mono fun a h =>
      hX a (h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)), hP⟩
  · have h1 : (res.map (·.2)).contains j = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
      intro q hq he
      have := List.all_eq_true.mp hrx q hq
      simp only [decide_eq_true_eq] at this
      omega
    exact (hv j h1).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [cregOk, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | ⟨hcs, hc⟩) | ⟨hrsp, hc⟩
    · split at hc
      · rename_i j hj
        rw [hj]
        show st2.data.regs.get64 q.1 = gCall σ res E st2.data j
        unfold gCall
        rw [of_decide_eq_true hc]
      · cases hc
    · rw [hsv.1 q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = E.base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · have hc := List.all_eq_true.mp hw w hw'
    simp only [cwordOk, Bool.and_eq_true] at hc
    obtain ⟨hc, hav⟩ := hc
    obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
      (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm hc
    rw [hr'] at hav
    rw [hb, ← hby j hj]
    exact hso _ (not_inLim hA.wf hA' hsz hav (by omega) (by omega))

/-- **A callee's return at a cut** (`At.call` for a callee whose contract is not a `Spec`, as a
`SpecOrStop` is not): from a call leaf of the walk from `A` and the callee's return to the directive
after the call, with RSP 8 above, the callee-saved registers kept, and memory changed only in `R`,
which `B`'s words avoid, the machine is at `B`, its ghosts `g'` those `σ` gives but those of `ex`.
`B`'s fresh regions need only be mapped after the return. -/
theorem At.ret {g' : Nat → BitVec 64} {st1 st2 : MachineState} (hA : At k m0 fsz A X P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc2 : st2.pc = Host.addrOf (k + i)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hsv : Saved st1.data st2.data) {R : BitVec 64 → Prop}
    (hso : SameOutside st1.data.dmem st2.data.dmem R) (hi : B.i = i) {σ : List (Nat × Sym)}
    {ex : List Nat} {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : retOk σ ex A B p S lim = true)
    (hv : GOk σ ex (A.envAt k g st.data) g')
    (hR : ∀ w ∈ B.words, ∀ r' b nA, (A.regions g)[r']? = some (b, nA) →
      rmap σ ex A B w.r = some r' → ∀ j < w.n, ¬R (b + BitVec.ofNat 64 (w.off + j)))
    (hfr : Fresh st2.data B g' p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' st2.data) =
      (B.envAt k g' st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' st2.data)).toNat < q.2)
    (hX : ∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a ∨ R a → X' g' a)
    (hP : P' g' st2.data) : At k m0 fsz B X' P' g' st2 := by
  simp only [retOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hfx, hex⟩, hr⟩, hve⟩, hw⟩, hinh⟩, hro⟩, hlim⟩ := hok
  have hk := (hm.kept_ro hA.wf).trans hsv.2
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_,
    wf_inherit hv hA.wf hk (Kept.refl _) hinh hro hfr,
    Cut.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) hal
      (fun p hp => by simp [List.isEmpty_iff.mp hve] at hp) hbd, hA.kept.trans hk,
    ((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans hso).mono fun a h =>
      hX a (h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)), hP⟩
  · have hnot : ex.contains j = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hj'
      have := List.all_eq_true.mp hex j hj'
      simp only [decide_eq_true_eq] at this
      omega
    exact (hv j hnot).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨hcs, hc⟩ | ⟨hrsp, hc⟩
    · rw [hsv.1 q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = (A.envAt k g st.data).base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
      (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm (List.all_eq_true.mp hw w hw')
    rw [hb, ← hby j hj]
    exact hso _ (hR w hw' r' b nA hA' hr' j hj)

/-- **A callee's return at a cut, for a callee that may release memory** (`At.ret` with `SavedRel`): the
machine is at `B` of a function that has kept its entry's data memory but for `rel`. The bytes of `A`'s
regions are still mapped (`hmap`). -/
theorem At.ret_rel {rel : Option (BitVec 64 → Prop)} {g' : Nat → BitVec 64} {st1 st2 : MachineState}
    (hA : At k m0 fsz A X P g st) (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc2 : st2.pc = Host.addrOf (k + i)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hsv : SavedRel rel st1.data st2.data) {R : BitVec 64 → Prop}
    (hso : SameOutside st1.data.dmem st2.data.dmem R) (hi : B.i = i) {σ : List (Nat × Sym)}
    {ex : List Nat} {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : retOk σ ex A B p S lim = true)
    (hv : GOk σ ex (A.envAt k g st.data) g')
    (hR : ∀ w ∈ B.words, ∀ r' b nA, (A.regions g)[r']? = some (b, nA) →
      rmap σ ex A B w.r = some r' → ∀ j < w.n, ¬R (b + BitVec.ofNat 64 (w.off + j)))
    (hmap : ∀ (r' : Nat) (b : BitVec 64) (nA : Nat), (A.regions g)[r']? = some (b, nA) →
      Mapped st2.data.dmem b nA)
    (hfr : Fresh st2.data B g' p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' st2.data) =
      (B.envAt k g' st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' st2.data)).toNat < q.2)
    (hX : ∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a ∨ R a → X' g' a)
    (hP : P' g' st2.data) : At k m0 fsz B X' P' g' st2 rel := by
  simp only [retOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hfx, hex⟩, hr⟩, hve⟩, hw⟩, hinh⟩, hro⟩, hlim⟩ := hok
  have hk := hm.kept_ro hA.wf
  have hsvr : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := by
    cases rel <;> exact hsv.1
  have hsvk : KeptRel rel st1.data.dmem st2.data.dmem := by
    cases rel <;> exact hsv.2
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_,
    wf_inherit_rel hv hA.wf hmap hinh hro hfr,
    Cut.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) hal
      (fun p hp => by simp [List.isEmpty_iff.mp hve] at hp) hbd,
    Kept.trans_rel (hA.kept.trans hk) hsvk,
    ((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans hso).mono fun a h =>
      hX a (h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)), hP⟩
  · have hnot : ex.contains j = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hj'
      have := List.all_eq_true.mp hex j hj'
      simp only [decide_eq_true_eq] at this
      omega
    exact (hv j hnot).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨hcs, hc⟩ | ⟨hrsp, hc⟩
    · rw [hsvr q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = (A.envAt k g st.data).base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
      (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm (List.all_eq_true.mp hw w hw')
    rw [hb, ← hby j hj]
    exact hso _ (hR w hw' r' b nA hA' hr' j hj)

/-! ## A function as a table of cuts -/

/-- **A function by its cuts**: from each cut `node j`, with its frame `X j` and facts `fact j`, the
machine reaches `Q` or another cut of smaller measure `μ`. -/
theorem Cfg.spec (node : Nat → Cut) (X : Nat → (Nat → BitVec 64) → BitVec 64 → Prop)
    (fact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (μ : Nat → (Nat → BitVec 64) → MachineData → Nat) {Q : MachineState → Prop}
    (step : ∀ j g st, At k m0 fsz (node j) (X j) (fact j) g st →
      Eventually (step1 Host.exe) (fun st' => Q st' ∨ ∃ j' g',
        At k m0 fsz (node j') (X j') (fact j') g' st' ∧ μ j' g' st'.data < μ j g st.data) st)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (h : At k m0 fsz (node j) (X j) (fact j) g st) : Eventually (step1 Host.exe) Q st :=
  loop (fun n st => ∃ j g, n = μ j g st.data ∧ At k m0 fsz (node j) (X j) (fact j) g st)
    (fun _ st ⟨j, g, hn, h⟩ => Eventually.mono (step j g st h) fun _ h' =>
      h'.imp id fun ⟨j', g', h2, hlt⟩ => ⟨_, hn ▸ hlt, j', g', rfl, h2⟩) ⟨j, g, rfl, h⟩

/-- An edge of the table: the target cut, of smaller measure. -/
theorem Cfg.to {node : Nat → Cut} {X : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop}
    {μ : Nat → (Nat → BitVec 64) → MachineData → Nat} {Q : MachineState → Prop} {j j' : Nat}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (h : At k m0 fsz (node j') (X j') (fact j') g' st') (hlt : μ j' g' st'.data < μ j g st.data) :
    Q st' ∨ ∃ j' g', At k m0 fsz (node j') (X j') (fact j') g' st' ∧
      μ j' g' st'.data < μ j g st.data :=
  .inr ⟨j', g', h, hlt⟩

end

end

end NativeRustcX64.Sym.Cfg
