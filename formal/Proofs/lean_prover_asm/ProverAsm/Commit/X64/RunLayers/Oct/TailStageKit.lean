module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit

/-!
# The radix-8 closure: a group's last lanes, the schedule's step

The schedule's cuts `tlCut i s Y F` (`c1982`, `c2937`, `c2102` … `c2454`) hold the sixteen
half-rows' words `(m, j, h)` in YMM registers `Y` and frame slots `F` (`PT`: their lanes below `n`
the schedule's, and the twiddles `zs` the code found zero). A walk between them forks at the
twiddles' tests; a leaf's own tests say which it found zero (`zeroBy`), and its butterflies are
skipped exactly there (`fT`). `tl_step`: a walk whose every leaf reaches one of the cuts `opts`,
each checked by one Boolean (`tlLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-! ## The twiddles a leaf found zero -/

/-- Two words found equal make `T` zero: `T` is their xor, or they are `T` anded with itself and
`0`. -/
def zxy (T x y : Sym) : Bool :=
  (x == .bin .and .W64 T T && y == .lit 0) || .bin .xor .W64 x y == T || .bin .xor .W64 y x == T

/-- A test that makes `T` zero. -/
def zc (T : Sym) : SBool × Bool → Bool
  | (.cmp .eq .W64 x y, true) => zxy T x y
  | (.not (.cmp .eq .W64 x y), false) => zxy T x y
  | _ => false

/-- **A leaf's tests make `T` zero.** -/
def zeroBy (T : Sym) (cs : List (SBool × Bool)) : Bool := cs.any (zc T)

/-- **The butterflies a leaf multiplies**: all but those of the twiddles `zA` known zero or its
tests found zero. -/
def fT (zA : List Nat) (cs : List (SBool × Bool)) (k : Nat) : Bool :=
  !(zA.contains k || zeroBy (twS k) cs)

section
variable [Kraken.Labels] {E : Env}

theorem zxy_sound {T x y : Sym} (h : zxy T x y = true) (he : x.eval E = y.eval E) :
    T.eval E = 0 := by
  unfold zxy at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | rfl) | rfl
  · have : BinOp.apply .and .W64 (T.eval E) (T.eval E) = BitVec.ofNat 64 0 := he
    rwa [and64, BitVec.and_self] at this
  · show BinOp.apply .xor .W64 (x.eval E) (y.eval E) = 0
    rw [xor64, he, BitVec.xor_self]
    rfl
  · show BinOp.apply .xor .W64 (y.eval E) (x.eval E) = 0
    rw [xor64, he, BitVec.xor_self]
    rfl

theorem zc_sound {T : Sym} {p : SBool × Bool} (h : zc T p = true) (hp : p.1.eval E = p.2) :
    T.eval E = 0 := by
  unfold zc at h
  split at h
  · rename_i x y
    exact zxy_sound h (by
      have : CmpOp.apply .eq .W64 (x.eval E) (y.eval E) = true := hp
      rwa [eq64, beq_iff_eq] at this)
  · rename_i x y
    exact zxy_sound h (by
      have : (!CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = false := hp
      simpa [eq64] using this)
  · cases h

/-- **A twiddle a leaf's tests make zero** is zero. -/
theorem zeroBy_sound {T : Sym} {cs : List (SBool × Bool)} (hcs : CondsOk E cs)
    (h : zeroBy T cs = true) : T.eval E = 0 := by
  obtain ⟨p, hp, hz⟩ := List.any_eq_true.mp h
  refine zc_sound hz ?_
  clear h hz
  induction cs with
  | nil => cases hp
  | cons q l ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hcs.1
    · exact ih hcs.2 hp

end

/-! ## The schedule's cuts -/

/-- **At a schedule cut** with the registers `Y` and the frame slots `F`: their words, lanes below
`n`, and the twiddles `zs` the code found zero. -/
def PT [Host] (Y F : List (Nat × Nat × Nat × Nat)) (zs : List Nat) (S : Nat) (a : OctArgs)
    (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ k ∈ zs, a.tws.getD k 0 = 0) ∧ ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ LanesG a.shape m0.dmem i c a.n 200 g (laneL Y F)

/-- A schedule cut: its directive, registers, frame slots and the twiddles found zero. -/
abbrev TOpt := Nat × List (Nat × Nat × Nat × Nat) × List (Nat × Nat × Nat × Nat) × List Nat

/-- **A leaf of a schedule walk from `tlCut iA s YA FA`** (twiddles `zA` known zero) handled: it
reaches one of the cuts `opts`, the lanes there the butterflies' since `A`, multiplied but where
the twiddle is known or found zero, and the new cut's zero twiddles known or found. -/
def tlLive (s : Bool) (iA : Nat) (YA FA : List (Nat × Nat × Nat × Nat)) (zA : List Nat)
    (opts : List TOpt) (lf : Leaf) : Bool :=
  opts.any fun o =>
    lf.stop == .at o.1 &&
      edgeOkF 18 (laneσ o.2.1 o.2.2.1 lf.S) (tlCut iA s YA FA) (tlCut o.1 s o.2.1 o.2.2.1) 14 lf.S frL &&
      ((tlCut iA s YA FA).dirty ++ frL).all
        (covered (laneσ o.2.1 o.2.2.1 lf.S) [] (tlCut iA s YA FA) (tlCut o.1 s o.2.1 o.2.2.1)) &&
      (laneL o.2.1 o.2.2.1).all (entryOk 200 radix8Schedule 8 (laneL YA FA) (ghS 200)
        (laneσ o.2.1 o.2.2.1 lf.S) twS (fT zA lf.conds)) &&
      o.2.2.2.all fun k => zA.contains k || zeroBy (twS k) lf.conds

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

omit [Host] in
/-- **Fewer entries.** -/
theorem LanesG.sub {sh : Shape} {d0 : DataMem} {i c lim b : Nat} {g : Nat → BitVec 64}
    {L L' : List (Nat × Nat × Nat)} (hL : LanesG sh d0 i c lim b g L) (h : ∀ e ∈ L', e ∈ L) :
    LanesG sh d0 i c lim b g L' := fun e he => hL e (h e he)

/-- **The schedule's inputs as a schedule cut.** -/
theorem PIn.toPT {s : Bool} {g : Nat → BitVec 64} {d : MachineData} (h : PIn S a m0 s g d) :
    PT yIn (halfF 15) [] S a m0 s g d := by
  obtain ⟨i, c, ht, hcn, hrows, hl⟩ := h
  refine ⟨fun _ h => (nomatch h), i, c, ht, hcn, hrows, LanesG.sub hl fun e he => ?_⟩
  have : (laneL yIn (halfF 15)).all (fun e => (halfL 16).contains e) = true := by decide
  simpa using List.all_eq_true.mp this e he

/-- What a schedule walk reaches. -/
def AfterT (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (opts : List TOpt)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ o ∈ opts, ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (tlCut o.1 s o.2.1 o.2.2.1)
    (PT o.2.1 o.2.2.1 o.2.2.2 S a m0 s) g' st ∧ g' 57 = g 57

set_option maxHeartbeats 1000000 in
/-- **A schedule walk**: every leaf into one of the cuts `opts`. -/
theorem tl_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {iA : Nat}
    {YA FA : List (Nat × Nat × Nat × Nat)} {zA : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut iA s YA FA) (PT YA FA zA S a m0 s) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs (tlCut iA s YA FA).i (tlCut iA s YA FA).S = some lv)
    {opts : List TOpt}
    (hchk : lv.all (fun lf => retB (tlCut iA s YA FA) lf.stop && tlLive s iA YA FA zA opts lf) = true) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s opts g) st := by
  obtain ⟨hzA, i, c, ht, hcn, hrows, hln⟩ := hA.p
  have hP := ht.1
  have hb0 : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have hR := su_R h (B := (tlCut iA s YA FA).toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := (tlCut iA s YA FA).envAt k g st.data
  refine At2.walkT hp hA hw (dead := fun _ => false) hchk (fun _ _ h => nomatch h)
    fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  obtain ⟨o, ho, hl⟩ := List.any_eq_true.mp hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨hst, hok⟩, hcov⟩, hlanes⟩, hzB⟩ := hl
  rw [beq_iff_eq.mp hst] at hpc
  have hlo : ∀ j < 200, gOf (laneσ o.2.1 o.2.2.1 lf.S) E j = g j := fun j hj => gOf_below hj laneσ_keys
  have hz : ∀ k, fT zA lf.conds k = false → a.tws.getD k 0 = 0 := fun k hk => by
    simp only [fT, Bool.not_eq_false', Bool.or_eq_true, List.contains_iff_mem] at hk
    rcases hk with hk | hk
    · exact hzA k hk
    · exact tw_zero (twS_all h hP rfl k) (zeroBy_sound hcs hk)
  obtain ⟨g', hA', e57⟩ := Lone.At2.split (to_lp0 h hS hA hR hb0 hG hm
    (B := tlCut o.1 s o.2.1 o.2.2.1) hpc hok (by decide) hcov rfl
    rfl rfl (fun j hj => hlo j (by omega))
    (Q := fun g' d => PT o.2.1 o.2.2.1 o.2.2.2 S a m0 s g' d ∧ g' 57 = g 57) fun hb' hscr =>
      ⟨⟨fun k hk => by
          have := List.all_eq_true.mp hzB k hk
          simp only [Bool.or_eq_true, List.contains_iff_mem] at this
          rcases this with h1 | h1
          · exact hzA k h1
          · exact tw_zero (twS_all h hP rfl k) (zeroBy_sound hcs h1),
        i, c, ht.keep rfl (keys200 laneσ_keys) hb', hcn, rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows,
        lanes_step (E := E) hln.at (fun k _ => twS_all h hP rfl k) hz rfl rfl hlanes⟩,
        hlo 57 (by omega)⟩)
  exact .done _ ⟨o, ho, g', hA', e57⟩


/-! ## Into the outputs -/

omit [Host] in
/-- A word of an edge `l1 ++ l2` that `l1` does not set: `l2`'s. -/
theorem sv_append_of {l1 l2 : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ l1, q.1 ≠ j) :
    sv (l1 ++ l2) j = sv l2 j := by
  induction l1 with
  | nil => rfl
  | cons q l ih =>
    have h1 := h q List.mem_cons_self
    have := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    unfold sv at this ⊢
    simp only [List.cons_append, List.lookup, show (j == q.1) = false from beq_false_of_ne (Ne.symm h1)]
    exact this

omit [Host] in
theorem sv_chσ : ∀ j < 8, sv chσ (94 + j) = a8 (60 + j) := by decide

omit [Host] in
theorem chσ_keys : ∀ q ∈ chσ, 94 ≤ q.1 ∧ q.1 < 102 := by decide

/-- **At the outputs** (`c2454`, or `c2454B` with `r ≥ 4`): every row's after its last butterfly,
lanes below `n`; with `big` the rows' first halves at lane `c`. -/
def POut (big : Bool) (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 200 g (laneL y2454 f2454) ∧
    (big = true → c + 4 ≤ a.n ∧ ChunkG a g i c) ∧ (big = false → a.n < c + 4)

/-- **A leaf into the outputs** handled: its edges into both `c2454` and `c2454B` (which one the
lane count decides), the lanes the butterflies' since `c2411`. -/
def outLive (s : Bool) (zA : List Nat) (lf : Leaf) : Bool :=
  let A := tlCut 2411 s y2411 f2411
  let σ := laneσ y2454 f2454 lf.S
  lf.stop == .at 2454 &&
    edgeOkF 18 σ A (c2454 s) 14 lf.S frL && (A.dirty ++ frL).all (covered σ [] A (c2454 s)) &&
    (laneL y2454 f2454).all (entryOk 200 radix8Schedule 8 (laneL y2411 f2411) (ghS 200) σ twS
      (fT zA lf.conds)) &&
    edgeOkF 18 (σ ++ chσ) A (c2454B s) 14 lf.S frL &&
    (A.dirty ++ frL).all (covered (σ ++ chσ) [] A (c2454B s)) &&
    (laneL y2454 f2454).all (entryOk 200 radix8Schedule 8 (laneL y2411 f2411) (ghS 200) (σ ++ chσ)
      twS (fT zA lf.conds))

/-- What the last schedule walk reaches. -/
def AfterO (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  (∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c2454 s) (POut false S a m0 s) g' st ∧ g' 57 = g 57) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c2454B s) (POut true S a m0 s) g' st ∧ g' 57 = g 57)

set_option maxHeartbeats 1000000 in
/-- **The last schedule walk** (`c2411`): into the outputs, `c2454B` with `r ≥ 4`. -/
theorem out_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {zA : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2411 s y2411 f2411) (PT y2411 f2411 zA S a m0 s) g st)
    {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs (tlCut 2411 s y2411 f2411).i (tlCut 2411 s y2411 f2411).S =
      some lv)
    (hchk : lv.all (fun lf => retB (tlCut 2411 s y2411 f2411) lf.stop && outLive s zA lf) = true) :
    Eventually (step1 Host.exe) (AfterO k S a m0 s g) st := by
  obtain ⟨hzA, i, c, ht, hcn, hrows, hln⟩ := hA.p
  have hP := ht.1
  have hb0 : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have hL := ht.2.2.2.2.1
  have h76 := hL.2.2.1
  have hR := su_R h (B := (tlCut 2411 s y2411 f2411).toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := (tlCut 2411 s y2411 f2411).envAt k g st.data
  have hRE : E.regions = R14 a m0 ++ [] := hR.trans (List.append_nil _).symm
  have hscr := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  refine At2.walkT hp hA hw (dead := fun _ => false) hchk (fun _ _ h => nomatch h)
    fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨hst, hok⟩, hcov⟩, hlanes⟩, hokB⟩, hcovB⟩, hlanesB⟩ := hl
  rw [beq_iff_eq.mp hst] at hpc
  have hz : ∀ k, fT zA lf.conds k = false → a.tws.getD k 0 = 0 := fun k hk => by
    simp only [fT, Bool.not_eq_false', Bool.or_eq_true, List.contains_iff_mem] at hk
    rcases hk with hk | hk
    · exact hzA k hk
    · exact tw_zero (twS_all h hP rfl k) (zeroBy_sound hcs hk)
  rcases Nat.lt_or_ge a.n (c + 4) with hsm | hbig
  · -- `r < 4`: no region
    have hlo : ∀ j < 200, gOf (laneσ y2454 f2454 lf.S) E j = g j := fun j hj =>
      gOf_below hj laneσ_keys
    obtain ⟨g', hA', e57⟩ := Lone.At2.split (to_lp0 h hS hA hR hb0 hG hm (B := c2454 s) hpc hok
      (by decide) hcov rfl rfl rfl (fun j hj => hlo j (by omega))
      (Q := fun g' d => POut false S a m0 s g' d ∧ g' 57 = g 57) fun hb' hscr' =>
        ⟨⟨i, c, ht.keep rfl (keys200 laneσ_keys) hb', hcn,
          rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr' hrows,
          lanes_step (E := E) hln.at (fun k _ => twS_all h hP rfl k) hz rfl rfl hlanes,
          fun h => absurd h (by decide), fun _ => hsm⟩, hlo 57 (by omega)⟩)
    exact .done _ (.inl ⟨g', hA', e57⟩)
  · -- `r ≥ 4`: the rows' first halves at lane `c` as regions
    have hk : ∀ q ∈ laneσ y2454 f2454 lf.S ++ chσ, 94 ≤ q.1 ∧ (q.1 < 110 ∨ 200 ≤ q.1) :=
      fun q hq => (List.mem_append.mp hq).elim (fun hq => keys200 laneσ_keys q hq)
        fun hq => by have := chσ_keys q hq; omega
    have hlo : ∀ j < 94, gOf (laneσ y2454 f2454 lf.S ++ chσ) E j = g j := fun j hj =>
      gOf_not_mem fun q hq he => by have := (hk q hq).1; omega
    have hch : ChunkG a (gOf (laneσ y2454 f2454 lf.S ++ chσ) E) i c := fun j hj => by
      show (sv (laneσ y2454 f2454 lf.S ++ chσ) (94 + j)).eval E = _
      rw [sv_append_of fun q hq he => by have := laneσ_keys q hq; omega, sv_chσ j hj]
      exact a8_eval (hL.2.1 j hj) h76
    obtain ⟨g', hA', e57⟩ := Lone.At2.split (to_half h hS hA hb0 hG hm (B := c2454B s) hpc hokB
      (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcovB hx)) (s := false) rfl rfl rfl
      rfl rfl (fun j hj => hlo j (by omega)) ht.2.1 hbig (hL.of_low hlo) hch (fun h => nomatch h)
      (Q := fun g' d => POut true S a m0 s g' d ∧ g' 57 = g 57) fun hb' =>
        ⟨⟨i, c, ht.keep rfl hk hb', hcn, rows_of_scr h hA.wf hm (writes_of_edgeOkF hokB) hscr hrows,
          lanes_step (E := E) hln.at (fun k _ => twS_all h hP rfl k) hz rfl rfl hlanesB,
          fun _ => ⟨hbig, hch⟩, fun h => absurd h (by decide)⟩, hlo 57 (by omega)⟩)
    exact .done _ (.inr ⟨g', hA', e57⟩)

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
