module

public import ProverAsm.Bus.X64.Sort.SmallP.Entry

/-!
# `small_sort_general<(usize, Placement)>`: the presort's `sort4_stable`s

What the picks evaluate to (`ev_minS` and the others): over a region at element `o` of the slice, `sort4_stable`'s
choices `s4 (ltI xs) o`. `s8_step`: from `s8` to `q1`, the first group's picks the ghosts `21` to `24`.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The picks' values -/

/-- `is_less` on indices is the keys' order. -/
theorem ltI_eq (xs : List T) (i j : Nat) : ltI xs i j = decide (kw tripleKey xs i < kw tripleKey xs j) := rfl

/-- An element `j` past `o`. -/
theorem el_add (v : BitVec 64) (o j : Nat) : el v o + BitVec.ofNat 64 (24 * j) = el v (o + j) := by
  rw [addr_add]; congr 2; ring

section
variable [Kraken.Labels] {E : Env} {xs : List T} {v : BitVec 64} {r o nr : Nat}

/-- An index `0` or `3`, times `8`. -/
theorem ev_x8t3 (c : SBool) : (x8 (t3 c)).eval E = if c.eval E then BitVec.ofNat 64 24 else 0#64 := by
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .mul .W64
    (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

/-- A comparison of two keys. -/
theorem ev_cmpk (hv : ElemsAt TripleAt 24 E.mem0 v xs) {x y : Sym} {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hx : x.eval E = kb tripleKey xs i) (hy : y.eval E = kb tripleKey xs j) :
    (SBool.cmp .ult .W64 x y).eval E = ltI xs i j := by
  rw [ev_ult, hx, hy, kb_toNat hv hi, kb_toNat hv hj, ltI_eq]

variable (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt TripleAt 24 E.mem0 v xs)
  (ho : o + 4 ≤ xs.length)
include hb hv ho

/-- The group's key `j`. -/
theorem key_at {j : Nat} (hj : j < 4) : E.load r (24 * j + 16) 8 = kb tripleKey xs (o + j) :=
  load_key hb hv (by omega) (by rw [addr_add]; congr 2; ring)

theorem ev_c1 : (c1 r).eval E = ltI xs (o + 1) o :=
  ev_cmpk hv (by omega) (by omega) (key_at hb hv ho (j := 1) (by omega)) (key_at hb hv ho (j := 0) (by omega))

theorem ev_c2 : (c2 r).eval E = ltI xs (o + 3) (o + 2) :=
  ev_cmpk hv (by omega) (by omega) (key_at hb hv ho (j := 3) (by omega)) (key_at hb hv ho (j := 2) (by omega))

/-- `a`'s index. -/
abbrev iA (xs : List T) (o : Nat) : Nat := if ltI xs (o + 1) o then o + 1 else o

abbrev iB (xs : List T) (o : Nat) : Nat := if ltI xs (o + 1) o then o else o + 1

abbrev iC (xs : List T) (o : Nat) : Nat := if ltI xs (o + 3) (o + 2) then o + 3 else o + 2

abbrev iD (xs : List T) (o : Nat) : Nat := if ltI xs (o + 3) (o + 2) then o + 2 else o + 3

theorem ev_kA : (kA r).eval E = kb tripleKey xs (iA xs o) := by
  show E.load r (16 + ((x8 (t3 (c1 r))).eval E).toNat) 8 = _
  rw [ev_x8t3, ev_c1 hb hv ho]
  unfold iA
  cases ltI xs (o + 1) o
  · simpa using key_at hb hv ho (j := 0) (by omega)
  · simpa using key_at hb hv ho (j := 1) (by omega)

theorem ev_kB : (kB r).eval E = kb tripleKey xs (iB xs o) := by
  show E.load r (16 + ((x8 (t3 (.not (c1 r)))).eval E).toNat) 8 = _
  rw [ev_x8t3, ev_not, ev_c1 hb hv ho]
  unfold iB
  cases ltI xs (o + 1) o
  · simpa using key_at hb hv ho (j := 1) (by omega)
  · simpa using key_at hb hv ho (j := 0) (by omega)

theorem ev_kC : (kC r).eval E = kb tripleKey xs (iC xs o) := by
  show (if (c2 r).eval E then E.load r 88 8 else E.load r 64 8) = _
  rw [ev_c2 hb hv ho]
  unfold iC
  cases ltI xs (o + 3) (o + 2)
  · simpa using key_at hb hv ho (j := 2) (by omega)
  · simpa using key_at hb hv ho (j := 3) (by omega)

theorem ev_kD : (kD r).eval E = kb tripleKey xs (iD xs o) := by
  show (if (c2 r).eval E then E.load r 64 8 else E.load r 88 8) = _
  rw [ev_c2 hb hv ho]
  unfold iD
  cases ltI xs (o + 3) (o + 2)
  · simpa using key_at hb hv ho (j := 3) (by omega)
  · simpa using key_at hb hv ho (j := 2) (by omega)

theorem ev_c3 : (c3 r).eval E = ltI xs (iC xs o) (iA xs o) :=
  ev_cmpk hv (by unfold iC; split <;> omega) (by unfold iA; split <;> omega) (ev_kC hb hv ho) (ev_kA hb hv ho)

theorem ev_c4 : (c4 r).eval E = ltI xs (iD xs o) (iB xs o) :=
  ev_cmpk hv (by unfold iD; split <;> omega) (by unfold iB; split <;> omega) (ev_kD hb hv ho) (ev_kB hb hv ho)

variable {b : Sym} (hbs : b.eval E = el v o)
include hbs

theorem ev_pA : (pA r b).eval E = el v (iA xs o) := by
  show b.eval E + (x8 (t3 (c1 r))).eval E = _
  rw [ev_x8t3, ev_c1 hb hv ho, hbs]
  unfold iA
  cases ltI xs (o + 1) o
  · exact BitVec.add_zero _
  · exact el_add v o 1

theorem ev_pB : (pB r b).eval E = el v (iB xs o) := by
  show b.eval E + (x8 (t3 (.not (c1 r)))).eval E = _
  rw [ev_x8t3, ev_not, ev_c1 hb hv ho, hbs]
  unfold iB
  cases ltI xs (o + 1) o
  · exact el_add v o 1
  · exact BitVec.add_zero _

theorem ev_pC : (pC r b).eval E = el v (iC xs o) := by
  show (if (c2 r).eval E then b.eval E + BitVec.ofNat 64 72 else b.eval E + BitVec.ofNat 64 48) = _
  rw [ev_c2 hb hv ho, hbs]
  unfold iC
  cases ltI xs (o + 3) (o + 2)
  · exact el_add v o 2
  · exact el_add v o 3

theorem ev_pD : (pD r b).eval E = el v (iD xs o) := by
  show (if (c2 r).eval E then b.eval E + BitVec.ofNat 64 48 else b.eval E + BitVec.ofNat 64 72) = _
  rw [ev_c2 hb hv ho, hbs]
  unfold iD
  cases ltI xs (o + 3) (o + 2)
  · exact el_add v o 3
  · exact el_add v o 2

/-- **The picks** are `s4`'s. -/
theorem ev_picks : (minS r b).eval E = el v (s4 (ltI xs) o).1 ∧ (ulS r b).eval E = el v (s4 (ltI xs) o).2.1 ∧
    (urS r b).eval E = el v (s4 (ltI xs) o).2.2.1 ∧ (maxS r b).eval E = el v (s4 (ltI xs) o).2.2.2 := by
  have e3 := ev_c3 hb hv ho
  have e4 := ev_c4 hb hv ho
  have pa := ev_pA hb hv ho hbs
  have pb := ev_pB hb hv ho hbs
  have pc := ev_pC hb hv ho hbs
  have pd := ev_pD hb hv ho hbs
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if (c3 r).eval E then (pC r b).eval E else (pA r b).eval E) = _
    rw [e3, pa, pc]; simp only [s4]; split_ifs <;> rfl
  · show (if (c3 r).eval E then (pA r b).eval E else
      if (c4 r).eval E then (pC r b).eval E else (pB r b).eval E) = _
    rw [e3, e4, pa, pb, pc]; simp only [s4]; split_ifs <;> rfl
  · show (if (c4 r).eval E then (pD r b).eval E else
      if (c3 r).eval E then (pB r b).eval E else (pC r b).eval E) = _
    rw [e3, e4, pb, pc, pd]; simp only [s4]; split_ifs <;> rfl
  · show (if (!(c4 r).eval E) = true then (pD r b).eval E else (pB r b).eval E) = _
    rw [e4, pb, pd]
    cases h : ltI xs (iD xs o) (iB xs o) <;> simp [s4, h]

end

/-- `s4`'s picks are indices of the group. -/
theorem s4_lt (lt : Nat → Nat → Bool) (o : Nat) :
    (s4 lt o).1 < o + 4 ∧ (s4 lt o).2.1 < o + 4 ∧ (s4 lt o).2.2.1 < o + 4 ∧ (s4 lt o).2.2.2 < o + 4 := by
  simp only [s4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-! ## Elements a leaf copies -/

/-- **An element by its bytes**: each byte at `a` that of the element at byte `o'` of region `r'`, word by word. -/
theorem copy_bytes [Kraken.Labels] {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat} (hmv : Moves At sz)
    (hmap : ElemMapped At sz) {E : Env} {d : DataMem} {a : BitVec 64} {r' o' : Nat}
    (hb : ∀ i < sz, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (E.load r' (o' + 8 * (i / 8)) 8) (i % 8)))
    {x : β} (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) : At d a x := by
  have hmp := hmap _ _ _ hx
  refine hmv _ _ _ _ _ hx fun i hi => ?_
  rw [hb i hi, byteOf_load (Nat.mod_lt _ (by decide)) (by decide), addr_add,
    show o' + 8 * (i / 8) + i % 8 = o' + i by omega]
  have := hmp i hi
  rw [addr_add] at this
  revert this
  cases E.mem0.get? (E.base r' + BitVec.ofNat 64 (o' + i)) <;> simp

/-- **An element copied word by word**: region `r`'s bytes `[o, o + sz)` after a leaf are the words its writes give,
each word `w` the load of word `w` of an element at byte `o'` of region `r'`. -/
theorem copy_elem [Kraken.Labels] {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat} (hmv : Moves At sz)
    (hmap : ElemMapped At sz) (h8 : sz % 8 = 0) {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    {r r' o o' n : Nat} {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) (ho : o + sz ≤ n)
    (hw : ∀ w < sz / 8, ∃ v : Sym, (∀ t < 8, findWrite r (o + 8 * w + t) Sy.mem = some (v, t)) ∧
      v.eval E = E.load r' (o' + 8 * w) 8)
    {x : β} (hx : At E.mem0 (E.base r' + BitVec.ofNat 64 o') x) :
    At d.dmem (b + BitVec.ofNat 64 o) x :=
  copy_bytes hmv hmap (fun i hi => by
    obtain ⟨v, hf, hv⟩ := hw (i / 8) (by omega)
    rw [addr_add, hm.mem _ _ _ hr (o + i) (by omega)]
    unfold memByte
    rw [show o + i = o + 8 * (i / 8) + i % 8 by omega, hf _ (Nat.mod_lt _ (by decide))]
    dsimp only
    rw [hv]) hx

/-- A word copied by `ite`: the word of `r1` or `r2` by the condition. -/
theorem ev_iteLoad [Kraken.Labels] {E : Env} (c : SBool) (r1 r2 o : Nat) :
    (Sym.ite c (.load r1 o 8) (.load r2 o 8)).eval E = E.load (if c.eval E then r1 else r2) o 8 := by
  show (if c.eval E then _ else _) = _
  split <;> rfl

/-! ## The presort's cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **A presort cut's ghosts**: `n`, `v`, the frame, `v[h]`, the scratch, its `[h]`, by the cut's aliases. -/
theorem s_ghosts (hpre : Pre rt S σ xs m0) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k S xs m0 B P g st) {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ rest)
    (hvH : B.S.aliases.lookup vH = some (2, 0)) (hsp : B.S.aliases.lookup spS = some (3, 0))
    (hspH : B.S.aliases.lookup (.bin .add .W64 spS (x24 hS)) = some (4, 0)) :
    g 4 = BitVec.ofNat 64 xs.length ∧ g 5 = reg m0 .rdi ∧ g 17 = rspOf m0 - BitVec.ofNat 64 40 ∧
      g 18 = el (reg m0 .rdi) (hl xs) ∧ g 19 = sp m0 ∧ g 20 = el (sp m0) (hl xs) := by
  have hlb := len_bound hpre
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 40 := base17 hA
  obtain ⟨r0, r1, r2, r3, r4⟩ := regs_s (k := k) (g' := g) (d := st.data) hrs
  have h0 : (B.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by rw [r0, e17]
  have z : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x => BitVec.add_zero x
  have a2 := hA.m.aliases _ _ _ hvH
  have a3 := hA.m.aliases _ _ _ hsp
  have a4 := hA.m.aliases _ _ _ hspH
  rw [z, Env.base_eq r2, ev_vH e5 e4 (by omega)] at a2
  rw [z, Env.base_eq r3, ev_spS h0] at a3
  rw [z, Env.base_eq r4, ev_spH h0 e4 (by omega)] at a4
  exact ⟨e4, e5, e17, a2.symm, a3.symm, a4.symm⟩

/-- The frame's dirty bytes and a leaf's frame writes are the next cut's dirty bytes. -/
theorem cov_frD {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} {b : BitVec 64}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} (hA0 : (A.envAt k g d).regions[0]? = some (b, 48))
    (hB0 : (B.envAt k g' d').regions[0]? = some (b, 48)) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    (hH : ∀ a, H g a → H' g' a) :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ limF) a ∨ H g a → InLim (B.envAt k g' d') B.dirty a ∨ H' g' a :=
  fun a h => h.elim (fun h => .inl (by
    rw [hdB]; rw [hdA] at h
    rcases inLim_append.mp h with h | h <;> exact frD_move hA0 hB0 h)) fun h => .inr (hH a h)

omit [Host] in
/-- The aliases of the groups' regions, `alG`, from the presort's. -/
theorem al_G [Kraken.Labels] {E : Env} {n : Nat} (hn : n < 2 ^ 64) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (h5 : E.vars 5 = reg m0 .rdi) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (hb1 : E.base 1 = reg m0 .rdi) (hb2 : E.base 2 = el (reg m0 .rdi) (n / 2)) (hb3 : E.base 3 = sp m0)
    (hb4 : E.base 4 = el (sp m0) (n / 2)) :
    ∀ q ∈ alG, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq =>
  al_s8 hn h4 h5 h0 hb1 hb2 hb3 hb4 q (by
    simp only [alG, s8, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq ⊢
    rcases hq with (h | h | h | h | h) | h <;> simp only [h, true_or, or_true])

omit [Host] in
/-- An alias of an element's region at its ghost. -/
theorem al_var [Kraken.Labels] {E : Env} {j r : Nat} (h : E.regions[r]? = some (E.vars j, 24)) :
    (Sym.var j).eval E = E.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq h]; exact (BitVec.add_zero _).symm

/-- **The first `sort4_stable`'s comparisons**: from `s8` to `q1`, its picks the ghosts `21` to `24`. -/
theorem s8_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 s8 (PS8 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S xs m0 q1 (PQ1 rt σ xs m0) g' st') st := by
  obtain ⟨⟨hdf, hinv⟩, hv, h8⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨e4, e5, e17, e18, e19, e20⟩ := s_ghosts hpre hA (rest := []) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS8 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hb, hv'⟩ := base_leaf hpre hSt hA rfl hdf hinv hv hm (ww_edge okS8Q1)
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, hA0, -, -, -, -, hE1, -, -⟩ :=
    env_s (k := k) (d := st.data) (rest := []) (B := s8) rfl e4 e5 e17 e18 e19 e20
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks (b := .var 5) hE1 hv (by omega)
    (by show g 5 = _; rw [e5]; exact (BitVec.add_zero _).symm)
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI xs) 0
  obtain ⟨w1, w2, w3, w4⟩ := wS8_picks
  -- the ghosts at `q1`
  let g' := gOf (σQ1 wS8.S0) (s8.envAt k g st.data)
  have f21 : g' 21 = el (reg m0 .rdi) (s4 (ltI xs) 0).1 := by
    show (rg wS8.S0 .rsi).eval _ = _; rw [w1]; exact p1
  have f22 : g' 22 = el (reg m0 .rdi) (s4 (ltI xs) 0).2.1 := by
    show (rg wS8.S0 .r15).eval _ = _; rw [w2]; exact p2
  have f23 : g' 23 = el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.1 := by
    show (rg wS8.S0 .rdx).eval _ = _; rw [w3]; exact p3
  have f24 : g' 24 = el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.2 := by
    show (rg wS8.S0 .rcx).eval _ = _; rw [w4]; exact p4
  have f4 : g' 4 = _ := e4
  have f5 : g' 5 = _ := e5
  have f17 : g' 17 = _ := e17
  have f18 : g' 18 = _ := e18
  have f19 : g' 19 = _ := e19
  have f20 : g' 20 = _ := e20
  obtain ⟨q4, q5, q0, b1, b2, b3, b4, -, -, q3⟩ :=
    env_s (k := k) (d := st'.data) (rest := [21, 22, 23, 24].map (·, 24)) (B := q1) rfl f4 f5 f17 f18 f19 f20
  have hrq : ∀ r, (q1.envAt k g' st'.data).regions[r]? = (q1.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get q1.toCut g'
  have hal' := al_G (n := xs.length) (by omega) q4 q5 q0 b1 b2 b3 b4
  have hS0 := (stack_bounds hpre.1).1
  have hgs : ∀ j ∈ [21, 22, 23, 24], ∃ i < xs.length, g' j = el (reg m0 .rdi) i := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, f21⟩
    · exact ⟨_, by omega, f22⟩
    · exact ⟨_, by omega, f23⟩
    · exact ⟨_, by omega, f24⟩
  have hfr : Fresh2 m0 st'.data (Out S 40 m0) q1 g' 1 :=
    fresh_born hpre.1 (show 40 ≤ S by omega) (slice_area hpre) hk q0
      (s_hx (gs := [21, 22, 23, 24]) hpre hSt rfl rfl (by decide) (by decide) (by omega) f5 f18 f19 f20 hgs)
      (s_hap (gs := [21, 22, 23, 24]) hpre hSt rfl rfl rfl (by omega) f19 f20)
  have hal : ∀ q ∈ q1.aliases, q.1.eval (q1.envAt k g' st'.data) =
      (q1.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [q1, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with hq | rfl | rfl | rfl | rfl
    · exact hal' q hq
    all_goals exact al_var (by rw [hrq]; rfl)
  have hbd : ∀ q ∈ q1.bounds, (q.1.eval (q1.envAt k g' st'.data)).toNat < q.2 := by
    intro q hq
    simp only [q1, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact align3 q3 (sp_align (pre_align hpre.1) (by omega))
    all_goals exact t3_lt _ _
  have hP : PQ1 rt σ xs m0 g' st'.data := ⟨⟨hb, hv', h8⟩, f21, f22, f23, f24⟩
  have hcov := cov_frD (k := k) (H := Hs m0 24 xs.length) (H' := Hs m0 24 xs.length) hA0 q0 (A := s8) (B := q1)
    rfl rfl fun _ h => h
  have hN : AtP k S xs m0 q1 (PQ1 rt σ xs m0) g' st' :=
    At2.next (B := q1) (σ := σQ1 wS8.S0) (p := 5) hA hm hpc okS8Q1 (fun r hr => hfr r (by omega)) hal hbd hcov hP
  exact .done _ ⟨g', hN⟩

/-! ## Leaves that write the scratch -/

/-- **The runtime and the slice across a leaf** whose writes lie on the stack. -/
theorem leaf_stack (hpre : Pre rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hst : ∀ a, InLim (c.envAt k g st.data) lim a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8)
    (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs) :
    rt.Inv σ st'.data.dmem ∧ EAt st'.data (reg m0 .rdi) xs := by
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, ElemsAt.of_eq tripleAt_local hv fun i hi =>
    hso _ fun ha => slice_off_frame hpre.1 le_rfl hi (hst _ ha)⟩
  obtain ⟨h1, h2⟩ := hst a ha
  exact frame_not_own hpre.1 le_rfl h1 h2 ho

omit [Host] in
/-- A leaf's ranges in stack regions: each region at `b` with the range's end on the stack. -/
theorem inLim_stack [Kraken.Labels] {E : Env} {lim : List (Nat × Nat × Nat)}
    (h : ∀ q ∈ lim, ∃ b n, E.regions[q.1]? = some (b, n) ∧ (rspOf m0).toNat - S ≤ b.toNat ∧
      b.toNat + q.2.2 ≤ (rspOf m0).toNat + 8) :
    ∀ a, InLim E lim a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  intro a ⟨q, hq, b, n, hb, h1, h2⟩
  obtain ⟨b', n', hb', h3, h4⟩ := h q hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  omega

/-- A scratch byte is outer memory. -/
theorem out_of_sp (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {a : BitVec 64} (h1 : (sp m0).toNat ≤ a.toNat)
    (h2 : a.toNat < (sp m0).toNat + 1152) : Out S 40 m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  rw [sp_toNat (by omega)] at h1 h2
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- Element `o` of the scratch, as a number. -/
theorem el_sp_toNat (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {o : Nat} (ho : 24 * o ≤ 1152) :
    (el (sp m0) o).toNat = (sp m0).toNat + 24 * o := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  exact toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega)

/-- **A leaf that writes the frame and a scratch region**: the bytes it may change are the next cut's frame's dirty
bytes or the outer memory. -/
theorem cov_sp (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A B : Cut2} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {b : BitVec 64} (hA0 : (A.envAt k g d).regions[0]? = some (b, 48))
    (hB0 : (B.envAt k g' d').regions[0]? = some (b, 48)) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    {r lo hi o n : Nat} (hr : (A.envAt k g d).regions[r]? = some (el (sp m0) o, n)) (hhi : 24 * o + hi ≤ 1152) :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ limR r lo hi) a ∨ Hs m0 24 xs.length g a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hs m0 24 xs.length g' a ∨ Out S 40 m0 a := by
  intro a h
  rcases h with h | h
  · rw [hdA, limR, ← List.append_assoc] at h
    rcases inLim_append.mp h with h | h
    · rw [hdB]
      exact .inl (by rcases inLim_append.mp h with h | h <;> exact frD_move hA0 hB0 h)
    · obtain ⟨q, hq, b', n', hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [el_sp_toNat hpre hSt (by omega)] at h1 h2
      exact .inr (.inr (out_of_sp hpre hSt (by omega) (by omega)))
  · exact .inr (.inl h)

omit [Host] in
/-- Element `i` of the slice, its value by `getD`. -/
theorem elem_at {d : MachineData} (hv : EAt d (reg m0 .rdi) xs) {i : Nat} (hi : i < xs.length) :
    TripleAt d.dmem (el (reg m0 .rdi) i + BitVec.ofNat 64 0) (xs.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact hv i hi

omit [Host] in
/-- The first group's three below its maximum, as `sort4_stable` stores them. -/
theorem grp_take3 (xs : List T) : (grp xs 0).take 3 =
    let s := s4 (ltI xs) 0
    [xs.getD s.1 default, xs.getD (if ltI xs s.2.2.1 s.2.1 then s.2.2.1 else s.2.1) default,
      xs.getD (if ltI xs s.2.2.1 s.2.1 then s.2.1 else s.2.2.1) default] := rfl

/-- **The first `sort4_stable`'s stores, the second's comparisons**: from `q1` to `q2`, the first group's three
below its maximum in the scratch, the second group's picks the ghosts `25` to `28`. -/
theorem q1_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 q1 (PQ1 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S xs m0 q2 (PQ2 rt σ xs m0) g' st') st := by
  obtain ⟨⟨⟨hdf, hinv⟩, hv, h8⟩, h21, h22, h23, h24⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  obtain ⟨e4, e5, e17, e18, e19, e20⟩ := s_ghosts hpre hA (rest := [21, 22, 23, 24].map (·, 24)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  let E := q1.envAt k g st.data
  obtain ⟨-, -, hA0, -, -, -, -, hE1, hE2, hE3⟩ :=
    env_s (k := k) (d := st.data) (rest := [21, 22, 23, 24].map (·, 24)) (B := q1) rfl e4 e5 e17 e18 e19 e20
  have hrA : ∀ r, E.regions[r]? = (q1.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get q1.toCut g
  -- the writes: the frame and the scratch's first `96` bytes, on the stack
  have hst : ∀ a, InLim E (limR 3 0 96) a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
    refine inLim_stack fun q hq => ?_
    simp only [limR, frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨_, _, hA0, ?_, ?_⟩ <;> rw [rsp_sub (by omega)] <;> (try dsimp only) <;> omega
    · refine ⟨_, _, hE3, ?_, ?_⟩ <;> rw [sp_toNat (by omega)] <;> (try dsimp only) <;> omega
  obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm (ww_edge okQ1Q2) hst hinv hv
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the first group's picks and the fifth comparison
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI xs) 0
  have hr5 : E.regions[5]? = some (el (reg m0 .rdi) (s4 (ltI xs) 0).1, 24) := by
    rw [hrA]; show some (g 21, 24) = _; rw [h21]
  have hr6 : E.regions[6]? = some (el (reg m0 .rdi) (s4 (ltI xs) 0).2.1, 24) := by
    rw [hrA]; show some (g 22, 24) = _; rw [h22]
  have hr7 : E.regions[7]? = some (el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.1, 24) := by
    rw [hrA]; show some (g 23, 24) = _; rw [h23]
  have key : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 24) → i < xs.length →
      E.load r 16 8 = kb tripleKey xs i := fun hr hi => load_key hr hv hi (by rw [addr_add])
  have hc5 : c5q.eval E = ltI xs (s4 (ltI xs) 0).2.2.1 (s4 (ltI xs) 0).2.1 :=
    ev_cmpk hv (by omega) (by omega) (key hr7 (by omega))
    (key hr6 (by omega))
  have hb5 := Env.base_eq hr5
  have hb6 := Env.base_eq hr6
  have hb7 := Env.base_eq hr7
  -- the copies
  have hcw := List.all_eq_true.mp wQ1_copy
  have word : ∀ w < 3, ∀ t < 8, 8 * w + t < 24 ∧ (8 * w + t) / 8 = w ∧ (8 * w + t) % 8 = t := fun w hw t ht =>
    ⟨by omega, by omega, by omega⟩
  have cp : ∀ (j : Nat) (rj : Bool → Nat), j < 3 → (∀ w < 3, ∀ t < 8, findWrite 3 (24 * j + 8 * w + t) wQ1.S0.mem =
      some (.ite c5q (.load (rj true) (8 * w) 8) (.load (rj false) (8 * w) 8), t)) → ∀ x,
      TripleAt E.mem0 (E.base (rj (c5q.eval E)) + BitVec.ofNat 64 0) x →
      TripleAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (24 * j)) x := by
    intro j rj hj hf x hx
    refine copy_elem tripleAt_moves tripleAt_mapped (by decide) (r' := rj (c5q.eval E)) (o' := 0) hm hE3 (by omega)
      (fun w hw => ⟨_, hf w hw, ?_⟩) hx
    rw [ev_iteLoad, Nat.zero_add]
    cases c5q.eval E <;> rfl
  have hf : ∀ i < 24, findWrite 3 i wQ1.S0.mem = some (.load 5 (8 * (i / 8)) 8, i % 8) ∧
      findWrite 3 (24 + i) wQ1.S0.mem =
        some (.ite c5q (.load 7 (8 * (i / 8)) 8) (.load 6 (8 * (i / 8)) 8), i % 8) ∧
      findWrite 3 (48 + i) wQ1.S0.mem =
        some (.ite c5q (.load 6 (8 * (i / 8)) 8) (.load 7 (8 * (i / 8)) 8), i % 8) := fun i hi => by
    have := hcw i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have c0 : TripleAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (24 * 0)) (xs.getD (s4 (ltI xs) 0).1 default) := by
    refine copy_elem tripleAt_moves tripleAt_mapped (by decide) (r' := 5) (o' := 0) hm hE3 (by omega)
      (fun w hw => ⟨.load 5 (8 * w) 8, fun t ht => ?_, ?_⟩) ?_
    · obtain ⟨a, b, c⟩ := word w hw t ht
      have := (hf _ a).1
      rw [b, c] at this
      rw [Nat.mul_zero, Nat.zero_add]; exact this
    · rw [Nat.zero_add]; rfl
    · rw [hb5]; exact elem_at hv (by omega)
  have c1 : TripleAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (24 * 1))
      (xs.getD (if ltI xs (s4 (ltI xs) 0).2.2.1 (s4 (ltI xs) 0).2.1 then (s4 (ltI xs) 0).2.2.1
        else (s4 (ltI xs) 0).2.1) default) := by
    refine cp 1 (fun b => if b then 7 else 6) (by omega) (fun w hw t ht => ?_) _ ?_
    · obtain ⟨a, b, c⟩ := word w hw t ht
      have := (hf _ a).2.1
      rwa [b, c, ← Nat.add_assoc] at this
    · rw [hc5]
      cases ltI xs (s4 (ltI xs) 0).2.2.1 (s4 (ltI xs) 0).2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hb6]; exact elem_at hv (by omega)
      · simp only [↓reduceIte]; rw [hb7]; exact elem_at hv (by omega)
  have c2 : TripleAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (24 * 2))
      (xs.getD (if ltI xs (s4 (ltI xs) 0).2.2.1 (s4 (ltI xs) 0).2.1 then (s4 (ltI xs) 0).2.1
        else (s4 (ltI xs) 0).2.2.1) default) := by
    refine cp 2 (fun b => if b then 6 else 7) (by omega) (fun w hw t ht => ?_) _ ?_
    · obtain ⟨a, b, c⟩ := word w hw t ht
      have := (hf _ a).2.2
      rwa [b, c, ← Nat.add_assoc] at this
    · rw [hc5]
      cases ltI xs (s4 (ltI xs) 0).2.2.1 (s4 (ltI xs) 0).2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hb7]; exact elem_at hv (by omega)
      · simp only [↓reduceIte]; rw [hb6]; exact elem_at hv (by omega)
  have hsc : EAt st'.data (sp m0) ((grp xs 0).take 3) := by
    rw [grp_take3]
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact c0
    | 1, _ => exact c1
    | 2, _ => exact c2
  -- the second group's picks
  have hvH : vH.eval E = el (reg m0 .rdi) (hl xs) := ev_vH e5 e4 (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks (r := 2) hE2 hv (o := hl xs) (by omega) hvH
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI xs) (hl xs)
  obtain ⟨w1, w2, w3, w4⟩ := wQ1_picks
  let g' := gOf (σQ2 wQ1.S0) E
  have f25 : g' 25 = el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.2.1 := by
    show (rg wQ1.S0 .rdi).eval _ = _; rw [w1]; exact p3
  have f26 : g' 26 = el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.1 := by
    show (rg wQ1.S0 .r12).eval _ = _; rw [w2]; exact p2
  have f27 : g' 27 = el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).1 := by
    show (rg wQ1.S0 .r8).eval _ = _; rw [w3]; exact p1
  have f28 : g' 28 = el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.2.2 := by
    show (rg wQ1.S0 .rsi).eval _ = _; rw [w4]; exact p4
  have f24 : g' 24 = el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.2 := h24
  have hr8 : E.regions[8]? = some (el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.2, 24) := by
    rw [hrA]; show some (g 24, 24) = _; rw [h24]
  have f29 : g' 29 = kb tripleKey xs (s4 (ltI xs) 0).2.2.2 := by
    show (Sym.load 8 16 8).eval E = _; exact key hr8 (by omega)
  have f4 : g' 4 = _ := e4
  have f5 : g' 5 = _ := e5
  have f17 : g' 17 = _ := e17
  have f18 : g' 18 = _ := e18
  have f19 : g' 19 = _ := e19
  have f20 : g' 20 = _ := e20
  obtain ⟨q4, q5, q0, b1, b2, b3, b4, -, -, q3⟩ :=
    env_s (k := k) (d := st'.data) (rest := [24, 25, 26, 27, 28].map (·, 24)) (B := q2) rfl f4 f5 f17 f18 f19 f20
  have hrq : ∀ r, (q2.envAt k g' st'.data).regions[r]? = (q2.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get q2.toCut g'
  have hal' := al_G (n := xs.length) (by omega) q4 q5 q0 b1 b2 b3 b4
  have hgs : ∀ j ∈ [24, 25, 26, 27, 28], ∃ i < xs.length, g' j = el (reg m0 .rdi) i := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, f24⟩
    · exact ⟨_, by omega, f25⟩
    · exact ⟨_, by omega, f26⟩
    · exact ⟨_, by omega, f27⟩
    · exact ⟨_, by omega, f28⟩
  have hfr : Fresh2 m0 st'.data (Out S 40 m0) q2 g' 1 :=
    fresh_born hpre.1 (show 40 ≤ S by omega) (slice_area hpre) hk q0
      (s_hx (gs := [24, 25, 26, 27, 28]) hpre hSt rfl rfl (by decide) (by decide) (by omega) f5 f18 f19 f20 hgs)
      (s_hap (gs := [24, 25, 26, 27, 28]) hpre hSt rfl rfl rfl (by omega) f19 f20)
  have hal : ∀ q ∈ q2.aliases, q.1.eval (q2.envAt k g' st'.data) =
      (q2.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [q2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with hq | rfl | rfl | rfl | rfl | rfl
    · exact hal' q hq
    all_goals exact al_var (by rw [hrq]; rfl)
  have hbd : ∀ q ∈ q2.bounds, (q.1.eval (q2.envAt k g' st'.data)).toNat < q.2 := by
    intro q hq
    simp only [q2, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rw [hq]
    exact align3 q3 (sp_align (pre_align hpre.1) (by omega))
  have hP : PQ2 rt σ xs m0 g' st'.data :=
    ⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', h8⟩, hsc, f24, f29, f25, f26, f27, f28⟩
  have e0 : el (sp m0) 0 = sp m0 := BitVec.add_zero _
  have hcov := cov_sp (k := k) hpre hSt (A := q1) (B := q2) (g' := g') (d' := st'.data) hA0 q0 rfl rfl
    (r := 3) (lo := 0) (hi := 96) (o := 0) (by rw [e0]; exact hE3) (by omega)
  have hN : AtP k S xs m0 q2 (PQ2 rt σ xs m0) g' st' :=
    At2.next_out (B := q2) (σ := σQ2 wQ1.S0) (p := 6) hA hm hpc okQ1Q2 (fun r hr => hfr r (by omega)) hal hbd hcov hP
  exact .done _ ⟨g', hN⟩

end

end

end ProverAsm.Bus.X64.Sort.SmallP
